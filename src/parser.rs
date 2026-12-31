//! Lexer and parser, with source positions for diagnostics.

use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Pos {
    pub line: usize,
    pub col: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Error {
    pub message: String,
    pub pos: Pos,
}

impl Error {
    pub fn new(message: impl Into<String>, pos: Pos) -> Self {
        Error { message: message.into(), pos }
    }
    /// The message with the offending source line underneath.
    pub fn render(&self, file: &str, source: &str) -> String {
        let line = source.lines().nth(self.pos.line.saturating_sub(1)).unwrap_or("");
        let gutter = self.pos.line.to_string();
        let pad = " ".repeat(gutter.len());
        format!(
            "error: {}\n{pad}--> {file}:{}:{}\n{pad} |\n{gutter} | {line}\n{pad} | {}^",
            self.message,
            self.pos.line,
            self.pos.col,
            " ".repeat(self.pos.col.saturating_sub(1)),
        )
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.pos.line, self.pos.col, self.message)
    }
}
impl std::error::Error for Error {}

#[derive(Debug, Clone, PartialEq)]
pub enum Node {
    Zero,
    Pair,
    Fork,
    Junction,
    Rotate { num: i64, den: u64 },
    Galois(u64),
    Atom(String),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Port {
    pub name: String,
    pub index: Option<usize>,
    pub pos: Pos,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Kind {
    Field(u64),
    Net { name: String, node: Node },
    Link(Port, Port),
    Atom { name: String, ports: Vec<String>, body: Vec<Stmt> },
    Step,
    Eval(Option<usize>),
    Trace,
    Spectrum,
    Print,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Stmt {
    pub kind: Kind,
    pub pos: Pos,
}

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Word(String),
    Num(u64),
    Sym(char),
    End,
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Word(w) => write!(f, "`{w}`"),
            Tok::Num(n) => write!(f, "`{n}`"),
            Tok::Sym(c) => write!(f, "`{c}`"),
            Tok::End => write!(f, "end of input"),
        }
    }
}

const KEYWORDS: [&str; 16] = [
    "field", "net", "link", "atom", "step", "eval", "trace", "spectrum", "print", "Zero", "R",
    "Pair", "Fork", "Galois", "Junction", "F1",
];

fn lex(src: &str) -> Result<Vec<(Tok, Pos)>, Error> {
    let cs: Vec<char> = src.chars().collect();
    let (mut i, mut line, mut start) = (0, 1, 0);
    let mut out = Vec::new();
    while i < cs.len() {
        let pos = Pos { line, col: i - start + 1 };
        let c = cs[i];
        if c == '\n' {
            i += 1;
            line += 1;
            start = i;
        } else if c.is_whitespace() {
            i += 1;
        } else if c == '/' && cs.get(i + 1) == Some(&'/') {
            while i < cs.len() && cs[i] != '\n' {
                i += 1;
            }
        } else if c.is_ascii_digit() || c.is_alphabetic() || c == '_' {
            let number = c.is_ascii_digit();
            let from = i;
            while i < cs.len()
                && if number { cs[i].is_ascii_digit() } else { cs[i].is_alphanumeric() || cs[i] == '_' }
            {
                i += 1;
            }
            let text: String = cs[from..i].iter().collect();
            out.push(if number {
                let n = text.parse().map_err(|_| Error::new("number is too large", pos))?;
                (Tok::Num(n), pos)
            } else {
                (Tok::Word(text), pos)
            });
        } else if "~.=;,(){}/-^".contains(c) {
            out.push((Tok::Sym(c), pos));
            i += 1;
        } else {
            return Err(Error::new(format!("unexpected character `{c}`"), pos));
        }
    }
    out.push((Tok::End, Pos { line, col: i - start + 1 }));
    Ok(out)
}

struct Parser {
    toks: Vec<(Tok, Pos)>,
    at: usize,
}

pub fn parse(src: &str) -> Result<Vec<Stmt>, Error> {
    let mut p = Parser { toks: lex(src)?, at: 0 };
    let mut out = Vec::new();
    while *p.peek() != Tok::End {
        out.push(p.stmt()?);
    }
    Ok(out)
}

impl Parser {
    fn peek(&self) -> &Tok {
        &self.toks[self.at].0
    }
    fn pos(&self) -> Pos {
        self.toks[self.at].1
    }
    fn expected<T>(&self, what: &str) -> Result<T, Error> {
        Err(Error::new(format!("expected {what}, found {}", self.peek()), self.pos()))
    }
    fn eat(&mut self, c: char) -> bool {
        let hit = *self.peek() == Tok::Sym(c);
        if hit {
            self.at += 1;
        }
        hit
    }
    fn expect(&mut self, c: char) -> Result<(), Error> {
        if self.eat(c) { Ok(()) } else { self.expected(&format!("`{c}`")) }
    }
    fn num(&mut self, what: &str) -> Result<u64, Error> {
        match *self.peek() {
            Tok::Num(n) => {
                self.at += 1;
                Ok(n)
            }
            _ => self.expected(what),
        }
    }
    fn ident(&mut self, what: &str) -> Result<String, Error> {
        match self.peek().clone() {
            Tok::Word(w) if KEYWORDS.contains(&w.as_str()) => {
                Err(Error::new(format!("`{w}` is reserved"), self.pos()))
            }
            Tok::Word(w) => {
                self.at += 1;
                Ok(w)
            }
            _ => self.expected(what),
        }
    }

    fn stmt(&mut self) -> Result<Stmt, Error> {
        let pos = self.pos();
        let Tok::Word(w) = self.peek().clone() else {
            return self.expected("a statement");
        };
        self.at += 1;
        let kind = match w.as_str() {
            "field" => self.field()?,
            "net" => {
                let name = self.ident("a name")?;
                self.expect('=')?;
                Kind::Net { name, node: self.node()? }
            }
            "link" => {
                let a = self.port()?;
                self.expect('~')?;
                Kind::Link(a, self.port()?)
            }
            "atom" => return self.atom(pos),
            "step" => Kind::Step,
            "eval" => match *self.peek() {
                Tok::Num(_) => Kind::Eval(Some(self.num("a step limit")? as usize)),
                _ => Kind::Eval(None),
            },
            "trace" => Kind::Trace,
            "spectrum" => Kind::Spectrum,
            "print" => Kind::Print,
            _ => return Err(Error::new(format!("unknown statement `{w}`"), pos)),
        };
        // As in 0.1, the final semicolon is optional.
        self.eat(';');
        Ok(Stmt { kind, pos })
    }

    /// `field F1^12;`
    fn field(&mut self) -> Result<Kind, Error> {
        if *self.peek() != Tok::Word("F1".into()) {
            return self.expected("`F1^N`");
        }
        self.at += 1;
        self.expect('^')?;
        Ok(Kind::Field(self.num("a level")?))
    }

    fn node(&mut self) -> Result<Node, Error> {
        let Tok::Word(w) = self.peek().clone() else {
            return self.expected("a node");
        };
        self.at += 1;
        Ok(match w.as_str() {
            "Zero" => Node::Zero,
            "Pair" => Node::Pair,
            "Fork" => Node::Fork,
            "Junction" => Node::Junction,
            "R" => {
                self.expect('(')?;
                let neg = self.eat('-');
                let pos = self.pos();
                let n = i64::try_from(self.num("a number")?)
                    .map_err(|_| Error::new("number is too large", pos))?;
                let den = if self.eat('/') {
                    let pos = self.pos();
                    match self.num("a denominator")? {
                        0 => return Err(Error::new("denominator must be positive", pos)),
                        d => d,
                    }
                } else {
                    1
                };
                self.expect(')')?;
                Node::Rotate { num: if neg { -n } else { n }, den }
            }
            "Galois" => {
                self.expect('(')?;
                let k = self.num("a positive integer")?;
                self.expect(')')?;
                Node::Galois(k)
            }
            _ if KEYWORDS.contains(&w.as_str()) => {
                self.at -= 1;
                return self.expected("a node");
            }
            _ => Node::Atom(w),
        })
    }

    fn port(&mut self) -> Result<Port, Error> {
        let pos = self.pos();
        let name = self.ident("a net name")?;
        let index = if self.eat('.') { Some(self.num("a port number")? as usize) } else { None };
        Ok(Port { name, index, pos })
    }

    fn atom(&mut self, pos: Pos) -> Result<Stmt, Error> {
        let name = self.ident("an atom name")?;
        self.expect('(')?;
        let mut ports = Vec::new();
        while !self.eat(')') {
            let at = self.pos();
            let p = self.ident("a port name")?;
            if ports.contains(&p) {
                return Err(Error::new(format!("port `{p}` is listed twice"), at));
            }
            ports.push(p);
            if !self.eat(',') && *self.peek() != Tok::Sym(')') {
                return self.expected("`,` or `)`");
            }
        }
        self.expect('{')?;
        let mut body = Vec::new();
        while !self.eat('}') {
            if *self.peek() == Tok::End {
                return self.expected("`}`");
            }
            let s = self.stmt()?;
            if !matches!(s.kind, Kind::Net { .. } | Kind::Link(..)) {
                return Err(Error::new("an atom body may contain only `net` and `link`", s.pos));
            }
            body.push(s);
        }
        self.eat(';');
        Ok(Stmt { kind: Kind::Atom { name, ports, body }, pos })
    }
}
