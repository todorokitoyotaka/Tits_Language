use crate::ast::{NodeType, Phase, PortId, Statement};
use std::fmt;

#[derive(Debug, Clone, PartialEq)]
pub enum Token {
    Net,
    Atom,
    Link,
    Tilde,          // ~
    Dot,            // .
    Equals,         // =
    Semicolon,      // ;
    Comma,          // ,
    LParen,         // (
    RParen,         // )
    LBrace,         // {
    RBrace,         // }
    Slash,          // /
    Minus,          // -
    Zero,
    R,
    Pair,
    Fork,
    Galois,
    Junction,
    Step,
    Eval,
    Trace,
    Spectrum,
    Print,
    Number(i32),
    Ident(String),
    EOF,
}

#[derive(Debug, Clone)]
pub struct ParseError {
    pub message: String,
    pub line: usize,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Parse Error at line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for ParseError {}

pub struct Lexer<'a> {
    _input: &'a str,
    chars: Vec<char>,
    pos: usize,
    line: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(input: &'a str) -> Self {
        Lexer {
            _input: input,
            chars: input.chars().collect(),
            pos: 0,
            line: 1,
        }
    }

    fn peek(&self) -> Option<char> {
        if self.pos < self.chars.len() {
            Some(self.chars[self.pos])
        } else {
            None
        }
    }

    fn advance(&mut self) -> Option<char> {
        if self.pos < self.chars.len() {
            let c = self.chars[self.pos];
            self.pos += 1;
            if c == '\n' {
                self.line += 1;
            }
            Some(c)
        } else {
            None
        }
    }

    fn skip_whitespace_and_comments(&mut self) {
        while let Some(c) = self.peek() {
            if c.is_whitespace() {
                self.advance();
            } else if c == '/' && self.peek_offset(1) == Some('/') {
                // 単一行コメント
                while let Some(ch) = self.peek() {
                    if ch == '\n' {
                        break;
                    }
                    self.advance();
                }
            } else if c == '/' && self.peek_offset(1) == Some('*') {
                // 複数行コメント
                self.advance();
                self.advance();
                while let Some(ch) = self.peek() {
                    if ch == '*' && self.peek_offset(1) == Some('/') {
                        self.advance();
                        self.advance();
                        break;
                    }
                    self.advance();
                }
            } else {
                break;
            }
        }
    }

    fn peek_offset(&self, offset: usize) -> Option<char> {
        if self.pos + offset < self.chars.len() {
            Some(self.chars[self.pos + offset])
        } else {
            None
        }
    }

    pub fn next_token(&mut self) -> Result<Token, ParseError> {
        self.skip_whitespace_and_comments();

        let c = match self.peek() {
            Some(ch) => ch,
            None => return Ok(Token::EOF),
        };

        match c {
            '~' => { self.advance(); Ok(Token::Tilde) }
            '.' => { self.advance(); Ok(Token::Dot) }
            '=' => { self.advance(); Ok(Token::Equals) }
            ';' => { self.advance(); Ok(Token::Semicolon) }
            ',' => { self.advance(); Ok(Token::Comma) }
            '(' => { self.advance(); Ok(Token::LParen) }
            ')' => { self.advance(); Ok(Token::RParen) }
            '{' => { self.advance(); Ok(Token::LBrace) }
            '}' => { self.advance(); Ok(Token::RBrace) }
            '/' => { self.advance(); Ok(Token::Slash) }
            '-' => {
                if let Some(next) = self.peek_offset(1) {
                    if next.is_ascii_digit() {
                        self.advance(); // consume '-'
                        let mut num_str = String::from("-");
                        while let Some(digit) = self.peek() {
                            if digit.is_ascii_digit() {
                                num_str.push(digit);
                                self.advance();
                            } else {
                                break;
                            }
                        }
                        let num = num_str.parse::<i32>().unwrap();
                        return Ok(Token::Number(num));
                    }
                }
                self.advance();
                Ok(Token::Minus)
            }
            ch if ch.is_ascii_digit() => {
                let mut num_str = String::new();
                while let Some(digit) = self.peek() {
                    if digit.is_ascii_digit() {
                        num_str.push(digit);
                        self.advance();
                    } else {
                        break;
                    }
                }
                let num = num_str.parse::<i32>().unwrap();
                Ok(Token::Number(num))
            }
            ch if ch.is_ascii_alphabetic() || ch == '_' => {
                let mut ident = String::new();
                while let Some(letter) = self.peek() {
                    if letter.is_ascii_alphanumeric() || letter == '_' {
                        ident.push(letter);
                        self.advance();
                    } else {
                        break;
                    }
                }
                match ident.as_str() {
                    "net" => Ok(Token::Net),
                    "atom" => Ok(Token::Atom),
                    "link" => Ok(Token::Link),
                    "Zero" => Ok(Token::Zero),
                    "R" => Ok(Token::R),
                    "Pair" => Ok(Token::Pair),
                    "Fork" => Ok(Token::Fork),
                    "Galois" => Ok(Token::Galois),
                    "Junction" => Ok(Token::Junction),
                    "step" => Ok(Token::Step),
                    "eval" => Ok(Token::Eval),
                    "trace" => Ok(Token::Trace),
                    "spectrum" => Ok(Token::Spectrum),
                    "print" => Ok(Token::Print),
                    _ => Ok(Token::Ident(ident)),
                }
            }
            _ => Err(ParseError {
                message: format!("Unexpected character: '{}'", c),
                line: self.line,
            }),
        }
    }
}

pub struct Parser<'a> {
    lexer: Lexer<'a>,
    current_token: Token,
}

impl<'a> Parser<'a> {
    pub fn new(mut lexer: Lexer<'a>) -> Result<Self, ParseError> {
        let first = lexer.next_token()?;
        Ok(Parser {
            lexer,
            current_token: first,
        })
    }

    fn advance(&mut self) -> Result<(), ParseError> {
        self.current_token = self.lexer.next_token()?;
        Ok(())
    }

    fn expect(&mut self, expected: Token) -> Result<(), ParseError> {
        if std::mem::discriminant(&self.current_token) == std::mem::discriminant(&expected) {
            self.advance()
        } else {
            Err(ParseError {
                message: format!("Expected token {:?}, found {:?}", expected, self.current_token),
                line: self.lexer.line,
            })
        }
    }

    pub fn parse_program(&mut self) -> Result<Vec<Statement>, ParseError> {
        let mut stmts = Vec::new();
        while self.current_token != Token::EOF {
            stmts.push(self.parse_statement()?);
        }
        Ok(stmts)
    }

    pub fn parse_statement(&mut self) -> Result<Statement, ParseError> {
        match &self.current_token {
            Token::Net => self.parse_net_def(),
            Token::Link => self.parse_link(),
            Token::Atom => self.parse_atom_def(),
            Token::Step => {
                self.advance()?;
                if self.current_token == Token::Semicolon { self.advance()?; }
                Ok(Statement::Step)
            }
            Token::Eval => {
                self.advance()?;
                if self.current_token == Token::Semicolon { self.advance()?; }
                Ok(Statement::Eval)
            }
            Token::Trace => {
                self.advance()?;
                if self.current_token == Token::Semicolon { self.advance()?; }
                Ok(Statement::Trace)
            }
            Token::Spectrum => {
                self.advance()?;
                if self.current_token == Token::Semicolon { self.advance()?; }
                Ok(Statement::Spectrum)
            }
            Token::Print => {
                self.advance()?;
                if self.current_token == Token::Semicolon { self.advance()?; }
                Ok(Statement::Print)
            }
            _ => Err(ParseError {
                message: format!("Unexpected statement token {:?}", self.current_token),
                line: self.lexer.line,
            }),
        }
    }

    fn parse_net_def(&mut self) -> Result<Statement, ParseError> {
        self.advance()?; // consume 'net'
        let name = match &self.current_token {
            Token::Ident(s) => s.clone(),
            _ => return Err(ParseError { message: "Expected net identifier".to_string(), line: self.lexer.line }),
        };
        self.advance()?;
        self.expect(Token::Equals)?;
        let node_type = self.parse_node_type()?;
        if self.current_token == Token::Semicolon {
            self.advance()?;
        }
        Ok(Statement::DefineNet { name, node_type })
    }

    fn parse_node_type(&mut self) -> Result<NodeType, ParseError> {
        match &self.current_token {
            Token::Zero => {
                self.advance()?;
                Ok(NodeType::Zero)
            }
            Token::R => {
                self.advance()?;
                self.expect(Token::LParen)?;
                let num = match self.current_token {
                    Token::Number(n) => n,
                    _ => return Err(ParseError { message: "Expected number in R(phase)".to_string(), line: self.lexer.line }),
                };
                self.advance()?;
                let mut den = 1u32;
                if self.current_token == Token::Slash {
                    self.advance()?;
                    match self.current_token {
                        Token::Number(d) if d > 0 => {
                            den = d as u32;
                            self.advance()?;
                        }
                        _ => return Err(ParseError { message: "Expected positive denominator".to_string(), line: self.lexer.line }),
                    }
                }
                self.expect(Token::RParen)?;
                Ok(NodeType::Rotate(Phase::new(num, den)))
            }
            Token::Pair => {
                self.advance()?;
                Ok(NodeType::Pair)
            }
            Token::Fork => {
                self.advance()?;
                Ok(NodeType::Fork)
            }
            Token::Galois => {
                self.advance()?;
                self.expect(Token::LParen)?;
                let k = match self.current_token {
                    Token::Number(n) if n > 0 => n as u32,
                    _ => return Err(ParseError { message: "Expected positive integer for Galois twist".to_string(), line: self.lexer.line }),
                };
                self.advance()?;
                self.expect(Token::RParen)?;
                Ok(NodeType::GaloisTwist(k))
            }
            Token::Junction => {
                self.advance()?;
                Ok(NodeType::Junction)
            }
            Token::Ident(s) => {
                let name = s.clone();
                self.advance()?;
                Ok(NodeType::Custom(name))
            }
            _ => Err(ParseError { message: format!("Unexpected node type {:?}", self.current_token), line: self.lexer.line }),
        }
    }

    fn parse_port_target(&mut self) -> Result<(String, Option<PortId>), ParseError> {
        let name = match &self.current_token {
            Token::Ident(s) => s.clone(),
            _ => return Err(ParseError { message: "Expected identifier in link".to_string(), line: self.lexer.line }),
        };
        self.advance()?;
        let mut port = None;
        if self.current_token == Token::Dot {
            self.advance()?;
            match self.current_token {
                Token::Number(p) if p >= 0 => {
                    port = Some(p as usize);
                    self.advance()?;
                }
                _ => return Err(ParseError { message: "Expected port number after '.'".to_string(), line: self.lexer.line }),
            }
        }
        Ok((name, port))
    }

    fn parse_link(&mut self) -> Result<Statement, ParseError> {
        self.advance()?; // consume 'link'
        let (from_name, from_port) = self.parse_port_target()?;
        self.expect(Token::Tilde)?;
        let (to_name, to_port) = self.parse_port_target()?;
        if self.current_token == Token::Semicolon {
            self.advance()?;
        }
        Ok(Statement::Link {
            from_name,
            from_port,
            to_name,
            to_port,
        })
    }

    fn parse_atom_def(&mut self) -> Result<Statement, ParseError> {
        self.advance()?; // consume 'atom'
        let name = match &self.current_token {
            Token::Ident(s) => s.clone(),
            _ => return Err(ParseError { message: "Expected atom name".to_string(), line: self.lexer.line }),
        };
        self.advance()?;
        self.expect(Token::LParen)?;
        let mut ports = Vec::new();
        while self.current_token != Token::RParen && self.current_token != Token::EOF {
            if let Token::Ident(p) = &self.current_token {
                ports.push(p.clone());
                self.advance()?;
            }
            if self.current_token == Token::Comma {
                self.advance()?;
            }
        }
        self.expect(Token::RParen)?;
        self.expect(Token::LBrace)?;

        let mut links = Vec::new();
        while self.current_token != Token::RBrace && self.current_token != Token::EOF {
            if self.current_token == Token::Link {
                self.advance()?;
                let (f_name, f_port) = self.parse_port_target()?;
                self.expect(Token::Tilde)?;
                let (t_name, t_port) = self.parse_port_target()?;
                if self.current_token == Token::Semicolon {
                    self.advance()?;
                }
                links.push((f_name, f_port, t_name, t_port));
            } else {
                self.advance()?;
            }
        }
        self.expect(Token::RBrace)?;

        Ok(Statement::DefineAtom { name, ports, links })
    }
}
