use crate::engine::{DEFAULT_STEP_LIMIT, Evaluator};
use std::io::{self, BufRead, Write};

const HELP: &str = "\
  :p  print the net        :s  one step       :e  reduce to normal form
  :t  trace strands        :sp spectrum       :r  reset
  :h  this help            :q  quit
Statements: field F1^12;  net r = R(1/6);  net g = Galois(5);  link r.0 ~ g.0;  eval;";

pub fn run_repl() -> io::Result<()> {
    println!("Tits {} — :h for help", env!("CARGO_PKG_VERSION"));
    let mut e = Evaluator::new();
    let mut lines = io::stdin().lock().lines();
    loop {
        print!("tits> ");
        io::stdout().flush()?;
        let Some(line) = lines.next().transpose()? else { return Ok(()) };
        // Accept `:p   // comment`, as written in the README.
        let word = line.split("//").next().unwrap_or("").trim();
        match word {
            "" => {}
            ":q" | ":quit" => return Ok(()),
            ":h" | ":help" => println!("{HELP}"),
            ":p" | ":net" => print!("{}", e.show_net()),
            ":s" | ":step" => println!("{}", e.step().unwrap_or("Already in normal form.".into())),
            ":e" | ":eval" => println!("{}", e.eval(DEFAULT_STEP_LIMIT)),
            ":t" | ":trace" => print!("{}", e.show_trace()),
            ":sp" | ":spectrum" => print!("{}", e.show_spectrum()),
            ":r" | ":reset" => e = Evaluator::new(),
            w if w.starts_with(':') => println!("unknown command {w}; :h for help"),
            _ => match e.execute_code(&line) {
                Ok(out) => print!("{out}"),
                Err(err) => eprintln!("{}", err.render("<repl>", &line)),
            },
        }
    }
}
