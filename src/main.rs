use std::process::ExitCode;
use tits::engine::{DEFAULT_STEP_LIMIT, Evaluator};

const USAGE: &str = "\
usage: tits [COMMAND] [FILE]

  repl             interactive shell (default)
  run FILE         run a program
  check FILE       parse and build the net, without reducing it
  graph FILE       run, then print the net
  trace FILE       run, then print every strand and its holonomy
  spectrum FILE    run, then print cell counts and loop invariants
  certify FILE     reduce the program's net and print a certificate for Lean";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let (cmd, file) = match args[..] {
        [] | ["repl"] => {
            return match tits::repl::run_repl() {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => fail(&e.to_string(), 1),
            };
        }
        ["-h" | "--help" | "help"] => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        ["-V" | "--version"] => {
            println!("tits {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        [c @ ("run" | "check" | "graph" | "trace" | "spectrum" | "certify"), f] => (c, f),
        [f] if !f.starts_with('-') && f.contains('.') => ("run", f),
        _ => return fail(USAGE, 2),
    };
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => return fail(&format!("error: cannot read {file}: {e}"), 1),
    };
    let result = match cmd {
        "certify" => Evaluator::certify(&src, DEFAULT_STEP_LIMIT),
        "check" => Evaluator::load(&src).map(|e| e.show_spectrum()),
        _ => {
            let mut e = Evaluator::new();
            e.execute_code(&src).map(|out| {
                out + &match cmd {
                    "graph" => e.show_net(),
                    "trace" => e.show_trace(),
                    "spectrum" => e.show_spectrum(),
                    _ => String::new(),
                }
            })
        }
    };
    match result {
        Ok(out) => {
            print!("{out}");
            ExitCode::SUCCESS
        }
        Err(e) => fail(&e.render(file, &src), 1),
    }
}

fn fail(msg: &str, code: u8) -> ExitCode {
    eprintln!("{msg}");
    ExitCode::from(code)
}
