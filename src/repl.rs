use crate::engine::Evaluator;
use std::io::{self, Write};

pub fn run_repl() {
    println!("============================================================");
    println!("  一元体 (F1) プログラミング言語 REPL Interactor");
    println!("  Tits Language v0.1.0 - Interaction Nets & Galois Phase");
    println!("  Type ':help' for commands, or write F1 statements.");
    println!("============================================================");

    let mut evaluator = Evaluator::new();
    let stdin = io::stdin();
    let mut stdout = io::stdout();

    loop {
        print!("tits> ");
        if let Err(e) = stdout.flush() {
            eprintln!("Flush error: {}", e);
            break;
        }

        let mut line = String::new();
        match stdin.read_line(&mut line) {
            Ok(0) => break, // EOF
            Ok(_) => {}
            Err(e) => {
                eprintln!("Error reading input: {}", e);
                break;
            }
        }

        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        if trimmed.starts_with(':') {
            match trimmed {
                ":quit" | ":q" => {
                    println!("Exiting Tits REPL. Farewell!");
                    break;
                }
                ":help" | ":h" => {
                    println!("Available REPL commands:");
                    println!("  :help, :h      Show this help message");
                    println!("  :net, :p       Print current Interaction Net graph");
                    println!("  :step, :s      Perform one reduction step");
                    println!("  :eval, :e      Reduce to Normal Form");
                    println!("  :trace, :t     Run Gray-Code Hamiltonian Walk trace");
                    println!("  :spectrum, :sp Analyze F1 phase spectrum & Galois invariants");
                    println!("  :reset, :r     Clear all nets and reset engine");
                    println!("  :quit, :q      Exit REPL");
                    println!("\nF1 Language Syntax Examples:");
                    println!("  net z = Zero;");
                    println!("  net r1 = R(1/2);");
                    println!("  link z ~ r1;");
                    println!("  eval;");
                }
                ":net" | ":p" => {
                    println!("{}", evaluator.net.display_graph());
                }
                ":step" | ":s" => {
                    let (_reduced, msg) = evaluator.step_one();
                    println!("{}", msg);
                }
                ":eval" | ":e" => {
                    let steps = evaluator.eval_full(1000);
                    println!("Evaluated to normal form in {} steps.", steps);
                }
                ":trace" | ":t" => {
                    let trace = evaluator.net.trace_gray_code();
                    println!("{}", evaluator.format_trace(&trace));
                }
                ":spectrum" | ":sp" => {
                    let spec = evaluator.analyze_spectrum();
                    println!("{}", evaluator.format_spectrum(&spec));
                }
                ":reset" | ":r" => {
                    evaluator = Evaluator::new();
                    println!("Engine reset.");
                }
                cmd => {
                    println!("Unknown command '{}'. Type ':help' for commands.", cmd);
                }
            }
            continue;
        }

        match evaluator.execute_code(trimmed) {
            Ok(output) => {
                if !output.is_empty() {
                    println!("{}", output);
                }
            }
            Err(err) => {
                eprintln!("Error: {}", err);
            }
        }
    }
}
