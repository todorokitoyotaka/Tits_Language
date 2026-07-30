use tits::engine::Evaluator;
use tits::repl::run_repl;
use std::env;
use std::fs;
use std::process;

fn main() {
    let args: Vec<String> = env::args().collect();

    if args.len() == 1 {
        run_repl();
        return;
    }

    let command = args[1].as_str();

    match command {
        "repl" => {
            run_repl();
        }
        "run" => {
            if args.len() < 3 {
                eprintln!("Usage: tits run <file.f1>");
                process::exit(1);
            }
            let filename = &args[2];
            run_file(filename, ExecutionMode::Run);
        }
        "trace" => {
            if args.len() < 3 {
                eprintln!("Usage: tits trace <file.f1>");
                process::exit(1);
            }
            let filename = &args[2];
            run_file(filename, ExecutionMode::Trace);
        }
        "spectrum" => {
            if args.len() < 3 {
                eprintln!("Usage: tits spectrum <file.f1>");
                process::exit(1);
            }
            let filename = &args[2];
            run_file(filename, ExecutionMode::Spectrum);
        }
        "graph" => {
            if args.len() < 3 {
                eprintln!("Usage: tits graph <file.f1>");
                process::exit(1);
            }
            let filename = &args[2];
            run_file(filename, ExecutionMode::Graph);
        }
        "-h" | "--help" | "help" => {
            print_help();
        }
        filename => {
            // file が指定された場合のデフォルト実行
            run_file(filename, ExecutionMode::Run);
        }
    }
}

enum ExecutionMode {
    Run,
    Trace,
    Spectrum,
    Graph,
}

fn run_file(filename: &str, mode: ExecutionMode) {
    let content = match fs::read_to_string(filename) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("Failed to read file '{}': {}", filename, e);
            process::exit(1);
        }
    };

    let mut evaluator = Evaluator::new();
    println!("--- Executing F1 Program: {} ---", filename);

    match evaluator.execute_code(&content) {
        Ok(output) => {
            if !output.is_empty() {
                println!("{}", output);
            }
        }
        Err(err) => {
            eprintln!("Execution Error: {}", err);
            process::exit(1);
        }
    }

    match mode {
        ExecutionMode::Run => {}
        ExecutionMode::Trace => {
            let trace = evaluator.net.trace_gray_code();
            println!("\n{}", evaluator.format_trace(&trace));
        }
        ExecutionMode::Spectrum => {
            let spec = evaluator.analyze_spectrum();
            println!("\n{}", evaluator.format_spectrum(&spec));
        }
        ExecutionMode::Graph => {
            println!("\n{}", evaluator.net.display_graph());
        }
    }
}

fn print_help() {
    println!("Tits (F1) プログラミング言語 CLI Command Line Interface");
    println!("Usage:");
    println!("  tits                       Launch REPL mode");
    println!("  tits repl                  Launch REPL mode");
    println!("  tits run <file.f1>         Execute F1 script");
    println!("  tits trace <file.f1>       Execute script & output Gray-Code Hamiltonian Walk");
    println!("  tits spectrum <file.f1>    Execute script & output F1 Phase Spectrum");
    println!("  tits graph <file.f1>       Execute script & display net topology graph");
}
