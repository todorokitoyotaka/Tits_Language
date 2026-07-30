use crate::ast::{NodeType, Phase, PortId, Statement};
use crate::net::{InteractionNet, PortRef, TraceResult};
use crate::parser::{Lexer, Parser};
use crate::rules::{apply_rule, ReductionOutcome};
use std::collections::HashMap;

/// 一元体（F1）プログラミング言語の実行エンジン
pub struct Evaluator {
    pub net: InteractionNet,
    pub atom_templates: HashMap<String, AtomTemplate>,
    pub step_count: usize,
}

#[derive(Debug, Clone)]
pub struct AtomTemplate {
    pub name: String,
    pub ports: Vec<String>,
    pub links: Vec<(String, Option<PortId>, String, Option<PortId>)>,
}

#[derive(Debug, Clone)]
pub struct SpectrumResult {
    pub node_count: usize,
    pub wire_count: usize,
    pub active_pairs_count: usize,
    pub accum_phase: Phase,
    pub cantor_depth: usize,
    pub galois_invariants: Vec<u32>,
}

impl Evaluator {
    pub fn new() -> Self {
        Evaluator {
            net: InteractionNet::new(),
            atom_templates: HashMap::new(),
            step_count: 0,
        }
    }

    /// ソースコード文字列を一括実行する
    pub fn execute_code(&mut self, code: &str) -> Result<String, String> {
        let lexer = Lexer::new(code);
        let mut parser = Parser::new(lexer).map_err(|e| e.to_string())?;
        let stmts = parser.parse_program().map_err(|e| e.to_string())?;

        let mut output = String::new();
        for stmt in stmts {
            let res = self.execute_statement(&stmt)?;
            if !res.is_empty() {
                output.push_str(&res);
                output.push('\n');
            }
        }
        Ok(output)
    }

    /// 単一ステートメントを実行する
    pub fn execute_statement(&mut self, stmt: &Statement) -> Result<String, String> {
        match stmt {
            Statement::DefineNet { name, node_type } => {
                let id = self.net.add_node(name, node_type.clone());
                Ok(format!("Defined net '{}' (ID {}) as {}", name, id, node_type))
            }
            Statement::Link {
                from_name,
                from_port,
                to_name,
                to_port,
            } => {
                let f_id = *self
                    .net
                    .name_to_id
                    .get(from_name)
                    .ok_or_else(|| format!("Net '{}' not found", from_name))?;
                let t_id = *self
                    .net
                    .name_to_id
                    .get(to_name)
                    .ok_or_else(|| format!("Net '{}' not found", to_name))?;

                let f_port_id = from_port.unwrap_or(0);
                let t_port_id = to_port.unwrap_or(0);

                let pref1 = PortRef::new(f_id, f_port_id);
                let pref2 = PortRef::new(t_id, t_port_id);

                self.net.connect(pref1, pref2);
                Ok(format!("Linked {} ~ {}", pref1, pref2))
            }
            Statement::DefineAtom { name, ports, links } => {
                let tmpl = AtomTemplate {
                    name: name.clone(),
                    ports: ports.clone(),
                    links: links.clone(),
                };
                self.atom_templates.insert(name.clone(), tmpl);
                Ok(format!("Defined atom '{}' with {} ports", name, ports.len()))
            }
            Statement::Step => {
                let (_reduced, msg) = self.step_one();
                Ok(msg)
            }
            Statement::Eval => {
                let steps = self.eval_full(1000);
                Ok(format!("Evaluated to normal form in {} steps.", steps))
            }
            Statement::Trace => {
                let trace = self.net.trace_gray_code();
                Ok(self.format_trace(&trace))
            }
            Statement::Spectrum => {
                let spec = self.analyze_spectrum();
                Ok(self.format_spectrum(&spec))
            }
            Statement::Print => Ok(self.net.display_graph()),
        }
    }

    /// 1ステップ簡約の実行
    pub fn step_one(&mut self) -> (bool, String) {
        let active_pairs = self.net.find_active_pairs();
        if active_pairs.is_empty() {
            return (false, "No active pairs found (Normal Form reached).".to_string());
        }

        let (n1, n2) = active_pairs[0];
        let name1 = self.net.nodes.get(&n1).map(|n| n.name.clone()).unwrap_or_default();
        let name2 = self.net.nodes.get(&n2).map(|n| n.name.clone()).unwrap_or_default();

        match apply_rule(&mut self.net, n1, n2) {
            ReductionOutcome::Reduced => {
                self.step_count += 1;
                (
                    true,
                    format!("Step {}: Reduced active pair ({}:{}) ~ ({}:{})", self.step_count, n1, name1, n2, name2),
                )
            }
            ReductionOutcome::NoRuleMatched => (
                false,
                format!("Step {}: Active pair ({}:{}) ~ ({}:{}) matched no rewriting rule", self.step_count, n1, name1, n2, name2),
            ),
        }
    }

    /// 完全簡約 (ノーマルフォーム到達まで最大 max_steps 回ステップ実行)
    pub fn eval_full(&mut self, max_steps: usize) -> usize {
        let mut count = 0;
        while count < max_steps {
            let (reduced, _) = self.step_one();
            if !reduced {
                break;
            }
            count += 1;
        }
        count
    }

    /// 一元体 $\mathbb{F}_1$ 上の位相スペクトル解析
    pub fn analyze_spectrum(&self) -> SpectrumResult {
        let trace = self.net.trace_gray_code();
        let active_pairs = self.net.find_active_pairs();
        let wire_count = self.net.connections.len() / 2;

        let mut galois_invariants = Vec::new();
        for node in self.net.nodes.values() {
            if let NodeType::GaloisTwist(k) = node.node_type {
                galois_invariants.push(k);
            }
        }

        SpectrumResult {
            node_count: self.net.nodes.len(),
            wire_count,
            active_pairs_count: active_pairs.len(),
            accum_phase: trace.accum_phase,
            cantor_depth: trace.max_depth,
            galois_invariants,
        }
    }

    /// トレース結果のフォーマット
    pub fn format_trace(&self, trace: &TraceResult) -> String {
        let mut s = String::new();
        s.push_str("=== Gray-Code Topological Trace (Hamiltonian Walk) ===\n");
        s.push_str(&format!("  Accumulated Phase (Roots of Unity): {}\n", trace.accum_phase));
        s.push_str(&format!("  Total Topological Loops: {}\n", trace.total_loops));
        s.push_str(&format!("  Max Cantor Tree Depth: {}\n", trace.max_depth));
        s.push_str("  Wire Path Sequence:\n    ");

        for (i, pref) in trace.path.iter().enumerate() {
            if i > 0 {
                s.push_str(" -> ");
            }
            if i > 0 && i % 6 == 0 {
                s.push_str("\n    ");
            }
            let name = self.net.nodes.get(&pref.node_id).map(|n| n.name.as_str()).unwrap_or("?");
            s.push_str(&format!("{}[{}]", name, pref.port_id));
        }
        s.push('\n');
        s
    }

    /// スペクトル結果のフォーマット
    pub fn format_spectrum(&self, spec: &SpectrumResult) -> String {
        let mut s = String::new();
        s.push_str("=== F1 Phase Spectrum & Galois Invariant Analysis ===\n");
        s.push_str(&format!("  Total Nodes: {}\n", spec.node_count));
        s.push_str(&format!("  Total Active Wires: {}\n", spec.wire_count));
        s.push_str(&format!("  Active Pairs (Redexes): {}\n", spec.active_pairs_count));
        s.push_str(&format!("  Overall Phase Angle θ: {}\n", spec.accum_phase));
        s.push_str(&format!("  Cantor Set Branching Depth: {}\n", spec.cantor_depth));
        s.push_str(&format!("  Galois Automorphisms: {:?}\n", spec.galois_invariants));
        s
    }
}
