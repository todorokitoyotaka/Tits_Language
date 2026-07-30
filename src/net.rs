use crate::ast::{NodeId, NodeType, Phase, PortId};
use std::collections::{HashMap, HashSet};
use std::fmt;

#[derive(Debug, Clone)]
pub struct Node {
    pub id: NodeId,
    pub name: String,
    pub node_type: NodeType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PortRef {
    pub node_id: NodeId,
    pub port_id: PortId,
}

impl PortRef {
    pub fn new(node_id: NodeId, port_id: PortId) -> Self {
        PortRef { node_id, port_id }
    }
}

impl fmt::Display for PortRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}", self.node_id, self.port_id)
    }
}

/// 幾何学的相互作用ネット (Interaction Net Graph)
#[derive(Debug, Clone)]
pub struct InteractionNet {
    pub nodes: HashMap<NodeId, Node>,
    pub name_to_id: HashMap<String, NodeId>,
    pub connections: HashMap<PortRef, PortRef>,
    next_node_id: NodeId,
}

impl InteractionNet {
    pub fn new() -> Self {
        InteractionNet {
            nodes: HashMap::new(),
            name_to_id: HashMap::new(),
            connections: HashMap::new(),
            next_node_id: 1,
        }
    }

    /// 新しいノードを追加する
    pub fn add_node(&mut self, name: &str, node_type: NodeType) -> NodeId {
        let id = self.next_node_id;
        self.next_node_id += 1;
        let node = Node {
            id,
            name: name.to_string(),
            node_type,
        };
        self.name_to_id.insert(name.to_string(), id);
        self.nodes.insert(id, node);
        id
    }

    /// ワイヤー（2つのポート）を接続する
    pub fn connect(&mut self, p1: PortRef, p2: PortRef) {
        // 既存の接続をクリア
        if let Some(old) = self.connections.remove(&p1) {
            self.connections.remove(&old);
        }
        if let Some(old) = self.connections.remove(&p2) {
            self.connections.remove(&old);
        }

        self.connections.insert(p1, p2);
        self.connections.insert(p2, p1);
    }

    /// ポートの接続先を取得する
    pub fn get_connected(&self, p: PortRef) -> Option<PortRef> {
        self.connections.get(&p).copied()
    }

    /// ワイヤーを切断する
    pub fn disconnect(&mut self, p: PortRef) {
        if let Some(other) = self.connections.remove(&p) {
            self.connections.remove(&other);
        }
    }

    /// ノードを削除する（関連する接続も削除）
    pub fn remove_node(&mut self, id: NodeId) -> Option<Node> {
        if let Some(node) = self.nodes.remove(&id) {
            self.name_to_id.remove(&node.name);
            for port in 0..node.node_type.arity() {
                let pref = PortRef::new(id, port);
                if let Some(other) = self.connections.remove(&pref) {
                    self.connections.remove(&other);
                }
            }
            Some(node)
        } else {
            None
        }
    }

    /// 主ポート (Principal Port = 0) 同士が繋がっているアクティブ対 (Active Pair / Redex) を検出する
    pub fn find_active_pairs(&self) -> Vec<(NodeId, NodeId)> {
        let mut pairs = Vec::new();
        let mut visited = HashSet::new();

        for (&n1_id, n1) in &self.nodes {
            if visited.contains(&n1_id) {
                continue;
            }
            let p1 = PortRef::new(n1_id, n1.node_type.principal_port());
            if let Some(p2) = self.get_connected(p1) {
                if let Some(n2) = self.nodes.get(&p2.node_id) {
                    if p2.port_id == n2.node_type.principal_port() {
                        // 主ポート同士が結合している
                        if !visited.contains(&n2.id) {
                            visited.insert(n1_id);
                            visited.insert(n2.id);
                            pairs.push((n1_id, n2.id));
                        }
                    }
                }
            }
        }
        pairs
    }

    /// 一筆書き（Gray Code / Wire-scan Topological Trace）
    /// ネット全体を可逆巡回トレースし、累積位相、ループ数、分岐の深さを求める。
    pub fn trace_gray_code(&self) -> TraceResult {
        let mut visited_ports = HashSet::new();
        let mut total_loops = 0;
        let mut accum_phase = Phase::zero();
        let mut path = Vec::new();
        let mut depth_counts = HashMap::new();

        // 走査の開始対象（Zero ノード優先、なければ最小IDのポート）
        let mut start_ports = Vec::new();
        for (&id, node) in &self.nodes {
            if matches!(node.node_type, NodeType::Zero) {
                start_ports.push(PortRef::new(id, 0));
            }
        }
        for (&id, node) in &self.nodes {
            for p in 0..node.node_type.arity() {
                let pref = PortRef::new(id, p);
                if !start_ports.contains(&pref) {
                    start_ports.push(pref);
                }
            }
        }

        for start in start_ports {
            if visited_ports.contains(&start) {
                continue;
            }

            let mut curr = start;
            let mut loop_phase = Phase::zero();
            let mut current_path = Vec::new();
            let mut is_loop = false;

            while !visited_ports.contains(&curr) {
                visited_ports.insert(curr);
                current_path.push(curr);

                let node = match self.nodes.get(&curr.node_id) {
                    Some(n) => n,
                    None => break,
                };

                // ノード通過時の位相変調と深さ集計
                match &node.node_type {
                    NodeType::Rotate(p) => {
                        loop_phase = loop_phase.add(*p);
                    }
                    NodeType::GaloisTwist(k) => {
                        loop_phase = loop_phase.mul_scalar(*k as i32);
                    }
                    NodeType::Fork | NodeType::Pair => {
                        *depth_counts.entry(node.id).or_insert(0) += 1;
                    }
                    _ => {}
                }

                // 次のポートへ移動（ノード内遷移 -> ワイヤー遷移）
                let next_port_in_node = (curr.port_id + 1) % node.node_type.arity();
                let internal_target = PortRef::new(curr.node_id, next_port_in_node);
                visited_ports.insert(internal_target);

                if let Some(next_connected) = self.get_connected(internal_target) {
                    if next_connected == start {
                        is_loop = true;
                        break;
                    }
                    curr = next_connected;
                } else {
                    break;
                }
            }

            if is_loop {
                total_loops += 1;
            }
            accum_phase = accum_phase.add(loop_phase);
            path.extend(current_path);
        }

        TraceResult {
            path,
            accum_phase,
            total_loops,
            max_depth: depth_counts.values().cloned().max().unwrap_or(0),
        }
    }

    /// ネット構造を視覚的な文字列として出力
    pub fn display_graph(&self) -> String {
        let mut s = String::new();
        s.push_str("=== Interaction Net Topo-Graph ===\n");
        if self.nodes.is_empty() {
            s.push_str("  (empty net)\n");
            return s;
        }

        for (id, node) in &self.nodes {
            s.push_str(&format!("  [{}] Node '{}' ({})\n", id, node.name, node.node_type));
            for p in 0..node.node_type.arity() {
                let pref = PortRef::new(*id, p);
                let conn_str = match self.get_connected(pref) {
                    Some(target) => {
                        let t_node = self.nodes.get(&target.node_id);
                        let name = t_node.map(|n| n.name.as_str()).unwrap_or("?");
                        format!("~> {}.{} ('{}')", target.node_id, target.port_id, name)
                    }
                    None => "unconnected".to_string(),
                };
                let port_name = if p == node.node_type.principal_port() {
                    "Principal (0)"
                } else {
                    "Auxiliary"
                };
                s.push_str(&format!("    Port {}: {} {}\n", p, port_name, conn_str));
            }
        }
        s
    }
}

/// 一筆書きスキャン（Gray Code Walk）結果
#[derive(Debug, Clone)]
pub struct TraceResult {
    pub path: Vec<PortRef>,
    pub accum_phase: Phase,
    pub total_loops: usize,
    pub max_depth: usize,
}
