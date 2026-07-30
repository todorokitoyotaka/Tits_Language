use crate::ast::{NodeId, NodeType};
use crate::net::{InteractionNet, PortRef};

/// 簡約結果の状態
#[derive(Debug, PartialEq, Eq)]
pub enum ReductionOutcome {
    Reduced,
    NoRuleMatched,
}

/// アクティブ対（主ポート 0 同士が接続された 2 ノード）に対する書き換えルールを適用
pub fn apply_rule(net: &mut InteractionNet, n1_id: NodeId, n2_id: NodeId) -> ReductionOutcome {
    let node1 = match net.nodes.get(&n1_id) {
        Some(n) => n.clone(),
        None => return ReductionOutcome::NoRuleMatched,
    };
    let node2 = match net.nodes.get(&n2_id) {
        Some(n) => n.clone(),
        None => return ReductionOutcome::NoRuleMatched,
    };

    // Rule 1: Zero ~ Zero (Annihilation)
    if matches!(node1.node_type, NodeType::Zero) && matches!(node2.node_type, NodeType::Zero) {
        net.remove_node(n1_id);
        net.remove_node(n2_id);
        return ReductionOutcome::Reduced;
    }

    // Rule 2: Zero ~ Rotate(θ) or Rotate(θ) ~ Zero
    if (matches!(node1.node_type, NodeType::Zero) && matches!(node2.node_type, NodeType::Rotate(_)))
        || (matches!(node1.node_type, NodeType::Rotate(_)) && matches!(node2.node_type, NodeType::Zero))
    {
        let (zero_id, rot_id) = if matches!(node1.node_type, NodeType::Zero) {
            (n1_id, n2_id)
        } else {
            (n2_id, n1_id)
        };

        // Rotate ノードの Aux ポート (1) の接続先を取得
        let rot_aux = PortRef::new(rot_id, 1);
        let conn_target = net.get_connected(rot_aux);

        // Rotate ノードを削除
        net.remove_node(rot_id);

        // Zero ノードは残し、接続先があった場合は Zero (0) と直結
        if let Some(target) = conn_target {
            net.connect(PortRef::new(zero_id, 0), target);
        }

        return ReductionOutcome::Reduced;
    }

    // Rule 3: Rotate(a) ~ Rotate(b) (Phase Fusion)
    if let (NodeType::Rotate(p1), NodeType::Rotate(p2)) = (&node1.node_type, &node2.node_type) {
        let combined_phase = p1.add(*p2);

        let aux1 = net.get_connected(PortRef::new(n1_id, 1));
        let aux2 = net.get_connected(PortRef::new(n2_id, 1));

        net.remove_node(n1_id);
        net.remove_node(n2_id);

        if combined_phase.is_zero() {
            // 位相が0になれば消滅し、aux1 ↔ aux2 を直結
            if let (Some(t1), Some(t2)) = (aux1, aux2) {
                net.connect(t1, t2);
            }
        } else {
            // 合成位相 Rotate(combined) ノードを新設
            let new_name = format!("R_fused_{}", combined_phase);
            let new_id = net.add_node(&new_name, NodeType::Rotate(combined_phase));
            if let Some(t1) = aux1 {
                net.connect(PortRef::new(new_id, 0), t1);
            }
            if let Some(t2) = aux2 {
                net.connect(PortRef::new(new_id, 1), t2);
            }
        }

        return ReductionOutcome::Reduced;
    }

    // Rule 4: Pair ~ Pair or Fork ~ Fork (Interaction Decomposition)
    if (matches!(node1.node_type, NodeType::Pair) && matches!(node2.node_type, NodeType::Pair))
        || (matches!(node1.node_type, NodeType::Fork) && matches!(node2.node_type, NodeType::Fork))
    {
        let aux1_1 = net.get_connected(PortRef::new(n1_id, 1));
        let aux1_2 = net.get_connected(PortRef::new(n1_id, 2));
        let aux2_1 = net.get_connected(PortRef::new(n2_id, 1));
        let aux2_2 = net.get_connected(PortRef::new(n2_id, 2));

        net.remove_node(n1_id);
        net.remove_node(n2_id);

        if let (Some(t1), Some(t2)) = (aux1_1, aux2_1) {
            net.connect(t1, t2);
        }
        if let (Some(t1), Some(t2)) = (aux1_2, aux2_2) {
            net.connect(t1, t2);
        }

        return ReductionOutcome::Reduced;
    }

    // Rule 5: Zero ~ Pair or Zero ~ Fork (Zero Propagation)
    if (matches!(node1.node_type, NodeType::Zero) && (matches!(node2.node_type, NodeType::Pair) || matches!(node2.node_type, NodeType::Fork)))
        || (matches!(node2.node_type, NodeType::Zero) && (matches!(node1.node_type, NodeType::Pair) || matches!(node1.node_type, NodeType::Fork)))
    {
        let (zero_id, pair_id) = if matches!(node1.node_type, NodeType::Zero) {
            (n1_id, n2_id)
        } else {
            (n2_id, n1_id)
        };

        let aux1 = net.get_connected(PortRef::new(pair_id, 1));
        let aux2 = net.get_connected(PortRef::new(pair_id, 2));

        net.remove_node(zero_id);
        net.remove_node(pair_id);

        let z1_id = net.add_node("Zero_prop1", NodeType::Zero);
        let z2_id = net.add_node("Zero_prop2", NodeType::Zero);

        if let Some(t1) = aux1 {
            net.connect(PortRef::new(z1_id, 0), t1);
        }
        if let Some(t2) = aux2 {
            net.connect(PortRef::new(z2_id, 0), t2);
        }

        return ReductionOutcome::Reduced;
    }

    // Rule 6: GaloisTwist(k) ~ Rotate(θ) (Galois Action)
    if (matches!(node1.node_type, NodeType::GaloisTwist(_)) && matches!(node2.node_type, NodeType::Rotate(_)))
        || (matches!(node2.node_type, NodeType::GaloisTwist(_)) && matches!(node1.node_type, NodeType::Rotate(_)))
    {
        let (g_node, r_node) = if matches!(node1.node_type, NodeType::GaloisTwist(_)) {
            (&node1, &node2)
        } else {
            (&node2, &node1)
        };

        if let (NodeType::GaloisTwist(k), NodeType::Rotate(theta)) = (&g_node.node_type, &r_node.node_type) {
            let new_theta = theta.mul_scalar(*k as i32);
            let g_aux = net.get_connected(PortRef::new(g_node.id, 1));
            let r_aux = net.get_connected(PortRef::new(r_node.id, 1));

            net.remove_node(g_node.id);
            net.remove_node(r_node.id);

            let new_r_id = net.add_node(&format!("R_galois_{}", new_theta), NodeType::Rotate(new_theta));
            if let Some(t1) = g_aux {
                net.connect(PortRef::new(new_r_id, 0), t1);
            }
            if let Some(t2) = r_aux {
                net.connect(PortRef::new(new_r_id, 1), t2);
            }

            return ReductionOutcome::Reduced;
        }
    }

    // Rule 7: GaloisTwist(k) ~ Zero
    if (matches!(node1.node_type, NodeType::GaloisTwist(_)) && matches!(node2.node_type, NodeType::Zero))
        || (matches!(node2.node_type, NodeType::Zero) && matches!(node1.node_type, NodeType::GaloisTwist(_)))
    {
        let (g_id, z_id) = if matches!(node1.node_type, NodeType::GaloisTwist(_)) {
            (n1_id, n2_id)
        } else {
            (n2_id, n1_id)
        };

        let g_aux = net.get_connected(PortRef::new(g_id, 1));
        net.remove_node(g_id);
        net.remove_node(z_id);

        let new_z_id = net.add_node("Zero_galois", NodeType::Zero);
        if let Some(t1) = g_aux {
            net.connect(PortRef::new(new_z_id, 0), t1);
        }

        return ReductionOutcome::Reduced;
    }

    ReductionOutcome::NoRuleMatched
}
