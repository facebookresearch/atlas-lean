/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.HierarchicalPartition
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Lattice.Nat

/-!
# Exploration trees of a hierarchical partition

For a branching factor `K`, the nodes are the pairs `(h, i)` with `i : Fin (K ^ h)`, the labels of
the cells of a hierarchical partition with branching factor `K`, and the children of `(h, i)` are
the nodes `(h + 1, K * i + k)` for `k : Fin K`. For a set `T` of nodes, a leaf of `T` is a node of
`T` none of whose children is in `T`, and expanding a leaf `n` adds its `K` children to `T`. An
exploration tree is a set of nodes obtained from `{(0, 0)}` by finitely many expansions of leaves;
its expanded nodes are its nodes that are not leaves. The depth of a nonempty finite set of nodes
is the largest depth of its nodes. The optimistic optimization algorithms DOO and SOO grow an
exploration tree, one expansion at a time.

## Main definitions

* `Node K`: the nodes `(h, i)`, `i : Fin (K ^ h)`; `Node.root` and `Node.child`.
* `IsLeaf T n`: `n` is a leaf of the set of nodes `T`; `expand T n`: `T` with the children of `n`
  added.
* `IsExplorationTreeAfter t T`: `T` is obtained from `{(0, 0)}` by `t` expansions of leaves.
* `IsExplorationTree T`: `T` is an exploration tree, `IsExplorationTreeAfter t T` for some `t`.
* `expandedNodes T`: the nodes of `T` that are not leaves of `T`.
* `depth T`: the largest depth of the nodes of `T`, for `T` nonempty and finite.

## Main statements

* `IsExplorationTree.finite`: an exploration tree is finite.
* `IsExplorationTreeAfter.ncard_expandedNodes`: for `K ≥ 1`, an exploration tree obtained by `t`
  expansions has exactly `t` expanded nodes. A hierarchical partition with branching factor `K`
  has `0 < K` (`HierarchicalPartition.branching_pos`); for `K = 0`, an expansion adds nothing and
  the root stays a leaf.
* `le_depth`, `exists_fst_eq_depth`: the depth of a nonempty finite set of nodes is the largest
  depth of its nodes; `isLeaf_of_fst_eq_depth`, `IsExplorationTree.exists_isLeaf`: a node of
  largest depth of a finite set of nodes is a leaf, so every exploration tree has a leaf.

## Conventions

Depths and indices are counted from `0`: the node `(h, i)` is `⟨h, i⟩ : Σ h, Fin (K ^ h)`, the
root is `(0, 0)`, and the child `k : Fin K` of `(h, i)` is `(h + 1, K * i + k)`, the labelling of
`HierarchicalPartition`. The notions take only the branching factor `K`, not the cells of a
partition. `IsLeaf`, `expand` and `expandedNodes` are defined for every set of nodes, `expand` for
every node, and `depth` for every set of nodes, as a supremum in `ℕ`.

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.1.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.3.
-/

@[expose] public section

open Set

namespace Cslib.MachineLearning.OptimisticOptimization

/- The nodes `(h, i)`, `i : Fin (K ^ h)`, of a hierarchical partition with branching factor `K`:
the depth `h` and the index `i` of the cell `HierarchicalPartition.cell h i`. -/
abbrev Node (K : ℕ) : Type := Σ h : ℕ, Fin (K ^ h)

namespace Node

variable {K : ℕ}

/- The root `(0, 0)`, the only node of depth `0`. -/
def root : Node K := ⟨0, ⟨0, Nat.one_pos⟩⟩

/- The child `(h + 1, K * i + k)` of the node `n = (h, i)`, for `k : Fin K`. -/
def child (n : Node K) (k : Fin K) : Node K :=
  ⟨n.1 + 1, ⟨K * n.2 + k, HierarchicalPartition.child_lt n.2 k⟩⟩

@[simp]
theorem fst_child (n : Node K) (k : Fin K) : (n.child k).1 = n.1 + 1 := rfl

theorem ext_iff' {m n : Node K} : m = n ↔ m.1 = n.1 ∧ (m.2 : ℕ) = n.2 := by
  obtain ⟨h, i⟩ := m
  obtain ⟨h', i'⟩ := n
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, hi⟩
    exact congrArg _ (Fin.ext hi)

theorem child_inj {m n : Node K} {k k' : Fin K} :
    m.child k = n.child k' ↔ m = n ∧ k = k' := by
  refine ⟨fun h ↦ ?_, fun ⟨hmn, hkk'⟩ ↦ hmn ▸ hkk' ▸ rfl⟩
  obtain ⟨hd, hi⟩ := ext_iff'.1 h
  have hK : 0 < K := Fin.pos k
  have e₁ := (Nat.div_mod_unique hK).2 ⟨(rfl : (k : ℕ) + K * m.2 = _), k.2⟩
  have e₂ := (Nat.div_mod_unique hK).2 ⟨(rfl : (k' : ℕ) + K * n.2 = _), k'.2⟩
  simp only [child, Nat.add_comm (K * _)] at hi e₁ e₂
  rw [hi] at e₁
  exact ⟨ext_iff'.2 ⟨by simpa using hd, e₁.1.symm.trans e₂.1⟩,
    Fin.ext (e₁.2.symm.trans e₂.2)⟩

theorem child_ne_root (n : Node K) (k : Fin K) : n.child k ≠ root :=
  fun h ↦ Nat.succ_ne_zero _ (ext_iff'.1 h).1

/- A node of depth `0` is the root. -/
theorem eq_root_of_fst_eq_zero {m : Node K} (h : m.1 = 0) : m = root := by
  obtain ⟨d, i⟩ := m
  simp only at h
  subst h
  have := i.2
  simp only [pow_zero, Nat.lt_one_iff] at this
  exact ext_iff'.2 ⟨rfl, this⟩

end Node

open Node

variable {K : ℕ}

/- A leaf of a set `T` of nodes: a node `n ∈ T` none of whose children `n.child k`, `k : Fin K`,
belongs to `T`. -/
def IsLeaf (T : Set (Node K)) (n : Node K) : Prop := n ∈ T ∧ ∀ k, n.child k ∉ T

/- Expanding the node `n` of `T`: the set `T` with the `K` children `n.child k`, `k : Fin K`, of
`n` added. It is defined for every node; exploration trees expand only leaves. -/
def expand (T : Set (Node K)) (n : Node K) : Set (Node K) := T ∪ range n.child

/- `IsExplorationTreeAfter t T`: the set `T` of nodes is obtained from `{(0, 0)}` by `t` expansions
of leaves. -/
inductive IsExplorationTreeAfter : ℕ → Set (Node K) → Prop
  | root : IsExplorationTreeAfter 0 {Node.root}
  | expand {t : ℕ} {T : Set (Node K)} {n : Node K} :
      IsExplorationTreeAfter t T → IsLeaf T n → IsExplorationTreeAfter (t + 1) (expand T n)

/-- **Exploration trees.** For a branching factor `K`, the nodes are the pairs `(h, i)` with
`h : ℕ` and `i : Fin (K ^ h)`, that is `0 ≤ i ≤ K ^ h - 1` (`Node K`), and the children of a node
`(h, i)` are the `K` nodes `(h + 1, K * i + k)`, `k : Fin K` (`Node.child`). For a set `T` of
nodes, a leaf of `T` is a node of `T` none of whose children belongs to `T` (`IsLeaf`), and
expanding a leaf `(h, i)` of `T` replaces `T` by `T ∪ {(h + 1, K * i + k) : k : Fin K}`, the set
`T` with the `K` children of `(h, i)` added (`expand`). `IsExplorationTree T`: `T` is an
exploration tree, a set of nodes obtained from `{(0, 0)}` by finitely many expansions of leaves,
that is, by `t` of them for some `t : ℕ` (`IsExplorationTreeAfter t T`).

Exploration trees are defined for an integer `K ≥ 1`; this definition is stated for every
`K : ℕ`, as an extension. For `K = 0` a node has no children, so expanding a leaf adds nothing. -/
def IsExplorationTree (T : Set (Node K)) : Prop := ∃ t, IsExplorationTreeAfter t T

/-- **Expanded nodes of an exploration tree.** The expanded nodes of a set `T` of nodes, such as an
exploration tree: its nodes that are not leaves of `T`, that is, the nodes of `T` at least one of
whose children belongs to `T` (`mem_expandedNodes`).

Expanded nodes are defined for an integer `K ≥ 1` and an exploration tree `T`; this definition
is stated for every `K : ℕ` and every set of nodes, as an extension. -/
def expandedNodes (T : Set (Node K)) : Set (Node K) := {n | n ∈ T ∧ ¬ IsLeaf T n}

/-- **Depth of a finite set of nodes.** The depth of a set `T` of nodes: `sSup` in `ℕ` of the
depths `h` of its nodes `(h, i) ∈ T`, that is, the least upper bound of these depths when they are
bounded above, hence `0` for the empty set, and `0` by the convention of `ℕ`'s `sSup` when they are
not bounded above. For a nonempty finite set `T` it is the largest depth `h` of a node
`(h, i) ∈ T`, the maximum of the nonempty finite set of the depths of the nodes of `T`: it is the
depth of a node of `T` (`exists_fst_eq_depth`) and bounds the depths of all of them (`le_depth`).

This definition is stated for every set of nodes, as an extension. -/
noncomputable def depth (T : Set (Node K)) : ℕ := sSup (Sigma.fst '' T)

theorem subset_expand (T : Set (Node K)) (n : Node K) : T ⊆ expand T n := subset_union_left

theorem child_mem_expand (T : Set (Node K)) (n : Node K) (k : Fin K) : n.child k ∈ expand T n :=
  Or.inr ⟨k, rfl⟩

theorem mem_expand {T : Set (Node K)} {n m : Node K} :
    m ∈ expand T n ↔ m ∈ T ∨ ∃ k, n.child k = m := Iff.rfl

theorem mem_expandedNodes {T : Set (Node K)} {n : Node K} :
    n ∈ expandedNodes T ↔ n ∈ T ∧ ∃ k, n.child k ∈ T := by
  simp only [expandedNodes, IsLeaf, mem_ofPred_eq, not_and, not_forall, not_not]
  exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, h' h⟩, fun ⟨h, h'⟩ ↦ ⟨h, fun _ ↦ h'⟩⟩

theorem expandedNodes_subset (T : Set (Node K)) : expandedNodes T ⊆ T := fun _ h ↦ h.1

@[simp]
theorem expandedNodes_singleton_root : expandedNodes ({Node.root} : Set (Node K)) = ∅ := by
  refine eq_empty_of_forall_notMem fun m hm ↦ ?_
  obtain ⟨hm, k, hk⟩ := mem_expandedNodes.1 hm
  exact child_ne_root m k (mem_singleton_iff.1 (mem_singleton_iff.1 hm ▸ hk))

theorem isLeaf_singleton_root : IsLeaf ({Node.root} : Set (Node K)) Node.root :=
  ⟨mem_singleton _, fun k hk ↦ child_ne_root _ k (mem_singleton_iff.1 hk)⟩

theorem le_depth {T : Set (Node K)} (hT : T.Finite) {n : Node K} (hn : n ∈ T) : n.1 ≤ depth T :=
  le_csSup (hT.image _).bddAbove ⟨n, hn, rfl⟩

theorem exists_fst_eq_depth {T : Set (Node K)} (hT : T.Finite) (hne : T.Nonempty) :
    ∃ n ∈ T, n.1 = depth T := by
  obtain ⟨n, hn, h⟩ := Nat.sSup_mem (hne.image _) (hT.image _).bddAbove
  exact ⟨n, hn, h⟩

/- A node of largest depth of a finite set of nodes is a leaf: its children are deeper. -/
theorem isLeaf_of_fst_eq_depth {T : Set (Node K)} (hT : T.Finite) {n : Node K} (hn : n ∈ T)
    (h : n.1 = depth T) : IsLeaf T n :=
  ⟨hn, fun k hk ↦ by have := le_depth hT hk; simp only [fst_child] at this; omega⟩

namespace IsExplorationTreeAfter

variable {t : ℕ} {T : Set (Node K)}

theorem root_mem (hT : IsExplorationTreeAfter t T) : Node.root ∈ T := by
  induction hT with
  | root => exact mem_singleton _
  | expand _ _ ih => exact subset_expand _ _ ih

theorem nonempty (hT : IsExplorationTreeAfter t T) : T.Nonempty := ⟨_, hT.root_mem⟩

theorem finite (hT : IsExplorationTreeAfter t T) : T.Finite := by
  induction hT with
  | root => exact finite_singleton _
  | expand _ _ ih => exact ih.union (finite_range _)

/- Every node of an exploration tree is the root or a child of one of its nodes. -/
theorem eq_root_or_exists_child (hT : IsExplorationTreeAfter t T) {m : Node K} (hm : m ∈ T) :
    m = Node.root ∨ ∃ p ∈ T, ∃ k, p.child k = m := by
  induction hT generalizing m with
  | root => exact Or.inl hm
  | @expand t T n _ _ ih =>
    rcases hm with hm | ⟨k, rfl⟩
    · exact (ih hm).imp_right fun ⟨p, hp, k, hpk⟩ ↦ ⟨p, subset_expand _ _ hp, k, hpk⟩
    · exact Or.inr ⟨n, subset_expand _ _ ‹IsLeaf T n›.1, k, rfl⟩

/- Expanding a leaf `n` of an exploration tree, for `1 ≤ K`, adds `n` to its expanded nodes. -/
theorem expandedNodes_expand (hK : 1 ≤ K) (hT : IsExplorationTreeAfter t T) {n : Node K}
    (hn : IsLeaf T n) :
    expandedNodes (OptimisticOptimization.expand T n) = insert n (expandedNodes T) := by
  ext m
  simp only [mem_insert_iff, mem_expandedNodes, mem_expand]
  constructor
  · rintro ⟨hm, k, hk⟩
    by_cases hmn : m = n
    · exact Or.inl hmn
    refine Or.inr ⟨?_, k, ?_⟩
    · rcases hm with hm | ⟨k₀, rfl⟩
      · exact hm
      rcases hk with hk | ⟨k', hk'⟩
      · rcases hT.eq_root_or_exists_child hk with h | ⟨p, hp, j, hpj⟩
        · exact absurd h (child_ne_root _ _)
        · exact absurd (child_inj.1 hpj).1 (fun h ↦ hn.2 k₀ (h ▸ hp))
      · exact absurd (child_inj.1 hk').1.symm hmn
    · rcases hk with hk | ⟨k', hk'⟩
      · exact hk
      · exact absurd (child_inj.1 hk').1.symm hmn
  · rintro (rfl | ⟨hm, k, hk⟩)
    · exact ⟨Or.inl hn.1, ⟨0, hK⟩, Or.inr ⟨_, rfl⟩⟩
    · exact ⟨Or.inl hm, k, Or.inl hk⟩

/-- **Number of expanded nodes of an exploration tree.** Let `K ≥ 1` and `t : ℕ`. An exploration
tree `T` obtained from `{(0, 0)}` by `t` expansions of leaves (`IsExplorationTreeAfter t T`), for
the branching factor `K`, has exactly `t` expanded nodes: `(expandedNodes T).ncard = t`, the
expanded nodes forming a finite set as `T` is finite. -/
theorem ncard_expandedNodes (hK : 1 ≤ K) (hT : IsExplorationTreeAfter t T) :
    (expandedNodes T).ncard = t := by
  induction hT with
  | root => simp
  | @expand t T n hT hn ih =>
    rw [expandedNodes_expand hK hT hn, ncard_insert_of_notMem _
      (hT.finite.subset (expandedNodes_subset _)), ih]
    exact fun h ↦ (mem_expandedNodes.1 h).2.elim fun k hk ↦ hn.2 k hk

theorem exists_isLeaf (hT : IsExplorationTreeAfter t T) : ∃ n, IsLeaf T n := by
  obtain ⟨n, hn, h⟩ := exists_fst_eq_depth hT.finite hT.nonempty
  exact ⟨n, isLeaf_of_fst_eq_depth hT.finite hn h⟩

end IsExplorationTreeAfter

namespace IsExplorationTree

variable {T : Set (Node K)}

theorem root_mem (hT : IsExplorationTree T) : Node.root ∈ T :=
  hT.elim fun _ h ↦ h.root_mem

/-- **An exploration tree is finite.** Every exploration tree `T` for the branching factor `K` is
a finite set of nodes.

The statement is made for an integer `K ≥ 1`; it holds for every `K : ℕ`, as an extension. -/
theorem finite (hT : IsExplorationTree T) : T.Finite :=
  hT.elim fun _ h ↦ h.finite

theorem exists_isLeaf (hT : IsExplorationTree T) : ∃ n, IsLeaf T n :=
  hT.elim fun _ h ↦ h.exists_isLeaf

end IsExplorationTree

end Cslib.MachineLearning.OptimisticOptimization
