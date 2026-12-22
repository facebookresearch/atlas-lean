/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.StoSOO
import CSLibExt.MachineLearning.OptimisticOptimization.StoSOODepth

/-!
# The runs of StoSOO exist

The conditions on the parameters in the definition of a run of StoSOO (`StoSOO.IsRun`) are
`1 ≤ k`, `k + 1 ≤ n ≤ k m_H`, where `m_H` is the number of centers of the nodes of depth at most
`H`, and `0 < δ < 1`. Under them, for every hierarchical partition, rule to break ties and reward
sequence, StoSOO makes its `n` evaluations, so it has a run (`StoSOO.exists_isRun`). These
conditions supply the run required by the depth and loss bounds; their other hypotheses are
unchanged.

## Main statements

* `StoSOO.exists_isRun`: the runs of StoSOO exist.

## Proof outline

Every b-value is at least `0`, so in each sweep, which starts with `v_max = 0`, the step at the
shallowest depth at most `h_top` where the tree has a leaf evaluates the center of a leaf or expands
it. Such a depth exists while fewer than `n` evaluations are made: otherwise `h_top = H`, since a
node of largest depth is a leaf, every node of depth at most `H` belongs to the tree and is
expanded, so every center of depth at most `H` has `k` evaluations (`StoSOO.le_count_of_child_mem`),
`k m_H ≥ n` in all. Each sweep thus adds an evaluation or a node of depth at most `H + 1` to the
tree, and there are finitely many such nodes, so the evaluations reach `n`. They grow one at a time,
so the first step with `n` evaluations ends a run.

## References

* M. Valko, A. Carpentier and R. Munos, *Stochastic Simultaneous Optimistic Optimization*,
  Proceedings of the 30th International Conference on Machine Learning, PMLR 28(2), 2013,
  19–27, Algorithm 1 (p. 21), whose counter `t` starts at `0`.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  HAL version hal-00747575v5, Section 4.2, Figure 4.8 (p. 77), whose counter `t` starts at `1`.
-/

@[expose] public section

open Finset unitInterval

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

/- For `1 ≤ K`, every child of an expanded node of an exploration tree belongs to the tree. -/
private theorem child_mem_of_mem_expandedNodes (hK : 1 ≤ K) {t : ℕ} {T : Set (Node K)}
    (hT : IsExplorationTreeAfter t T) {a : Node K} (ha : a ∈ expandedNodes T) (c : Fin K) :
    a.child c ∈ T := by
  induction hT generalizing a with
  | root =>
    rw [expandedNodes_singleton_root] at ha
    exact absurd ha (Set.notMem_empty a)
  | @expand t T n hT hn ih =>
    rw [IsExplorationTreeAfter.expandedNodes_expand hK hT hn] at ha
    rcases Set.mem_insert_iff.1 ha with rfl | ha
    · exact child_mem_expand T a c
    · exact Set.subset_union_left (ih ha)

/- For `1 ≤ K`, every node of depth `d + 1` is a child of a node of depth `d`. -/
private theorem exists_child_eq (hK : 0 < K) {a : Node K} {d : ℕ} (ha : a.1 = d + 1) :
    ∃ p : Node K, p.1 = d ∧ ∃ c : Fin K, p.child c = a := by
  obtain ⟨h, i⟩ := a
  simp only at ha
  subst ha
  have hi : (i : ℕ) / K < K ^ d := by
    rw [Nat.div_lt_iff_lt_mul hK, ← pow_succ]
    exact i.2
  refine ⟨⟨d, ⟨(i : ℕ) / K, hi⟩⟩, rfl, ⟨(i : ℕ) % K, Nat.mod_lt _ hK⟩, ?_⟩
  rw [Node.ext_iff']
  exact ⟨rfl, Nat.div_add_mod _ _⟩

/- For `1 ≤ K`, if no node of depth at most `H` of an exploration tree is a leaf, every node of
depth at most `H` is an expanded node of the tree. -/
private theorem mem_expandedNodes_of_not_isLeaf (hK : 0 < K) {t : ℕ} {T : Set (Node K)}
    (hT : IsExplorationTreeAfter t T) {H : ℕ} (hl : ∀ a ∈ T, a.1 ≤ H → ¬ IsLeaf T a) :
    ∀ d ≤ H, ∀ a : Node K, a.1 = d → a ∈ expandedNodes T
  | 0, _, a, ha => by
    obtain rfl : a = Node.root := Node.eq_root_of_fst_eq_zero ha
    exact ⟨hT.root_mem, hl _ hT.root_mem (Nat.zero_le H)⟩
  | d + 1, hd, a, ha => by
    obtain ⟨p, hp, c, rfl⟩ := exists_child_eq hK ha
    have hpe := mem_expandedNodes_of_not_isLeaf hK hT hl d (by omega) p hp
    have hmem := child_mem_of_mem_expandedNodes hK hT hpe c
    exact ⟨hmem, hl _ hmem (by rw [Node.fst_child]; omega)⟩

namespace StoSOO

variable (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
  (b : List (Node K) → Node K → EReal)

/- The tree of StoSOO has only nodes of depth at most `H + 1`. -/
private theorem tree_subset_nodesUpTo :
    ∀ j, (state P k H τ b j).tree ⊆ nodesUpTo K (H + 1)
  | 0 => by
    intro a ha
    simp only [state, init, mem_singleton] at ha
    subst ha
    exact mem_nodesUpTo.2 (Nat.zero_le _)
  | j + 1 => by
    have ih := tree_subset_nodesUpTo j
    have htop := top_le_state P k H τ b j
    rw [state_succ]
    unfold step
    split_ifs with h1 h2 h3 h4
    · exact ih
    · exact ih
    · refine union_subset ih (image_subset_iff.2 fun c _ ↦ mem_nodesUpTo.2 ?_)
      have := (mem_filter.1 (τ.argmax_mem h2 (b (state P k H τ b j).evals))).2.1
      rw [Node.fst_child]
      omega
    · exact ih
    · exact ih

/- The counts at distinct points add up to at most the number of evaluations. -/
private theorem sum_count_le_length (S : Finset X) :
    ∀ ev : List (Node K), ∑ x ∈ S, count P ev x ≤ ev.length
  | [] => by simp [count_nil]
  | a :: ev => by
    classical
    have ih := sum_count_le_length S ev
    simp only [count_cons, sum_add_distrib, List.length_cons]
    have : ∑ x ∈ S, (if point P a = x then 1 else 0) ≤ 1 := by
      rw [sum_ite_eq]
      split_ifs <;> omega
    omega

/- A sweep starts at the level `0`, with `v_max = 0` and the largest depth `min (depth T) H` for
its tree `T`. -/
private theorem sweepStart_spec :
    ∀ s, (state P k H τ b (sweepStart P k H τ b s)).level = 0 ∧
      (state P k H τ b (sweepStart P k H τ b s)).vmax = 0 ∧
      (state P k H τ b (sweepStart P k H τ b s)).top =
        min (depth ((state P k H τ b (sweepStart P k H τ b s)).tree : Set (Node K))) H
  | 0 => by simp [sweepStart, state, init]
  | s + 1 => by
    rw [sweepStart, state_add_top_add_two P k H τ b (level_sweepStart P k H τ b s)]
    exact ⟨rfl, rfl, rfl⟩

/- From a state at the level `0` with `v_max = 0`, the steps at the depths below `h₀` where the
tree has no leaf change only the level. -/
private theorem state_add_of_not_nonempty {j h₀ : ℕ} (hl : (state P k H τ b j).level = 0)
    (hv : (state P k H τ b j).vmax = 0) (hh : h₀ ≤ (state P k H τ b j).top)
    (he : ∀ i < h₀, ¬ (leaves (state P k H τ b j).tree i).Nonempty) :
    ∀ i ≤ h₀, state P k H τ b (j + i) =
      ⟨(state P k H τ b j).tree, i, (state P k H τ b j).top, 0, (state P k H τ b j).evals⟩
  | 0, _ => by
    have e : state P k H τ b j = ⟨(state P k H τ b j).tree, (state P k H τ b j).level,
        (state P k H τ b j).top, (state P k H τ b j).vmax, (state P k H τ b j).evals⟩ := rfl
    rw [hl, hv] at e
    rw [add_zero]
    exact e
  | i + 1, hi => by
    rw [← add_assoc, state_succ, state_add_of_not_nonempty hl hv hh he i (by omega)]
    have hlt : ¬ (state P k H τ b j).top < i := by omega
    have hne := he i (by omega)
    simp only [step, hlt, hne, ↓reduceIte]

/- At a depth at most `top` where the tree has a leaf, a step with `v_max = 0` and nonnegative
b-values evaluates or expands: the number of evaluations plus the number of nodes grows. -/
private theorem length_add_card_lt_step (hb : ∀ ev a, 0 ≤ b ev a) {T : Finset (Node K)}
    {h top : ℕ} {ev : List (Node K)} (hh : h ≤ top) (hne : (leaves T h).Nonempty) :
    ev.length + T.card < (step P k H τ b ⟨T, h, top, 0, ev⟩).1.evals.length +
      (step P k H τ b ⟨T, h, top, 0, ev⟩).1.tree.card := by
  have hK := P.branching_pos
  have hlt : ¬ top < h := by omega
  have hv : (0 : EReal) ≤ b ev (τ.argmax (leaves T h) (b ev)) := hb _ _
  simp only [step, hlt, hne, hv, ↓reduceIte]
  split_ifs with hc
  · simp only [List.length_append, List.length_singleton]
    omega
  · have hleaf := (mem_leaves.1 (τ.argmax_mem hne (b ev))).2
    have hnot : (τ.argmax (leaves T h) (b ev)).child ⟨0, hK⟩ ∉ T := hleaf.2 _
    have : T.card < (T ∪ univ.image (τ.argmax (leaves T h) (b ev)).child).card :=
      card_lt_card ⟨subset_union_left, fun hsub ↦
        hnot (hsub (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))⟩
    dsimp only
    omega

/- The number of evaluations plus the number of nodes does not decrease. -/
private theorem length_add_card_mono {j j' : ℕ} (h : j ≤ j') :
    (state P k H τ b j).evals.length + (state P k H τ b j).tree.card ≤
      (state P k H τ b j').evals.length + (state P k H τ b j').tree.card :=
  add_le_add (evals_prefix_state P k H τ b h).length_le (card_le_card (tree_mono P k H τ b h))

/- While fewer than `n ≤ k m_H` evaluations are made, a sweep finds a leaf at a depth at most its
largest depth. -/
private theorem exists_leaves_nonempty {n : ℕ} (hn : n ≤ k * (centersUpTo P H).card) (s : ℕ)
    (hlen : (state P k H τ b (sweepStart P k H τ b s)).evals.length < n) :
    ∃ h ≤ (state P k H τ b (sweepStart P k H τ b s)).top,
      (leaves (state P k H τ b (sweepStart P k H τ b s)).tree h).Nonempty := by
  obtain ⟨-, -, htop⟩ := sweepStart_spec P k H τ b s
  obtain ⟨t, ht⟩ := isExplorationTree_tree P k H τ b (sweepStart P k H τ b s)
  set S := state P k H τ b (sweepStart P k H τ b s)
  by_contra hcon'
  have hcon : ∀ h ≤ S.top, ¬ (leaves S.tree h).Nonempty := fun h hh hne ↦ hcon' ⟨h, hh, hne⟩
  have hfin : (S.tree : Set (Node K)).Finite := S.tree.finite_toSet
  obtain ⟨m, hm, hmd⟩ := exists_fst_eq_depth hfin ⟨_, ht.root_mem⟩
  -- The tree is deeper than `H`, as a node of largest depth is a leaf.
  have hdeep : H < depth (S.tree : Set (Node K)) := by
    by_contra hle'
    have hle := not_lt.1 hle'
    refine hcon m.1 ?_ ⟨m, mem_leaves.2 ⟨rfl, isLeaf_of_fst_eq_depth hfin hm hmd⟩⟩
    rw [htop, hmd]
    exact le_min le_rfl hle
  have htopH : S.top = H := by
    rw [htop]
    exact min_eq_right hdeep.le
  -- So every node of depth at most `H` is expanded, and every center of depth at most `H` has
  -- `k` evaluations.
  have hl : ∀ a ∈ (S.tree : Set (Node K)), a.1 ≤ H → ¬ IsLeaf (S.tree : Set (Node K)) a :=
    fun a _ ha hleaf ↦ hcon a.1 (htopH ▸ ha) ⟨a, mem_leaves.2 ⟨rfl, hleaf⟩⟩
  have hexp := mem_expandedNodes_of_not_isLeaf P.branching_pos ht hl
  have hcount : ∀ x ∈ centersUpTo P H, k ≤ count P S.evals x := by
    classical
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨-, c, hc⟩ := mem_expandedNodes.1 (hexp a.1 (mem_nodesUpTo.1 ha) a rfl)
    exact le_count_of_child_mem P k H τ b (mem_coe.1 hc)
  have hsum := sum_count_le_length P (centersUpTo P H) S.evals
  have hk : k * (centersUpTo P H).card ≤ ∑ x ∈ centersUpTo P H, count P S.evals x := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hcount
  omega

/- For nonnegative b-values and `n ≤ k m_H`, StoSOO makes at least `n` evaluations. -/
private theorem exists_le_length (hb : ∀ ev a, 0 ≤ b ev a) {n : ℕ}
    (hn : n ≤ k * (centersUpTo P H).card) : ∃ j, n ≤ (state P k H τ b j).evals.length := by
  by_contra hcon'
  have hcon : ∀ j, (state P k H τ b j).evals.length < n :=
    fun j ↦ not_le.1 fun h ↦ hcon' ⟨j, h⟩
  -- Each sweep adds an evaluation or a node.
  have hΦ : ∀ s, s ≤ (state P k H τ b (sweepStart P k H τ b s)).evals.length +
      (state P k H τ b (sweepStart P k H τ b s)).tree.card := by
    intro s
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      obtain ⟨hl, hv, -⟩ := sweepStart_spec P k H τ b s
      have hex := exists_leaves_nonempty P k H τ b hn s (hcon _)
      classical
      have hh₀ := Nat.find_spec hex
      have hmin : ∀ i < Nat.find hex,
          ¬ (leaves (state P k H τ b (sweepStart P k H τ b s)).tree i).Nonempty :=
        fun i hi hne ↦ Nat.find_min hex hi ⟨by omega, hne⟩
      have hs := state_add_of_not_nonempty P k H τ b hl hv hh₀.1 hmin _ le_rfl
      have hstep := length_add_card_lt_step P k H τ b hb
        (ev := (state P k H τ b (sweepStart P k H τ b s)).evals) hh₀.1 hh₀.2
      rw [← hs, ← state_succ] at hstep
      have hmono := length_add_card_mono P k H τ b
        (j := sweepStart P k H τ b s + Nat.find hex + 1) (j' := sweepStart P k H τ b (s + 1))
        (by rw [sweepStart]; omega)
      omega
  -- But the evaluations stay below `n`, and the nodes are of depth at most `H + 1`.
  have hbound : ∀ j, (state P k H τ b j).evals.length + (state P k H τ b j).tree.card <
      n + (nodesUpTo K (H + 1)).card := fun j ↦ by
    have := card_le_card (tree_subset_nodesUpTo P k H τ b j)
    have := hcon j
    omega
  have h1 := hΦ (n + (nodesUpTo K (H + 1)).card)
  have h2 := hbound (sweepStart P k H τ b (n + (nodesUpTo K (H + 1)).card))
  omega

/- For nonnegative b-values and `n ≤ k m_H`, some step of StoSOO makes the evaluation `n`. -/
private theorem exists_length_eq (hb : ∀ ev a, 0 ≤ b ev a) {n : ℕ}
    (hn : n ≤ k * (centersUpTo P H).card) :
    ∃ L, (state P k H τ b L).evals.length = n ∧
      ∀ j < L, (state P k H τ b j).evals.length < n := by
  classical
  have hex := exists_le_length P k H τ b hb hn
  have key : (state P k H τ b (Nat.find hex)).evals.length ≤ n := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      simp [state, init]
    · have h1 := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have h2 := length_evals_succ_le P k H τ b (Nat.find hex - 1)
      rw [Nat.sub_add_cancel hpos] at h2
      omega
  exact ⟨Nat.find hex, le_antisymm key (Nat.find_spec hex),
    fun j hj ↦ not_le.1 (Nat.find_min hex hj)⟩

variable {P k H} in
/-- **Existence of the runs of StoSOO.** Let `(X_{h,i}, x_{h,i})` be a hierarchical partition of a
set `𝒳` with branching factor `K`, fix a rule to break ties and a reward sequence `(y_j)_{j ≥ 0}`
in `[0, 1]`, and let `m_H` be the number of the centers `x_{h,i}` of the nodes of depth `h ≤ H`.
For all integers `k ≥ 1`, `H ≥ 0` and `n` with `k + 1 ≤ n ≤ k m_H`, and every `δ ∈ (0, 1)`,
StoSOO with the parameters `k`, `H`, `n` and `δ`, this rule and these rewards has a run: its sweeps
make `n` evaluations, and it returns a point.

The monograph defines StoSOO by sweeps repeated until the budget is spent: "Set t = 1 (round
number)" and "while t ≤ n do" (Munos, Figure 4.8, p. 77 of HAL version hal-00747575v5), with
`t ← t + 1` after each evaluation, so that StoSOO makes no evaluation after the evaluation `n`.
These counters do not by themselves show that the sweeps reach `n` evaluations. In the 2013 paper's
Algorithm 1 (Valko, Carpentier and Munos, p. 21), `t` starts at `0` under the same loop, which
allows an evaluation number `n + 1`. This theorem says that the sweeps do reach `n` evaluations, so
that a run ends after exactly `n` evaluations. Every b-value is at least `0`, so each sweep
evaluates or expands at the shallowest depth at most `h_top` where the tree has a leaf; the expanded
nodes are of depth at most `H`; and if no depth at most `h_top` had a leaf, every node of depth at
most `H` would be expanded, with `k` evaluations at its center, `k m_H ≥ n` in all.

In Lean, a run is `IsRun P k H n δ τ y acts x`, whose conditions on the parameters are the
hypotheses here, with `m_H` the cardinality of `centersUpTo P H`; given the rewards and the rule,
the run is unique (`IsRun.unique`). These conditions supply the run required by the depth and loss
bounds; their other hypotheses are unchanged. Depths and indices are counted from `0`. -/
theorem exists_isRun (y : ℕ → I) {n : ℕ} {δ : ℝ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hn : n ≤ k * (centersUpTo P H).card) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ acts x, IsRun P k H n δ τ y acts x := by
  obtain ⟨L, hL, hlt⟩ :=
    exists_length_eq P k H τ (bValue P k n δ y) (bValue_nonneg P k n δ y) hn
  exact ⟨_, _, isRun_iff.2 ⟨hk, hkn, hn, hδ0, hδ1, L, hL, hlt, rfl,
    expanded_nonempty P k H τ _ L (by rw [hL]; exact hkn), rfl⟩⟩

end StoSOO

end Cslib.MachineLearning.OptimisticOptimization
