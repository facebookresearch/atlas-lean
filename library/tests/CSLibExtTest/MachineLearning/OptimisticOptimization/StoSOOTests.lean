/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.StoSOO
import Mathlib.Tactic.IntervalCases

/-!
# StoSOO tests

Runs of StoSOO by hand, with branching factor `K = 2`, `k = 1`, `H = 1`, `δ = 1/2`, the rule
that breaks ties by the smallest depth, then the smallest index, and any rewards, on a
hierarchical partition given by hypotheses on the centers of `(0, 0)`, `(1, 0)` and `(1, 1)`.
* With three distinct centers, `m_1 = 3` and the budget `n = 3`: StoSOO evaluates the center of
  the root, expands the root, evaluates the centers of `(1, 0)` and `(1, 1)` (the first by the
  rule, as both have b-value `+∞`), and returns the center of the root, its only expanded node;
  this is its only run. The nine steps are computed one by one, for any `n` and `δ`, and the
  first four sweeps start at the steps `0`, `2`, `4` and `7` (`sweepStart`).
* When `(1, 0)` has the center of the root, `m_1 = 2` and `n = 2`: the count at the center of
  `(1, 0)` is already `1` after the first evaluation, so StoSOO evaluates the center of `(1, 1)`
  instead.
* A sweep over two depths, from a given state with `H = 2`: the evaluation at depth `1` sets
  `v_max = +∞`, and the leaves of depth `2`, of finite b-value, are skipped.
* A run with `H = 2`, `n = 4 = k m_2` and rewards `0`, where three expanded nodes tie for the
  largest average and the rule chooses the root; after its evaluation `4` the steps of StoSOO go on
  with an expansion, and the longer list of actions is no run.
* The confidence widths: for `k = 2`, `n = 3` and `δ = 6 e^{-4}`, the width of one reward is `√2`
  and that of two rewards, `ε`, is `1`.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOO

open Finset unitInterval Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.StoSOO

/-- The child `(1, 0)` of the root. -/
abbrev c₀ : Node 2 := Node.root.child 0

/-- The child `(1, 1)` of the root. -/
abbrev c₁ : Node 2 := Node.root.child 1

theorem depth_root : depth (({Node.root} : Finset (Node 2)) : Set (Node 2)) = 0 := by
  rw [depth_coe]
  rfl

theorem depth_T : depth (({Node.root, c₀, c₁} : Finset (Node 2)) : Set (Node 2)) = 1 := by
  rw [depth_coe]
  decide

theorem leaves_root : leaves ({Node.root} : Finset (Node 2)) 0 = {Node.root} := by decide

theorem leaves_T_zero : leaves ({Node.root, c₀, c₁} : Finset (Node 2)) 0 = ∅ := by decide

theorem leaves_T_one : leaves ({Node.root, c₀, c₁} : Finset (Node 2)) 1 = {c₀, c₁} := by decide

theorem union_root : ({Node.root} : Finset (Node 2)) ∪ univ.image (Node.child Node.root) =
    {Node.root, c₀, c₁} := by decide

theorem lex_choose : (TieRule.lex 2).choose {c₀, c₁} = c₀ := by decide

theorem expanded_T : expanded ({Node.root, c₀, c₁} : Finset (Node 2)) = {Node.root} := by
  rw [expanded_eq]
  decide

variable {X : Type*} (P : HierarchicalPartition X 2) (y : ℕ → I)

theorem count_nil (x : X) : count P [] x = 0 := by
  simp [count, evalsAt]

theorem depth_root' : depth ({Node.root} : Set (Node 2)) = 0 := by
  simpa using depth_root

theorem depth_T' : depth ({Node.root, c₀, c₁} : Set (Node 2)) = 1 := by
  simpa using depth_T

theorem count_root_root : count P [Node.root] (point P Node.root) = 1 := by
  simp [count, evalsAt]

variable {P} (h₀ : point P Node.root ≠ point P c₀) (h₁ : point P Node.root ≠ point P c₁)
  (h₂ : point P c₀ ≠ point P c₁)

include h₀ in
theorem count_root_c₀ : count P [Node.root] (point P c₀) = 0 := by
  simp [count, evalsAt, h₀]

include h₁ in
theorem count_root_c₁ : count P [Node.root] (point P c₁) = 0 := by
  simp [count, evalsAt, h₁]

include h₀ in
theorem count_root_c₀_c₀ : count P [Node.root, c₀] (point P c₀) = 1 := by
  have e : evalsAt P [Node.root, c₀] (point P c₀) = {⟨1, by simp⟩} := by
    ext j
    fin_cases j <;> simp [evalsAt, h₀]
  rw [count, e, card_singleton]

include h₁ h₂ in
theorem count_root_c₀_c₁ : count P [Node.root, c₀] (point P c₁) = 0 := by
  rw [count, evalsAt, Finset.card_filter]
  simp [h₁, h₂]

/-- The tree after the expansion of the root. -/
abbrev T₁ : Finset (Node 2) := {Node.root, c₀, c₁}

variable (n : ℕ) (δ : ℝ)

/-! The steps of the run, for `k = 1`, `H = 1`, any `n` and `δ`, and any rewards. -/

variable (P) in
theorem step_zero : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) (init 1) =
    (⟨{Node.root}, 1, 0, ⊤, [Node.root]⟩, some (.eval Node.root)) := by
  have hb : bValue P 1 n δ y [] Node.root = ⊤ := bValue_of_count_eq_zero (count_nil P _)
  simp [init, step, depth_root', leaves_root, TieRule.argmax_singleton, hb, count_nil]

variable (P) in
theorem step_one : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y)
    ⟨{Node.root}, 1, 0, ⊤, [Node.root]⟩ =
    (⟨{Node.root}, 0, 0, 0, [Node.root]⟩, none) := by
  simp [step, depth_root']

variable (P) in
theorem step_two : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y)
    ⟨{Node.root}, 0, 0, 0, [Node.root]⟩ =
    (⟨T₁, 1, 0, bValue P 1 n δ y [Node.root] Node.root, [Node.root]⟩,
      some (.expand Node.root)) := by
  simp only [step, leaves_root, TieRule.argmax_singleton, count_root_root, union_root]
  simp [bValue_nonneg]

variable (P) in
theorem step_three : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y)
    ⟨T₁, 1, 0, bValue P 1 n δ y [Node.root] Node.root, [Node.root]⟩ =
    (⟨T₁, 0, 1, 0, [Node.root]⟩, none) := by
  simp [step, depth_T']

variable (P) in
theorem step_four : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) ⟨T₁, 0, 1, 0, [Node.root]⟩ =
    (⟨T₁, 1, 1, 0, [Node.root]⟩, none) := by
  simp [step, leaves_T_zero]

include h₀ h₁ in
theorem step_five : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) ⟨T₁, 1, 1, 0, [Node.root]⟩ =
    (⟨T₁, 2, 1, ⊤, [Node.root, c₀]⟩, some (.eval c₀)) := by
  have hb₀ : bValue P 1 n δ y [Node.root] c₀ = ⊤ := bValue_of_count_eq_zero (count_root_c₀ h₀)
  have hb₁ : bValue P 1 n δ y [Node.root] c₁ = ⊤ := bValue_of_count_eq_zero (count_root_c₁ h₁)
  have ha : (TieRule.lex 2).argmax {c₀, c₁} (bValue P 1 n δ y [Node.root]) = c₀ := by
    rw [TieRule.argmax_of_forall_eq _ (insert_nonempty _ _), lex_choose]
    simp [hb₀, hb₁]
  simp only [step, leaves_T_one, ha, hb₀, count_root_c₀ h₀]
  simp

variable (P) in
theorem step_six : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) ⟨T₁, 2, 1, ⊤, [Node.root, c₀]⟩ =
    (⟨T₁, 0, 1, 0, [Node.root, c₀]⟩, none) := by
  simp [step, depth_T']

variable (P) in
theorem step_seven : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) ⟨T₁, 0, 1, 0, [Node.root, c₀]⟩ =
    (⟨T₁, 1, 1, 0, [Node.root, c₀]⟩, none) := by
  simp [step, leaves_T_zero]

include h₀ h₁ h₂ in
theorem step_eight : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) ⟨T₁, 1, 1, 0, [Node.root, c₀]⟩ =
    (⟨T₁, 2, 1, ⊤, [Node.root, c₀, c₁]⟩, some (.eval c₁)) := by
  have hb₀ : bValue P 1 n δ y [Node.root, c₀] c₀ ≠ ⊤ := bValue_ne_top (by
    rw [count_root_c₀_c₀ h₀]
    exact one_ne_zero)
  have hb₁ : bValue P 1 n δ y [Node.root, c₀] c₁ = ⊤ :=
    bValue_of_count_eq_zero (count_root_c₀_c₁ h₁ h₂)
  have ha : (TieRule.lex 2).argmax {c₀, c₁} (bValue P 1 n δ y [Node.root, c₀]) = c₁ := by
    refine (TieRule.lex 2).argmax_eq_of_forall_lt (by simp) fun b hb hne ↦ ?_
    obtain rfl : b = c₀ := by simpa [hne] using hb
    rw [hb₁]
    exact lt_top_iff_ne_top.2 hb₀
  simp only [step, leaves_T_one, ha, hb₁, count_root_c₀_c₁ h₁ h₂]
  simp

include h₀ h₁ h₂ in
/-- The states of the run: after `9` steps, the centers of `(0, 0)`, `(1, 0)` and `(1, 1)` have
been evaluated, in this order, and the root is the only expanded node. -/
theorem state_nine :
    state P 1 1 (TieRule.lex 2) (bValue P 1 3 δ y) 9 = ⟨T₁, 2, 1, ⊤, [Node.root, c₀, c₁]⟩ := by
  simp only [state, step_zero, step_one, step_two, step_three, step_four,
    step_five (h₀ := h₀) (h₁ := h₁), step_six, step_seven,
    step_eight (h₀ := h₀) (h₁ := h₁) (h₂ := h₂)]

include h₀ h₁ h₂ in
/-- The evaluations and expansions of the run: evaluate the center of the root, expand the root,
then evaluate the centers of `(1, 0)` and `(1, 1)`. -/
theorem actions_nine : actions P 1 1 (TieRule.lex 2) (bValue P 1 3 δ y) 9 =
    [.eval Node.root, .expand Node.root, .eval c₀, .eval c₁] := by
  simp only [actions, List.range_succ, List.range_zero, List.nil_append, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil, state, step_zero, step_one, step_two,
    step_three, step_four, step_five (h₀ := h₀) (h₁ := h₁), step_six, step_seven,
    step_eight (h₀ := h₀) (h₁ := h₁) (h₂ := h₂)]
  rfl

/-- The sweeps of the run: the first four start at the steps `0`, `2`, `4` and `7`. The first
two sweeps have the largest depth `0`, the third the largest depth `1`. -/
theorem sweepStart_run :
    sweepStart P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 0 = 0 ∧
      sweepStart P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 1 = 2 ∧
      sweepStart P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 2 = 4 ∧
      sweepStart P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 3 = 7 := by
  have hs2 : state P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 2 =
      ⟨{Node.root}, 0, 0, 0, [Node.root]⟩ := by
    simp only [state, step_zero, step_one]
  have hs4 : state P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 4 = ⟨T₁, 0, 1, 0, [Node.root]⟩ := by
    simp only [state, step_zero, step_one, step_two, step_three]
  have e0 : sweepStart P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 0 = 0 := rfl
  have e1 : sweepStart P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 1 = 2 := by
    rw [sweepStart, e0]
    simp [state, init, depth_root']
  have e2 : sweepStart P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 2 = 4 := by
    rw [sweepStart, e1, hs2]
    rfl
  have e3 : sweepStart P 1 1 (TieRule.lex 2) (bValue P 1 n δ y) 3 = 7 := by
    rw [sweepStart, e2, hs4]
    rfl
  exact ⟨e0, e1, e2, e3⟩

/-- With `k = 2`, `n = 3` and `δ = 6 e^{-4}`, so that `log (n k / δ) = 4`, the width of an
average of one reward is `√2`. -/
example : width 2 3 (6 * Real.exp (-4)) 1 = √2 := by
  have h : ((3 : ℕ) : ℝ) * (2 : ℕ) / (6 * Real.exp (-4)) = Real.exp 4 := by
    rw [Real.exp_neg]
    field_simp
    norm_num
  rw [width_eq_sqrt, h, Real.log_exp]
  norm_num

/-- With `k = 2`, `n = 3` and `δ = 6 e^{-4}`, the width `ε` of an average of `k = 2` rewards is
`1`. -/
example : eps 2 3 (6 * Real.exp (-4)) = 1 := by
  have h : ((3 : ℕ) : ℝ) * (2 : ℕ) / (6 * Real.exp (-4)) = Real.exp 4 := by
    rw [Real.exp_neg]
    field_simp
    norm_num
  rw [eps, width_eq_sqrt, h, Real.log_exp]
  norm_num

theorem nodesUpTo_two_one : nodesUpTo 2 1 = T₁ := by decide

include h₀ h₁ h₂ in
/-- With distinct centers of `(0, 0)`, `(1, 0)` and `(1, 1)`, `m_1 = 3`. -/
theorem card_centersUpTo : (centersUpTo P 1).card = 3 := by
  classical
  rw [centersUpTo, nodesUpTo_two_one, image_insert, image_insert, image_singleton,
    card_insert_of_notMem (by simp [h₀, h₁]), card_insert_of_notMem (by simp [h₂]),
    card_singleton]

include h₀ h₁ h₂ in
/-- **A run of StoSOO by hand.** With branching factor `2`, distinct centers of `(0, 0)`, `(1, 0)`
and `(1, 1)`, `k = 1`, `H = 1`, `n = 3 = k m_1`, `δ = 1/2`, the rule that breaks ties by the
smallest depth, then the smallest index, and any rewards: StoSOO evaluates the center of the
root, expands the root, evaluates the centers of `(1, 0)` (a tie of b-values `+∞` with `(1, 1)`,
broken by the smaller index) and of `(1, 1)` (b-value `+∞`), and returns the center of the root,
its only expanded node. -/
theorem isRun : IsRun P 1 1 3 (1 / 2) (TieRule.lex 2) y
    [.eval Node.root, .expand Node.root, .eval c₀, .eval c₁] (point P Node.root) := by
  refine isRun_iff.2 ⟨le_rfl, by norm_num, by rw [card_centersUpTo h₀ h₁ h₂], by norm_num,
    by norm_num, 9,
    by rw [state_nine y h₀ h₁ h₂]; rfl, fun j hj ↦ ?_, (actions_nine y h₀ h₁ h₂ _).symm,
    by rw [state_nine y h₀ h₁ h₂, expanded_T]; exact singleton_nonempty _,
    by rw [state_nine y h₀ h₁ h₂, expanded_T, TieRule.argmax_singleton]⟩
  interval_cases j <;>
    simp only [state, step_zero, step_one, step_two, step_three, step_four,
      step_five (h₀ := h₀) (h₁ := h₁), step_six, step_seven] <;>
    simp [init]

include h₀ h₁ h₂ in
/-- The run above is the only one. -/
theorem isRun_iff_eq (acts : List (Action 2)) (x : X) :
    IsRun P 1 1 3 (1 / 2) (TieRule.lex 2) y acts x ↔
      acts = [.eval Node.root, .expand Node.root, .eval c₀, .eval c₁] ∧ x = point P Node.root :=
  ⟨fun h ↦ h.unique (isRun y h₀ h₁ h₂), fun ⟨ha, hx⟩ ↦ ha ▸ hx ▸ isRun y h₀ h₁ h₂⟩

/-! ## A child with the center of its parent -/

section Shared

variable (hs : point P c₀ = point P Node.root)

include hs h₁ in
theorem step_five_shared : step P 1 1 (TieRule.lex 2) (bValue P 1 n δ y)
    ⟨T₁, 1, 1, 0, [Node.root]⟩ =
    (⟨T₁, 2, 1, ⊤, [Node.root, c₁]⟩, some (.eval c₁)) := by
  have hb₀ : bValue P 1 n δ y [Node.root] c₀ ≠ ⊤ := bValue_ne_top (by
    rw [hs, count_root_root]
    exact one_ne_zero)
  have hb₁ : bValue P 1 n δ y [Node.root] c₁ = ⊤ := bValue_of_count_eq_zero (count_root_c₁ h₁)
  have ha : (TieRule.lex 2).argmax {c₀, c₁} (bValue P 1 n δ y [Node.root]) = c₁ := by
    refine (TieRule.lex 2).argmax_eq_of_forall_lt (by simp) fun b hb hne ↦ ?_
    obtain rfl : b = c₀ := by simpa [hne] using hb
    rw [hb₁]
    exact lt_top_iff_ne_top.2 hb₀
  simp only [step, leaves_T_one, ha, hb₁, count_root_c₁ h₁]
  simp

include hs h₁ in
/-- When `(1, 0)` has the center of the root, `m_1 = 2`. -/
theorem card_centersUpTo_shared : (centersUpTo P 1).card = 2 := by
  classical
  rw [centersUpTo, nodesUpTo_two_one, image_insert, image_insert, image_singleton, hs,
    insert_idem, card_insert_of_notMem (by simp [h₁]), card_singleton]

include hs h₁ in
/-- **A run of StoSOO when a child has the center of its parent.** With branching factor `2`, the
node `(1, 0)` having the center of the root and `(1, 1)` another one, `k = 1`, `H = 1`,
`n = 2 = k m_1`, `δ = 1/2`, the rule that breaks ties by the smallest depth, then the smallest
index, and any rewards: StoSOO evaluates the center of the root, expands the root, and evaluates
the center of `(1, 1)`, as the count at the center of `(1, 0)` is already `1`, so that its b-value
is finite; it returns the center of the root. -/
theorem isRun_shared : IsRun P 1 1 2 (1 / 2) (TieRule.lex 2) y
    [.eval Node.root, .expand Node.root, .eval c₁] (point P Node.root) := by
  have h6 : state P 1 1 (TieRule.lex 2) (bValue P 1 2 (1 / 2) y) 6
      = ⟨T₁, 2, 1, ⊤, [Node.root, c₁]⟩ := by
    simp only [state, step_zero, step_one, step_two, step_three, step_four,
      step_five_shared (hs := hs) (h₁ := h₁)]
  refine isRun_iff.2 ⟨le_rfl, le_rfl, by rw [card_centersUpTo_shared h₁ hs], by norm_num,
    by norm_num, 6,
    by rw [h6]; rfl, fun j hj ↦ ?_, ?_, by rw [h6, expanded_T]; exact singleton_nonempty _,
    by rw [h6, expanded_T, TieRule.argmax_singleton]⟩
  · interval_cases j <;>
      simp only [state, step_zero, step_one, step_two, step_three, step_four] <;>
      simp [init]
  · simp only [actions, List.range_succ, List.range_zero, List.nil_append, List.filterMap_append,
      List.filterMap_cons, List.filterMap_nil, state, step_zero, step_one, step_two,
      step_three, step_four, step_five_shared (hs := hs) (h₁ := h₁)]
    rfl

end Shared

/-! ## A sweep over two depths: `v_max` set at depth `1` skips depth `2` -/

section Skip

/-- The children of `(1, 0)` and `(1, 1)`. -/
abbrev c₀₀ : Node 2 := c₀.child 0

/-- The second child of `(1, 0)`. -/
abbrev c₀₁ : Node 2 := c₀.child 1

/-- The first child of `(1, 1)`. -/
abbrev c₁₀ : Node 2 := c₁.child 0

/-- The second child of `(1, 1)`. -/
abbrev c₁₁ : Node 2 := c₁.child 1

/-- The tree after the expansions of the root and of `(1, 0)`. -/
abbrev T₂ : Finset (Node 2) := {Node.root, c₀, c₁, c₀₀, c₀₁}

theorem leaves_T₂_one : leaves T₂ 1 = {c₁} := by decide

theorem leaves_T₂_two : leaves T₂ 2 = {c₀₀, c₀₁} := by decide

variable (g₀ : point P c₀₀ ≠ point P c₁) (g₁ : point P c₀₁ ≠ point P c₁)

include g₀ g₁ in
/-- **A sweep over two depths.** With `k = 1`, `H = 2` and any rewards, take the tree where the root
and `(1, 0)` are expanded, at depth `1` of a sweep with `v_max = 0`, after evaluations at the
centers of `(2, 0)` and `(2, 1)` only, all distinct from that of `(1, 1)`. At depth `1`, StoSOO
evaluates the center of the leaf `(1, 1)`, of b-value `+∞`, and sets `v_max = +∞`. At depth `2`,
the leaves `(2, 0)` and `(2, 1)` have count `1`, so a finite b-value below `v_max`: StoSOO skips the
depth, and neither expands them nor evaluates. -/
theorem step_skip :
    step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y)
        (step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y) ⟨T₂, 1, 2, 0, [c₀₀, c₀₁]⟩).1 =
      (⟨T₂, 3, 2, ⊤, [c₀₀, c₀₁, c₁]⟩, none) ∧
    (step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y) ⟨T₂, 1, 2, 0, [c₀₀, c₀₁]⟩).2 =
      some (.eval c₁) := by
  have hc₁ : count P [c₀₀, c₀₁] (point P c₁) = 0 := by simp [count_cons, count_nil, g₀, g₁]
  have hb₁ : bValue P 1 n δ y [c₀₀, c₀₁] c₁ = ⊤ := bValue_of_count_eq_zero hc₁
  have h₁ : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y) ⟨T₂, 1, 2, 0, [c₀₀, c₀₁]⟩ =
      (⟨T₂, 2, 2, ⊤, [c₀₀, c₀₁, c₁]⟩, some (.eval c₁)) := by
    simp only [step, leaves_T₂_one, TieRule.argmax_singleton, hb₁, hc₁]
    simp
  have hf : ∀ a ∈ leaves T₂ 2, bValue P 1 n δ y [c₀₀, c₀₁, c₁] a ≠ ⊤ := by
    intro a ha
    rw [leaves_T₂_two, mem_insert, mem_singleton] at ha
    refine bValue_ne_top ?_
    rcases ha with rfl | rfl <;> simp [count_cons, count_nil]
  have hskip : ¬ (⊤ ≤ bValue P 1 n δ y [c₀₀, c₀₁, c₁]
      ((TieRule.lex 2).argmax (leaves T₂ 2) (bValue P 1 n δ y [c₀₀, c₀₁, c₁]))) := by
    rw [top_le_iff]
    exact hf _ ((TieRule.lex 2).argmax_mem (by rw [leaves_T₂_two]; simp) _)
  rw [h₁]
  refine ⟨?_, rfl⟩
  simp only [step, hskip]
  simp [leaves_T₂_two]

end Skip

/-! ## A run ending with tied expanded nodes, before an expansion -/

section Tied

/-- The tree after the expansions of the root, `(1, 0)` and `(1, 1)`. -/
abbrev T₃ : Finset (Node 2) := {Node.root, c₀, c₁, c₀₀, c₀₁, c₁₀, c₁₁}

/-- The rewards, all `0`. -/
abbrev y₀ : ℕ → I := fun _ ↦ 0

theorem union_c₀ : T₁ ∪ univ.image (Node.child c₀) = T₂ := by decide

theorem union_c₁ : T₂ ∪ univ.image (Node.child c₁) = T₃ := by decide

theorem leaves_T₂_zero : leaves T₂ 0 = ∅ := by decide

theorem leaves_T₃_zero : leaves T₃ 0 = ∅ := by decide

theorem leaves_T₃_one : leaves T₃ 1 = ∅ := by decide

theorem leaves_T₃_two : leaves T₃ 2 = {c₀₀, c₀₁, c₁₀, c₁₁} := by decide

theorem depth_T₂ : depth ({Node.root, c₀, c₁, c₀₀, c₀₁} : Set (Node 2)) = 2 := by
  simpa using (depth_coe T₂).trans (by decide)

theorem depth_T₃ : depth ({Node.root, c₀, c₁, c₀₀, c₀₁, c₁₀, c₁₁} : Set (Node 2)) = 2 := by
  simpa using (depth_coe T₃).trans (by decide)

theorem lex_choose_c₀₁ : (TieRule.lex 2).choose {c₀₁, c₁₁} = c₀₁ := by decide

theorem lex_choose_c₀₀ : (TieRule.lex 2).choose {c₀₀, c₀₁, c₁₀, c₁₁} = c₀₀ := by decide

theorem lex_choose_root : (TieRule.lex 2).choose {Node.root, c₀, c₁} = Node.root := by decide

theorem expanded_T₃ : expanded T₃ = {Node.root, c₀, c₁} := by
  rw [expanded_eq]
  decide

theorem nodesUpTo_two_two : nodesUpTo 2 2 = T₃ := by decide

/-- The b-value of a node whose center has been evaluated once, with rewards `0`. -/
noncomputable abbrev bc (n : ℕ) (δ : ℝ) : EReal :=
  ((Real.rpow (Real.log (n * 1 / δ) / (2 * 1)) (1 / 2) : ℝ) : EReal)

theorem bValue_y₀ {ev : List (Node 2)} {a : Node 2} (h : count P ev (point P a) = 1) :
    bValue P 1 n δ y₀ ev a = bc n δ := by
  simp only [bValue, h, mean, y₀]
  simp

variable (e₀ : point P c₀ = point P Node.root) (e₀₀ : point P c₀₀ = point P Node.root)
  (e₁₀ : point P c₁₀ = point P c₁) (d₁ : point P Node.root ≠ point P c₁)
  (d₂ : point P Node.root ≠ point P c₀₁) (d₃ : point P Node.root ≠ point P c₁₁)
  (d₄ : point P c₁ ≠ point P c₀₁) (d₅ : point P c₁ ≠ point P c₁₁)
  (d₆ : point P c₀₁ ≠ point P c₁₁)

/-! The steps of the run, for `k = 1`, `H = 2`, any `n` and `δ`, and rewards `0`. -/

variable (P) in
theorem tstep_zero : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀) (init 2) =
    (⟨{Node.root}, 1, 0, ⊤, [Node.root]⟩, some (.eval Node.root)) := by
  have hb : bValue P 1 n δ y₀ [] Node.root = ⊤ := bValue_of_count_eq_zero (count_nil P _)
  simp [init, step, depth_root', leaves_root, TieRule.argmax_singleton, hb, count_nil]

variable (P) in
theorem tstep_one : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨{Node.root}, 1, 0, ⊤, [Node.root]⟩ = (⟨{Node.root}, 0, 0, 0, [Node.root]⟩, none) := by
  simp [step, depth_root']

variable (P) in
theorem tstep_two : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨{Node.root}, 0, 0, 0, [Node.root]⟩ =
    (⟨T₁, 1, 0, bValue P 1 n δ y₀ [Node.root] Node.root, [Node.root]⟩,
      some (.expand Node.root)) := by
  simp only [step, leaves_root, TieRule.argmax_singleton, count_root_root, union_root]
  simp [bValue_nonneg]

variable (P) in
theorem tstep_three : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₁, 1, 0, bValue P 1 n δ y₀ [Node.root] Node.root, [Node.root]⟩ =
    (⟨T₁, 0, 1, 0, [Node.root]⟩, none) := by
  simp [step, depth_T']

variable (P) in
theorem tstep_four : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀) ⟨T₁, 0, 1, 0, [Node.root]⟩ =
    (⟨T₁, 1, 1, 0, [Node.root]⟩, none) := by
  simp [step, leaves_T_zero]

include e₀ d₁ in
theorem tstep_five : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀) ⟨T₁, 1, 1, 0, [Node.root]⟩ =
    (⟨T₁, 2, 1, ⊤, [Node.root, c₁]⟩, some (.eval c₁)) := by
  have hc₀ : count P [Node.root] (point P c₀) = 1 := by simp [count_cons, count_nil, e₀]
  have hc₁ : count P [Node.root] (point P c₁) = 0 := by simp [count_cons, count_nil, d₁]
  have hb₁ : bValue P 1 n δ y₀ [Node.root] c₁ = ⊤ := bValue_of_count_eq_zero hc₁
  have ha : (TieRule.lex 2).argmax {c₀, c₁} (bValue P 1 n δ y₀ [Node.root]) = c₁ := by
    refine (TieRule.lex 2).argmax_eq_of_forall_lt (by simp) fun b hb hne ↦ ?_
    obtain rfl : b = c₀ := by simpa [hne] using hb
    rw [hb₁, bValue_y₀ (h := hc₀)]
    exact EReal.coe_lt_top _
  simp only [step, leaves_T_one, ha, hb₁, hc₁]
  simp

variable (P) in
theorem tstep_six : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₁, 2, 1, ⊤, [Node.root, c₁]⟩ = (⟨T₁, 0, 1, 0, [Node.root, c₁]⟩, none) := by
  simp [step, depth_T']

variable (P) in
theorem tstep_seven : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₁, 0, 1, 0, [Node.root, c₁]⟩ = (⟨T₁, 1, 1, 0, [Node.root, c₁]⟩, none) := by
  simp [step, leaves_T_zero]

include e₀ d₁ in
theorem tstep_eight : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₁, 1, 1, 0, [Node.root, c₁]⟩ =
    (⟨T₂, 2, 1, bValue P 1 n δ y₀ [Node.root, c₁] c₀, [Node.root, c₁]⟩, some (.expand c₀)) := by
  have hc₀ : count P [Node.root, c₁] (point P c₀) = 1 := by
    simp [count_cons, count_nil, e₀, d₁.symm]
  have hc₁ : count P [Node.root, c₁] (point P c₁) = 1 := by simp [count_cons, count_nil, d₁]
  have ha : (TieRule.lex 2).argmax {c₀, c₁} (bValue P 1 n δ y₀ [Node.root, c₁]) = c₀ := by
    rw [TieRule.argmax_of_forall_eq _ (insert_nonempty _ _), lex_choose]
    simp [bValue_y₀ (h := hc₀), bValue_y₀ (h := hc₁)]
  simp only [step, leaves_T_one, ha, hc₀, union_c₀]
  simp [bValue_nonneg]

variable (P) in
theorem tstep_nine : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₂, 2, 1, bValue P 1 n δ y₀ [Node.root, c₁] c₀, [Node.root, c₁]⟩ =
    (⟨T₂, 0, 2, 0, [Node.root, c₁]⟩, none) := by
  simp [step, depth_T₂]

variable (P) in
theorem tstep_ten : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₂, 0, 2, 0, [Node.root, c₁]⟩ = (⟨T₂, 1, 2, 0, [Node.root, c₁]⟩, none) := by
  simp [step, leaves_T₂_zero]

include d₁ in
theorem tstep_eleven : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₂, 1, 2, 0, [Node.root, c₁]⟩ =
    (⟨T₃, 2, 2, bValue P 1 n δ y₀ [Node.root, c₁] c₁, [Node.root, c₁]⟩, some (.expand c₁)) := by
  have hc₁ : count P [Node.root, c₁] (point P c₁) = 1 := by simp [count_cons, count_nil, d₁]
  simp only [step, leaves_T₂_one, TieRule.argmax_singleton, hc₁, union_c₁]
  simp [bValue_nonneg]

include e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ in
theorem tstep_twelve : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₃, 2, 2, bValue P 1 n δ y₀ [Node.root, c₁] c₁, [Node.root, c₁]⟩ =
    (⟨T₃, 3, 2, ⊤, [Node.root, c₁, c₀₁]⟩, some (.eval c₀₁)) := by
  have h₀₀ : count P [Node.root, c₁] (point P c₀₀) = 1 := by
    simp [count_cons, count_nil, e₀₀, d₁.symm]
  have h₀₁ : count P [Node.root, c₁] (point P c₀₁) = 0 := by
    simp [count_cons, count_nil, d₂, d₄]
  have h₁₀ : count P [Node.root, c₁] (point P c₁₀) = 1 := by
    simp [count_cons, count_nil, e₁₀, d₁]
  have h₁₁ : count P [Node.root, c₁] (point P c₁₁) = 0 := by
    simp [count_cons, count_nil, d₃, d₅]
  have ha : (TieRule.lex 2).argmax {c₀₀, c₀₁, c₁₀, c₁₁} (bValue P 1 n δ y₀ [Node.root, c₁]) =
      c₀₁ := by
    rw [(TieRule.lex 2).argmax_eq_choose_filter (m := ⊤)
      ⟨c₀₁, by simp, bValue_of_count_eq_zero h₀₁⟩ fun _ _ ↦ le_top]
    have hf : ({c₀₀, c₀₁, c₁₀, c₁₁} : Finset (Node 2)).filter
        (fun a ↦ bValue P 1 n δ y₀ [Node.root, c₁] a = ⊤) = {c₀₁, c₁₁} := by
      simp [filter_insert, filter_singleton, bValue_y₀ (h := h₀₀), bValue_y₀ (h := h₁₀),
        bValue_of_count_eq_zero h₀₁, bValue_of_count_eq_zero h₁₁]
    rw [hf, lex_choose_c₀₁]
  simp only [step, leaves_T₃_two, ha, bValue_of_count_eq_zero h₀₁, h₀₁]
  simp

variable (P) in
theorem tstep_thirteen : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₃, 3, 2, ⊤, [Node.root, c₁, c₀₁]⟩ = (⟨T₃, 0, 2, 0, [Node.root, c₁, c₀₁]⟩, none) := by
  simp [step, depth_T₃]

variable (P) in
theorem tstep_fourteen (ev : List (Node 2)) : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₃, 0, 2, 0, ev⟩ = (⟨T₃, 1, 2, 0, ev⟩, none) := by
  simp [step, leaves_T₃_zero]

variable (P) in
theorem tstep_fifteen (ev : List (Node 2)) : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₃, 1, 2, 0, ev⟩ = (⟨T₃, 2, 2, 0, ev⟩, none) := by
  simp [step, leaves_T₃_one]

include e₀₀ e₁₀ d₃ d₅ d₆ in
theorem tstep_sixteen : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₃, 2, 2, 0, [Node.root, c₁, c₀₁]⟩ =
    (⟨T₃, 3, 2, ⊤, [Node.root, c₁, c₀₁, c₁₁]⟩, some (.eval c₁₁)) := by
  have h₁₁ : count P [Node.root, c₁, c₀₁] (point P c₁₁) = 0 := by
    simp [count_cons, count_nil, d₃, d₅, d₆]
  have hb₁₁ := bValue_of_count_eq_zero (P := P) (k := 1) (n := n) (δ := δ) (y := y₀) h₁₁
  have ha : (TieRule.lex 2).argmax {c₀₀, c₀₁, c₁₀, c₁₁}
      (bValue P 1 n δ y₀ [Node.root, c₁, c₀₁]) = c₁₁ := by
    refine (TieRule.lex 2).argmax_eq_of_forall_lt (by simp) fun b hb hne ↦ ?_
    rw [hb₁₁, lt_top_iff_ne_top]
    refine bValue_ne_top ?_
    simp only [mem_insert, mem_singleton, hne, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simp [count_cons, count_nil, e₀₀, e₁₀]
  simp only [step, leaves_T₃_two, ha, hb₁₁, h₁₁]
  simp

variable (P) in
theorem tstep_seventeen : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₃, 3, 2, ⊤, [Node.root, c₁, c₀₁, c₁₁]⟩ =
    (⟨T₃, 0, 2, 0, [Node.root, c₁, c₀₁, c₁₁]⟩, none) := by
  simp [step, depth_T₃]

include e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆ in
/-- After the evaluation `4`, the next action of the steps of StoSOO is an expansion: all leaves
of depth `2` have count `1`, and the tie between them goes to `(2, 0)`. -/
theorem tstep_twenty : step P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀)
    ⟨T₃, 2, 2, 0, [Node.root, c₁, c₀₁, c₁₁]⟩ =
    (⟨T₃ ∪ univ.image (Node.child c₀₀), 3, 2,
      bValue P 1 n δ y₀ [Node.root, c₁, c₀₁, c₁₁] c₀₀, [Node.root, c₁, c₀₁, c₁₁]⟩,
      some (.expand c₀₀)) := by
  have h₀₀ : count P [Node.root, c₁, c₀₁, c₁₁] (point P c₀₀) = 1 := by
    simp [count_cons, count_nil, e₀₀, d₁.symm, d₂.symm, d₃.symm]
  have h₀₁ : count P [Node.root, c₁, c₀₁, c₁₁] (point P c₀₁) = 1 := by
    simp [count_cons, count_nil, d₂, d₄, d₆.symm]
  have h₁₀ : count P [Node.root, c₁, c₀₁, c₁₁] (point P c₁₀) = 1 := by
    simp [count_cons, count_nil, e₁₀, d₁, d₄.symm, d₅.symm]
  have h₁₁ : count P [Node.root, c₁, c₀₁, c₁₁] (point P c₁₁) = 1 := by
    simp [count_cons, count_nil, d₃, d₅, d₆]
  have ha : (TieRule.lex 2).argmax {c₀₀, c₀₁, c₁₀, c₁₁}
      (bValue P 1 n δ y₀ [Node.root, c₁, c₀₁, c₁₁]) = c₀₀ := by
    rw [TieRule.argmax_of_forall_eq _ (insert_nonempty _ _), lex_choose_c₀₀]
    simp [bValue_y₀ (h := h₀₀), bValue_y₀ (h := h₀₁), bValue_y₀ (h := h₁₀), bValue_y₀ (h := h₁₁)]
  simp only [step, leaves_T₃_two, ha, h₀₀]
  simp [bValue_nonneg]

include e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆ in
/-- The state after `17` steps, those of the run below: four evaluations. -/
theorem tstate_seventeen : state P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀) 17 =
    ⟨T₃, 3, 2, ⊤, [Node.root, c₁, c₀₁, c₁₁]⟩ := by
  simp only [state, tstep_zero, tstep_one, tstep_two, tstep_three, tstep_four,
    tstep_five (e₀ := e₀) (d₁ := d₁), tstep_six, tstep_seven, tstep_eight (e₀ := e₀) (d₁ := d₁),
    tstep_nine, tstep_ten, tstep_eleven (d₁ := d₁),
    tstep_twelve (e₀₀ := e₀₀) (e₁₀ := e₁₀) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄) (d₅ := d₅),
    tstep_thirteen, tstep_fourteen, tstep_fifteen,
    tstep_sixteen (e₀₀ := e₀₀) (e₁₀ := e₁₀) (d₃ := d₃) (d₅ := d₅) (d₆ := d₆)]

include e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆ in
/-- The evaluations and expansions of the first `17` steps, and of the first `21`: the steps of
StoSOO go on after the evaluation `4` with the expansion of `(2, 0)`. -/
theorem tactions :
    actions P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀) 17 =
      [.eval Node.root, .expand Node.root, .eval c₁, .expand c₀, .expand c₁, .eval c₀₁,
        .eval c₁₁] ∧
    actions P 1 2 (TieRule.lex 2) (bValue P 1 n δ y₀) 21 =
      [.eval Node.root, .expand Node.root, .eval c₁, .expand c₀, .expand c₁, .eval c₀₁,
        .eval c₁₁, .expand c₀₀] := by
  constructor <;>
  · simp only [actions, List.range_succ, List.range_zero, List.nil_append,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil, state, tstep_zero,
      tstep_one, tstep_two, tstep_three, tstep_four, tstep_five (e₀ := e₀) (d₁ := d₁),
      tstep_six, tstep_seven, tstep_eight (e₀ := e₀) (d₁ := d₁), tstep_nine, tstep_ten,
      tstep_eleven (d₁ := d₁),
      tstep_twelve (e₀₀ := e₀₀) (e₁₀ := e₁₀) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄)
        (d₅ := d₅),
      tstep_thirteen, tstep_fourteen, tstep_fifteen,
      tstep_sixteen (e₀₀ := e₀₀) (e₁₀ := e₁₀) (d₃ := d₃) (d₅ := d₅) (d₆ := d₆), tstep_seventeen,
      tstep_twenty (e₀₀ := e₀₀) (e₁₀ := e₁₀) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄)
        (d₅ := d₅) (d₆ := d₆)]
    rfl

include e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆ in
/-- With these centers, `m_2 = 4`: the centers of `(0, 0)`, `(1, 1)`, `(2, 1)` and `(2, 3)`. -/
theorem card_centersUpTo_two : (centersUpTo P 2).card = 4 := by
  classical
  rw [centersUpTo, nodesUpTo_two_two]
  simp only [image_insert, image_singleton, e₀, e₀₀, e₁₀, insert_idem]
  rw [show ({point P Node.root, point P c₁, point P Node.root, point P c₀₁, point P c₁,
      point P c₁₁} : Finset X) = {point P Node.root, point P c₁, point P c₀₁, point P c₁₁} by
    ext
    simp only [mem_insert, mem_singleton]
    tauto]
  rw [card_insert_of_notMem (by simp [d₁, d₂, d₃]), card_insert_of_notMem (by simp [d₄, d₅]),
    card_insert_of_notMem (by simp [d₆]), card_singleton]

include e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆ in
/-- **A run ending with tied expanded nodes.** With branching factor `2`, `(1, 0)` and `(2, 0)`
having the center of the root, `(2, 2)` that of `(1, 1)`, and the centers of the root, `(1, 1)`,
`(2, 1)` and `(2, 3)` distinct (so `m_2 = 4`), `k = 1`, `H = 2`, `n = 4 = k m_2`, `δ = 1/2`, the
rule `TieRule.lex` and the rewards `0`: StoSOO evaluates the center of the root, expands the root,
evaluates the center of `(1, 1)`, expands `(1, 0)` and `(1, 1)`, and evaluates the centers of
`(2, 1)` and `(2, 3)`. Its expanded nodes, the root, `(1, 0)` and `(1, 1)`, all have average `0`,
and the rule chooses the root. -/
theorem isRun_tied : IsRun P 1 2 4 (1 / 2) (TieRule.lex 2) y₀
    [.eval Node.root, .expand Node.root, .eval c₁, .expand c₀, .expand c₁, .eval c₀₁, .eval c₁₁]
    (point P Node.root) := by
  have h17 := tstate_seventeen (1 / 2) e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆ (n := 4)
  refine isRun_iff.2 ⟨le_rfl, by norm_num,
    by rw [card_centersUpTo_two e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆], by norm_num, by norm_num, 17,
    by rw [h17]; rfl, fun j hj ↦ ?_,
    (tactions (1 / 2) e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆ (n := 4)).1.symm,
    by rw [h17, expanded_T₃]; exact insert_nonempty _ _, ?_⟩
  · interval_cases j <;>
      simp only [state, tstep_zero, tstep_one, tstep_two, tstep_three, tstep_four,
        tstep_five (e₀ := e₀) (d₁ := d₁), tstep_six, tstep_seven,
        tstep_eight (e₀ := e₀) (d₁ := d₁), tstep_nine, tstep_ten, tstep_eleven (d₁ := d₁),
        tstep_twelve (e₀₀ := e₀₀) (e₁₀ := e₁₀) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (d₄ := d₄)
          (d₅ := d₅),
        tstep_thirteen, tstep_fourteen, tstep_fifteen] <;>
      simp [init]
  · rw [h17, expanded_T₃, TieRule.argmax_of_forall_eq _ (insert_nonempty _ _), lex_choose_root]
    intro a _ b _
    simp [mean]

include e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆ in
/-- The run stops at the evaluation `4`: the steps of StoSOO then expand `(2, 0)`, and the longer
list of evaluations and expansions is no run, for any point. -/
theorem not_isRun_tied_append (x : X) : ¬ IsRun P 1 2 4 (1 / 2) (TieRule.lex 2) y₀
    [.eval Node.root, .expand Node.root, .eval c₁, .expand c₀, .expand c₁, .eval c₀₁, .eval c₁₁,
      .expand c₀₀] x := fun h ↦ by
  have := (h.unique (isRun_tied e₀ e₀₀ e₁₀ d₁ d₂ d₃ d₄ d₅ d₆)).1
  simp at this

end Tied

end CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOO
