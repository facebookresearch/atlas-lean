/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SequentialOnlineOptimization
import CSLibExt.MachineLearning.OptimisticOptimization.Loss
import CSLibExtTest.MachineLearning.OptimisticOptimization.HierarchicalPartitionTests
import Mathlib.Tactic

/-!
# Sequential online optimization: tests

On the dyadic partition of `[0, 1)` (`K = 2`):

* `f(x) = -|x - 3/10|` with `m = 2`: the run opens the root, the two cells of depth `1`, and the
  cell `[1/4, 1/2)` of depth `2`, whose center `3/8` has the largest value; it returns the center
  `5/16` of `[1/4, 3/8)`, with loss `1/80`. The first theorem with `δ_h = 2^{-h}` and `H = 1` gives
  the bound `1/4`, also for the loss `loss f x̂`. The run opens `1 + 2 + 1 = 4` cells, which is
  `1 + ⌊2/1⌋ + ⌊2/2⌋`.
* `f(x) = -x`, `δ_h = 2^{-h}`: at every depth only the leftmost center is near-optimal, so `C = 1`
  and `d = 0`, and every run with parameter `m` has loss at most `2^{-(m+1)}`.
-/

namespace CSLibExtTest.MachineLearning.SequentialOnlineOptimizationTests

open Finset Cslib.MachineLearning.OptimisticOptimization
  Cslib.MachineLearning.SequentialOnlineOptimization
  CSLibExtTest.MachineLearning.OptimisticOptimization

/-! ### The dyadic partition -/

-- The center of the cell `(h, i)` is `(2 i + 1) / 2^{h+1}`.
private theorem center_val (h : ℕ) (i : Fin (2 ^ h)) :
    (dyadic.center h i : ℝ) = (2 * i + 1) / 2 ^ (h + 1) := by
  have e := two_pow_mul_dyadicCenter h i
  rw [dyadic_center]
  rw [pow_succ]
  field_simp
  linarith

-- Two points of the same cell of depth `h` are less than `2^{-h}` apart.
private theorem abs_sub_lt {h : ℕ} {i : Fin (2 ^ h)} {x y : Set.Ico (0 : ℝ) 1}
    (hx : x ∈ dyadic.cell h i) (hy : y ∈ dyadic.cell h i) :
    |(x : ℝ) - y| ≤ (1 / 2) ^ h := by
  rw [dyadic_cell, Set.mem_preimage, Set.mem_Ico] at hx hy
  have e : ((i : ℝ) + 1) / 2 ^ h - i / 2 ^ h = (1 / 2) ^ h := by
    rw [one_div_pow, ← sub_div]; ring
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-! ### `f(x) = -|x - 3/10|` with `m = 2` -/

-- The function and its maximizer.
private noncomputable def f : Set.Ico (0 : ℝ) 1 → ℝ := fun x => -|(x : ℝ) - 3 / 10|

private noncomputable def xs : Set.Ico (0 : ℝ) 1 := ⟨3 / 10, by norm_num, by norm_num⟩

private theorem hxs : ∀ h i, xs ∈ dyadic.cell h i → ∀ x ∈ dyadic.cell h i,
    f xs - (1 / 2) ^ h ≤ f x := fun h i hs x hx => by
  have := abs_sub_lt hx hs
  simp only [xs] at this
  simp only [f, xs, sub_self, abs_zero, neg_zero, zero_sub]
  linarith

-- The cells opened at each depth.
private def O : ℕ → Finset (Node 2)
  | 0 => {Node.root}
  | 1 => {⟨1, 0⟩, ⟨1, 1⟩}
  | 2 => {⟨2, 1⟩}
  | _ => ∅

private theorem children_O0 : children (O 0) = {⟨1, 0⟩, ⟨1, 1⟩} := by decide

private theorem children_O1 : children (O 1) = {⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩} := by decide

private theorem children_O2 : children (O 2) = {⟨3, 2⟩, ⟨3, 3⟩} := by decide

-- The value of `f` at the center of the node `⟨h, i⟩`.
private theorem value (h : ℕ) (i : Fin (2 ^ h)) :
    f (dyadic.center h i) = -|(2 * (i : ℝ) + 1) / 2 ^ (h + 1) - 3 / 10| := by
  simp only [f, center_val]

/-- The run with `m = 2`: the cells listed in `O` are opened, and the center `5/16` of the cell
`(3, 2)` is returned. -/
theorem isRun : IsRun dyadic f 2 O ⟨3, 2⟩ where
  zero := rfl
  subset h hh := by
    interval_cases h
    · rw [children_O0]; rfl
    · rw [children_O1]; decide
  card h hh := by
    interval_cases h
    · rw [children_O0]; rfl
    · rw [children_O1]; rfl
  top h hh c hc c' hc' hnot := by
    interval_cases h
    · rw [children_O0] at hc'
      exact absurd hc' hnot
    · rw [children_O1] at hc'
      simp only [O, mem_singleton] at hc hnot
      subst hc
      simp only [mem_insert, mem_singleton] at hc'
      rcases hc' with rfl | rfl | rfl | rfl
      · rw [value, value]; norm_num [abs_of_nonneg, abs_of_nonpos]
      · exact absurd rfl hnot
      · rw [value, value]; norm_num [abs_of_nonneg, abs_of_nonpos]
      · rw [value, value]; norm_num [abs_of_nonneg, abs_of_nonpos]
  mem := ⟨2, le_rfl, by rw [children_O2]; decide⟩
  max h hh c hc := by
    rw [value]
    interval_cases h
    · rw [children_O0] at hc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl <;> (rw [value]; norm_num [abs_of_nonneg, abs_of_nonpos])
    · rw [children_O1] at hc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        (rw [value]; norm_num [abs_of_nonneg, abs_of_nonpos])
    · rw [children_O2] at hc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl <;> norm_num [value, abs_of_nonneg, abs_of_nonpos]

/-- The loss of the run is `1/80`, and the first theorem with `δ_h = 2^{-h}` and `H = 1` bounds it
by `1/4`: at depth `1`, `N_1 ≤ 2 = m`. -/
example : f xs - f (dyadic.center 3 2) = 1 / 80 ∧
    f xs - f (dyadic.center (⟨3, 2⟩ : Node 2).1 (⟨3, 2⟩ : Node 2).2) ≤ (1 / 2) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [value]; norm_num [f, xs, abs_of_nonneg, abs_of_nonpos]
  · refine (isRun.loss_le_of_mul_numAbove_le hxs).1 1 fun h h1 hh => ?_
    have : h = 1 := by omega
    subst this
    have : numAbove dyadic f 1 (f xs - (1 / 2) ^ 1) ≤ 2 :=
      (card_filter_le _ _).trans (by simp)
    omega

/-- The same bound for the loss `loss f x̂`: the maximum of `f` is `f(3/10) = 0`. -/
example : loss f (dyadic.center (⟨3, 2⟩ : Node 2).1 (⟨3, 2⟩ : Node 2).2) ≤ 1 / 4 := by
  rw [loss_eq_max_sub (x₀ := xs) fun y => by simp [f, xs]]
  have := (isRun.loss_le_of_mul_numAbove_le hxs).1 1 fun h h1 hh => by
    have : h = 1 := by omega
    subst this
    have : numAbove dyadic f 1 (f xs - (1 / 2) ^ 1) ≤ 2 :=
      (card_filter_le _ _).trans (by simp)
    omega
  norm_num at this ⊢
  exact this

/-- The run opens `1 + 2 + 1 = 4` cells, which is `1 + ⌊2/1⌋ + ⌊2/2⌋`. -/
example : ∑ h ∈ range 3, (O h).card = 1 + (2 / 1 + 2 / 2) := by decide

/-! ### `f(x) = -x`: one near-optimal center per depth -/

-- The function and its maximizer `0`.
private def g : Set.Ico (0 : ℝ) 1 → ℝ := fun x => -(x : ℝ)

private def zero : Set.Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩

private theorem hzero : ∀ h i, zero ∈ dyadic.cell h i → ∀ x ∈ dyadic.cell h i,
    g zero - 1 * (1 / 2) ^ h ≤ g x := fun h i hs x hx => by
  have := abs_sub_lt hx hs
  simp only [g, zero, neg_zero, one_mul, zero_sub, neg_le_neg_iff]
  rw [abs_le] at this
  simp only [zero] at this
  linarith [this.2]

-- At every depth only the leftmost center is within `2^{-h}` of the maximum.
private theorem numAbove_le (h : ℕ) :
    (numAbove dyadic g h (g zero - 1 * (1 / 2) ^ h) : ℝ) ≤ 1 := by
  have hsub : (univ.filter fun i : Fin (2 ^ h) =>
      g zero - 1 * (1 / 2) ^ h ≤ g (dyadic.center h i)) ⊆ {⟨0, by positivity⟩} := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and, g, zero, center_val] at hi
    rw [mem_singleton]
    refine Fin.ext ?_
    simp only
    have h2 : (0 : ℝ) < 2 ^ (h + 1) := by positivity
    have h3 : (2 * (i : ℝ) + 1) / 2 ^ (h + 1) ≤ (1 / 2) ^ h := by linarith
    have e : (1 / 2 : ℝ) ^ h * 2 ^ (h + 1) = 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    rw [div_le_iff₀ h2, e] at h3
    have : (i : ℝ) < 1 := by linarith
    have : (i : ℕ) < 1 := by exact_mod_cast this
    omega
  have := card_le_card hsub
  rw [card_singleton] at this
  exact_mod_cast this

/-- Every run with parameter `m` on `f(x) = -x` returns a point within `2^{-(m+1)}` of the
maximum `0`: the second theorem with `ν = 1`, `ρ = 1/2`, `C = 1` and `d = 0`. -/
example (m : ℕ) (O' : ℕ → Finset (Node 2)) (r : Node 2) (hrun : IsRun dyadic g m O' r) :
    g zero - g (dyadic.center r.1 r.2) ≤ (1 / 2) ^ (m + 1) := by
  have h := ((hrun.loss_le_of_numAbove_le_rpow hzero 1).1 fun h _ => numAbove_le h).1
  simpa using h

end CSLibExtTest.MachineLearning.SequentialOnlineOptimizationTests
