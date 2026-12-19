/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.IntegerElementDistinctness
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Tests for the integer element distinctness lower bound

Corollaries of `exists_le_height_of_decidesIntegerDistinctness`: heights of deciding trees are
unbounded in `n`, no fixed height suffices for all `n`, and the bound transfers to trees deciding
the all-good problem. A concrete two-coordinate tree shows that deciding trees exist.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.Geometry.IntegerElementDistinctness

open Cslib.Algorithms.Lean.Geometry Cslib.Algorithms.Lean.Geometry.AlignmentFilterLowerBound
open WantedExt.Algorithms.Lean.Geometry.IntegerElementDistinctnessWanted

/-- The order-one tree testing the sign of `x 0 - x 1`. -/
noncomputable def distinctTwo : AlgebraicDecisionTree 2 1 :=
  .branch (MvPolynomial.X 0 - MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X]))
    (.leaf true) (.leaf false) (.leaf true)

/-- The hypothesis of the theorem is satisfiable: `distinctTwo` decides integer element
distinctness on two coordinates. -/
theorem decides_distinctTwo : DecidesIntegerDistinctness distinctTwo := by
  intro x
  have hinj : Function.Injective x ↔ x 0 ≠ x 1 := by
    constructor
    · intro h h01
      exact absurd (h h01) (by decide)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  rw [hinj]
  have e1 : MvPolynomial.eval (fun i => (x i : ℝ))
      (MvPolynomial.X 0 - MvPolynomial.X 1) < 0 ↔ x 0 < x 1 := by
    simp [sub_neg]
  have e2 : MvPolynomial.eval (fun i => (x i : ℝ))
      (MvPolynomial.X 0 - MvPolynomial.X 1) = 0 ↔ x 0 = x 1 := by
    simp [sub_eq_zero]
  simp only [distinctTwo, AlgebraicDecisionTree.run_branch, e1, e2]
  split_ifs with h1 h2 <;>
    simp only [AlgebraicDecisionTree.run_leaf, true_iff, Bool.false_eq_true, false_iff, not_not,
      ne_eq] <;> omega

/-- Its height is one. -/
example : distinctTwo.height = 1 := by
  simp [distinctTwo, AlgebraicDecisionTree.height_branch]

/-- The theorem at order two. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n]
    (T : AlgebraicDecisionTree n 2), DecidesIntegerDistinctness T →
      c * n * Real.log n ≤ T.height :=
  exists_le_height_of_decidesIntegerDistinctness 2

/-- Heights of trees deciding integer element distinctness are unbounded: every height `H` is
forced once `n` is large. -/
theorem le_height_of_large (d : ℕ) [NeZero d] (H : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ [NeZero n] (T : AlgebraicDecisionTree n d),
      DecidesIntegerDistinctness T → H ≤ T.height := by
  obtain ⟨c, hc, N₀, h⟩ := exists_le_height_of_decidesIntegerDistinctness d
  refine ⟨max (max N₀ 3) ⌈(H : ℝ) / c⌉₊, fun n hn _ T hT => ?_⟩
  have hb := h n (le_of_max_le_left (le_of_max_le_left hn)) T hT
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right (le_of_max_le_left hn)
  have hH : (H : ℝ) / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hcn : (H : ℝ) ≤ c * n := by rwa [div_le_iff₀ hc, mul_comm] at hH
  have : c * n ≤ c * n * Real.log n := le_mul_of_one_le_right (by positivity) hlog
  exact_mod_cast hcn.trans (this.trans hb)

/-- No single height suffices for every input size. -/
example (d H : ℕ) [NeZero d] : ¬ ∀ n, ∀ [NeZero n], ∃ T : AlgebraicDecisionTree n d,
    DecidesIntegerDistinctness T ∧ T.height < H := by
  intro h
  obtain ⟨N, hN⟩ := le_height_of_large d H
  have : NeZero (N + 1) := ⟨N.succ_ne_zero⟩
  obtain ⟨T, hT, hlt⟩ := h (N + 1)
  exact absurd (hN (N + 1) (Nat.le_succ N) T hT) (not_le.mpr hlt)

/-- Combined with the reduction, trees deciding the all-good problem on `3 * n` coordinates
also need `Ω(n log n)` tests. -/
example (d : ℕ) [NeZero d] : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ [NeZero n]
    (T : AlgebraicDecisionTree (3 * n) d), DecidesAllGood T →
      c * n * Real.log n ≤ T.height := by
  obtain ⟨c, hc, N₀, h⟩ := exists_le_height_of_decidesIntegerDistinctness d
  exact ⟨c, hc, N₀, fun _ hn _ T hT => le_height_of_decidesAllGood h hn T hT⟩

end CSLibExtTest.Algorithms.Lean.Geometry.IntegerElementDistinctness
