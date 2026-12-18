/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality
import Mathlib.Tactic.Linarith

/-!
# Complementary slackness for the inequality-form linear program

For `max cᵀx` with `Ax ≤ b`, `x ≥ 0`, the dual minimizes `bᵀy` with
`Aᵀy ≥ c`, `y ≥ 0`. The duality gap is the sum of each resource slack times its price and
each activity level times its reduced cost. For a feasible pair
those terms are nonnegative, so equality holds exactly when each vanishes.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization* (2004), §§5.2 and 5.5.2.
-/

public section

namespace MathlibExt.Analysis.Convex.LPDuality

open scoped Matrix

/-- The dual objective minus the primal objective splits into the two slack products.
This identity does not require feasibility. -/
theorem dualityGap_eq_slackProducts {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b y : Fin m → ℝ) (c x : Fin n → ℝ) :
    b ⬝ᵥ y - c ⬝ᵥ x = y ⬝ᵥ (b - A *ᵥ x) + x ⬝ᵥ (Aᵀ *ᵥ y - c) := by
  rw [dotProduct_sub, dotProduct_sub, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm b y, dotProduct_comm c x]
  linarith

/-- Complementary slackness: for a primal- and dual-feasible pair, the objectives agree
if and only if every row slack times its price and every reduced cost times its activity is zero.
Source: Boyd and Vandenberghe, *Convex Optimization* (2004), §5.5.2. -/
theorem objectives_eq_iff_complementarySlackness {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : 0 ≤ x) (hp : A *ᵥ x ≤ b) (hy : 0 ≤ y) (hd : c ≤ Aᵀ *ᵥ y) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔
      (∀ i, y i * (b i - (A *ᵥ x) i) = 0) ∧
      (∀ j, x j * ((Aᵀ *ᵥ y) j - c j) = 0) := by
  have hr (i) : 0 ≤ y i * (b i - (A *ᵥ x) i) := mul_nonneg (hy i) (sub_nonneg.mpr (hp i))
  have hc (j) : 0 ≤ x j * ((Aᵀ *ᵥ y) j - c j) := mul_nonneg (hx j) (sub_nonneg.mpr (hd j))
  have gap := dualityGap_eq_slackProducts A b y c x
  change _ = (∑ i, y i * (b i - (A *ᵥ x) i)) + ∑ j, x j * ((Aᵀ *ᵥ y) j - c j) at gap
  constructor
  · intro heq
    have hrow := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hr i)
    have hcol := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hc j)
    constructor
    · intro i
      have hi := Finset.single_le_sum (s := Finset.univ) (fun k _ => hr k) (Finset.mem_univ i)
      linarith [hr i]
    · intro j
      have hj := Finset.single_le_sum (s := Finset.univ) (fun k _ => hc k) (Finset.mem_univ j)
      linarith [hc j]
  · rintro ⟨hrow, hcol⟩
    simp only [hrow, hcol, Finset.sum_const_zero, add_zero] at gap
    linarith

end MathlibExt.Analysis.Convex.LPDuality
