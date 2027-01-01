/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearFeasibility.ApproximateEllipsoid

open Matrix MathlibExt.Analysis.Convex.EllipsoidMethod MathlibExt.Analysis.Convex.LinearFeasibility

/-! Non-vacuity: the unit disc contains the unit disc, and then the ball of radius `1 / 2`. -/

example : BallIn (0 : Fin 2 → ℝ) 1 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  ballIn_init zero_le_one (by simp)

example : {x : Fin 2 → ℝ | (x - 0) ⬝ᵥ (x - 0) ≤ (1 / 2 : ℝ) ^ 2} ⊆
    ellipsoid 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine (ballIn_iff_subset (PosDef.one.smul (by norm_num)) (by norm_num)).1 ?_
  exact ballIn_init (by norm_num) (by norm_num)

/-! One rounded step: an exact central cut keeps the ball, and rounding shrinks its radius. -/

example {n : ℕ} {z a a' c : Fin n → ℝ} {A A' : Matrix (Fin n) (Fin n) ℝ} {ρ δ η : ℝ}
    (hn : 2 ≤ n) (hA : A.PosDef) (h : BallIn z ρ a A) (hρ : 0 < ρ) (hc : c ≠ 0)
    (hcut : c ⬝ᵥ z + ρ * √(c ⬝ᵥ c) ≤ c ⬝ᵥ a) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ha : ∀ i, |a' i - nextCenter a A c i| ≤ δ)
    (hA' : ∀ i j, |A' i j - nextMatrix A c i j| ≤ η) :
    BallIn z (ρ - n * δ - n * η / ρ) a' A' :=
  (h.next hn hA hρ.le hc hcut).perturb hρ hδ hη ha hA'

/-! The determinant is monotone in the Loewner order; the smaller matrix need only be positive
semidefinite and the larger one symmetric. -/

example : (0 : Matrix (Fin 2) (Fin 2) ℝ).det ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ).det :=
  det_le_det_of_quad_le PosSemidef.zero isHermitian_one fun v => by
    simp only [zero_mulVec, dotProduct_zero, one_mulVec]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-! The determinant is squeezed between `ρ^(2n)` and its exponential decrease. -/

example {n : ℕ} {z a c : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hn : 2 ≤ n) (hA : A.PosDef) (h : BallIn z ρ a A) (hρ : 0 < ρ) (hc : c ≠ 0)
    (hcut : c ⬝ᵥ z + ρ * √(c ⬝ᵥ c) ≤ c ⬝ᵥ a) :
    ρ ^ (2 * n) ≤ Real.exp (-1 / ((n : ℝ) + 1)) * A.det :=
  ((h.next hn hA hρ.le hc hcut).pow_le_det (nextMatrix_posDef hn hA (c := c)) hρ).trans
    (det_nextMatrix_le hn hA hc)

/-- A rounded matrix within `η` of `A` has determinant at most `(1 + n η / ρ²)ⁿ det A`. -/
example {n : ℕ} {z a : Fin n → ℝ} {A A' : Matrix (Fin n) (Fin n) ℝ} {ρ η : ℝ}
    (hA : A.PosDef) (hA' : A'.PosDef) (h : BallIn z ρ a A) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hclose : ∀ i j, |A' i j - A i j| ≤ η) :
    A'.det ≤ (1 + n * η / ρ ^ 2) ^ n * A.det :=
  det_le_of_entry_close hA' hA hρ hη (h.sq_mul_le hρ) hclose

/-! Size bounds through the trace. -/

example {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ} (hn : 2 ≤ n) (hA : A.PosDef)
    (_hc : c ≠ 0) (i j : Fin n) :
    |nextMatrix A c i j| ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) * A.trace :=
  (abs_le_trace_of_posSemidef (nextMatrix_posDef hn hA (c := c)).posSemidef i j).trans
    (trace_nextMatrix_le hn A c)

example (i j : Fin 3) :
    |(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ (1 : Matrix (Fin 3) (Fin 3) ℝ).trace :=
  abs_le_trace_of_posSemidef PosSemidef.one i j

example {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ} (hA : A.PosDef) (hc : c ≠ 0)
    (i : Fin n) : |cutDirection A c i| ≤ √(A.trace) :=
  (abs_cutDirection_le hA hc i).trans
    (Real.sqrt_le_sqrt ((le_abs_self _).trans (abs_le_trace_of_posSemidef hA.posSemidef i i)))
