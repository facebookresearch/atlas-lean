/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HalfStripHeightFactor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Set Real MathlibExt.Analysis.PDE.HalfStripHeightFactor

namespace MathlibExtTest.Analysis.PDE.HalfStripHeightFactor

-- The hyperbolic cosine solves `φ'' = φ` but is not of the form `A e^{-y}`, so it is not bounded
-- on `(0, ∞)`.
example : ¬ ∃ M, ∀ y, 0 < y → |cosh y| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨A, hA⟩ := exists_eq_mul_exp_neg_sqrt_mul_of_bounded (lam := 1) zero_le_one
    Real.contDiff_cosh.contDiffOn (fun y _ => by simp [Real.deriv_cosh, Real.deriv_sinh]) hM
  have key : ∀ y, 0 < y → cosh y * exp y = A := fun y hy => by
    rw [hA y hy, Real.sqrt_one, one_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hc : ∀ y, cosh y * exp y = (exp (2 * y) + 1) / 2 := fun y => by
    have h1 : exp y * exp y = exp (2 * y) := by rw [← exp_add]; ring_nf
    have h2 : exp (-y) * exp y = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [cosh_eq]
    linear_combination (h1 + h2) / 2
  have h := (key 1 one_pos).trans (key 2 two_pos).symm
  rw [hc, hc] at h
  norm_num [Real.exp_eq_exp] at h

-- At a zero eigenvalue the height factor of a bounded separated mode is constant.
example {L M : ℝ} {X Y : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hXd : DifferentiableOn ℝ X (Ioo 0 L))
    (hX'' : ∀ x ∈ Ioo 0 L, HasDerivAt (deriv X) (-(0 * X x)) x)
    (hX0 : ∃ x₀ ∈ Ioo 0 L, X x₀ ≠ 0)
    (hu : MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn
      {p | 0 < p 0 ∧ p 0 < L ∧ 0 < p 1} u)
    (hsep : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 0 → p 0 < L → 0 < p 1 →
      u p = X (p 0) * Y (p 1))
    (hbdd : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 0 → p 0 < L → 0 < p 1 → |u p| ≤ M) :
    Y 1 = Y 2 := by
  obtain ⟨A, hA⟩ :=
    (height_factor_of_bounded_separated_mode le_rfl hXd hX'' hX0 hu hsep hbdd).2 rfl
  rw [hA 1 one_pos, hA 2 two_pos]

-- At a positive eigenvalue the height factor decays by the factor `e^{-√λ}` per unit height.
example {L lam M : ℝ} (hlam : 0 < lam) {X Y : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hXd : DifferentiableOn ℝ X (Ioo 0 L))
    (hX'' : ∀ x ∈ Ioo 0 L, HasDerivAt (deriv X) (-(lam * X x)) x)
    (hX0 : ∃ x₀ ∈ Ioo 0 L, X x₀ ≠ 0)
    (hu : MathlibExt.Analysis.AMR22Problem3027Wanted.IsHarmonicOn
      {p | 0 < p 0 ∧ p 0 < L ∧ 0 < p 1} u)
    (hsep : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 0 → p 0 < L → 0 < p 1 →
      u p = X (p 0) * Y (p 1))
    (hbdd : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 0 → p 0 < L → 0 < p 1 → |u p| ≤ M) :
    Y 2 = Y 1 * exp (-√lam) := by
  obtain ⟨A, hA⟩ :=
    (height_factor_of_bounded_separated_mode hlam.le hXd hX'' hX0 hu hsep hbdd).1 hlam
  rw [hA 1 one_pos, hA 2 two_pos, mul_assoc, ← exp_add]
  ring_nf

end MathlibExtTest.Analysis.PDE.HalfStripHeightFactor
