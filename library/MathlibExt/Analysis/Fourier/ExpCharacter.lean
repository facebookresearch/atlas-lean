/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: Babak Modami
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

-- Source: Lean Definition Library (Airtable) records: Geometry 531

open MeasureTheory Complex ENNReal

/-!
# Exponential characters are in L^p

## References

* https://en.wikipedia.org/wiki/Fourier_transform (for `expChar_continuous`)
-/

namespace MetaMathlibExt

-- Geometry 531: Exponential characters are in L^p

noncomputable def expChar {d : ℕ} (lam x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ↑(2 * Real.pi * @inner ℝ _ _ lam x))

/-- For `λ ∈ ℝᵈ`, the exponential character `x ↦ e^{2π i⟨λ, x⟩}` is continuous on `ℝᵈ`. -/
lemma expChar_continuous {d : ℕ} (lam : EuclideanSpace ℝ (Fin d)) :
    Continuous (expChar lam) := by
  unfold expChar
  apply Continuous.cexp
  apply Continuous.mul continuous_const
  exact Complex.continuous_ofReal.comp
    (continuous_const.mul (innerSL ℝ lam).continuous)

lemma expChar_norm {d : ℕ} (lam x : EuclideanSpace ℝ (Fin d)) :
    ‖expChar lam x‖ = 1 := by
  unfold expChar
  have h : (Complex.I * ↑(2 * Real.pi * @inner ℝ _ _ lam x) : ℂ).re = 0 := by simp
  rw [Complex.norm_exp, h, Real.exp_zero]

lemma expChar_memLp {d : ℕ} (Omega : Set (EuclideanSpace ℝ (Fin d)))
    (hOmega_fin : volume Omega < ⊤)
    (lam : EuclideanSpace ℝ (Fin d))
    (p : ℝ≥0∞) :
    MemLp (fun x => expChar lam x) p (volume.restrict Omega) := by
  have : IsFiniteMeasure (volume.restrict Omega) := ⟨by simpa using hOmega_fin⟩
  exact MemLp.of_bound (expChar_continuous lam).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (expChar_norm lam x).le)

end MetaMathlibExt

end
