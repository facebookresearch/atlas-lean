/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.AutissierInvariant

open Complex Matrix MeasureTheory
open scoped Real

variable {g : ℕ}

-- Autissier's invariant is `-∫ log |F_τ|` for the normalized theta function.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    Siegel.autissierInvariant τ =
      ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (-ENNReal.log
          ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal :
          ENNReal) : EReal) -
      ((∫⁻ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
        (ENNReal.log
          ‖Siegel.normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ₑ).toENNReal :
          ENNReal) : EReal) :=
  Siegel.autissierInvariant_eq_neg_integral_log_normalizedTheta hτ

-- With `main`'s bound `∫ log |F_τ| ≤ 0`, Autissier's invariant is nonnegative.
example {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ Siegel.upperHalfSpace g) :
    0 ≤ Siegel.autissierInvariant τ := by
  obtain ⟨-, hP, hle⟩ := Siegel.integral_log_enorm_normalizedTheta_nonpos hτ
  rw [Siegel.autissierInvariant_eq_neg_integral_log_normalizedTheta hτ,
    EReal.sub_nonneg (Or.inr (by simpa using hP.ne)) (Or.inl (EReal.coe_ennreal_ne_bot _))]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hle

#print axioms Siegel.autissierInvariant
#print axioms Siegel.autissierInvariant_eq_neg_integral_log_normalizedTheta
