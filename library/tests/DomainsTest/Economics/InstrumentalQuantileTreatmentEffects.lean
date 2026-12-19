/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InstrumentalQuantileTreatmentEffects

/-!
# Tests for the instrumental quantile treatment effects model

* The quantile treatment effect is the difference of the two quantile treatment responses.
* Latent data in the model have measurable ranks and satisfy the selection equation
  `D = δ(Z, X, V)` almost surely.
* For latent data in the model whose two ranks coincide, the observed outcome is almost surely the
  quantile treatment response of the received treatment at that common rank.
* When the treatment is always `1`, no latent data whose selection rule always gives `0` lie in the
  model: the selection equation would fail almost surely, on a probability space.
-/

open MeasureTheory ProbabilityTheory
open MathlibExt.Economics.InstrumentalQuantileTreatmentEffectsModelWanted

namespace DomainsTest.Economics.InstrumentalQuantileTreatmentEffects

variable {Ω C I : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace I]
  (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
  (D : Ω → Fin 2) (X : Ω → C) (Z : Ω → I) (Yp : Fin 2 → Ω → ℝ) (Y : Ω → ℝ)
  (hD : Measurable D) (hX : Measurable X) (hZ : Measurable Z)
  (hYp : ∀ d, Measurable (Yp d)) (hY : Measurable Y)

-- The quantile treatment effect is the difference of the two quantile treatment responses.
example (x : C) (τ : ℝ) :
    quantileTreatmentEffect P Yp X x τ =
      quantileTreatmentResponse P Yp X 1 x τ - quantileTreatmentResponse P Yp X 0 x τ :=
  rfl

-- Latent data in the model have measurable ranks and satisfy the selection equation a.s.
example (model : IVQRLatentData Ω C I n)
    (h : model ∈ (instrumentalQuantileTreatmentEffectsModel P n D X Z Yp Y hD hX hZ hYp hY).1) :
    (∀ d, Measurable (model.U d)) ∧ ∀ᵐ ω ∂P, D ω = model.δ (Z ω) (X ω) (model.V ω) := by
  rw [(instrumentalQuantileTreatmentEffectsModel P n D X Z Yp Y hD hX hZ hYp hY).2] at h
  exact ⟨h.1, h.2.2.2.1.mono fun _ hω => hω.2.2.2.2.1⟩

-- With equal ranks, the observed outcome is a.s. the response of the received treatment.
example (model : IVQRLatentData Ω C I n) (hU : model.U 1 = model.U 0)
    (h : model ∈ (instrumentalQuantileTreatmentEffectsModel P n D X Z Yp Y hD hX hZ hYp hY).1) :
    ∀ᵐ ω ∂P, Y ω = quantileTreatmentResponse P Yp X (D ω) (X ω) (model.U 0 ω) := by
  rw [(instrumentalQuantileTreatmentEffectsModel P n D X Z Yp Y hD hX hZ hYp hY).2] at h
  filter_upwards [h.2.2.2.1] with ω hω
  rw [hω.2.2.2.2.2, hU]
  congr 1
  ring

-- With the treatment always `1`, latent data whose selection rule is constantly `0` are excluded.
example (U : Fin 2 → Ω → ℝ) (V : Ω → (Fin n → ℝ)) :
    (⟨U, V, fun _ _ _ => 0⟩ : IVQRLatentData Ω C I n) ∉
      (instrumentalQuantileTreatmentEffectsModel P n (fun _ => 1) X Z Yp Y measurable_const hX
        hZ hYp hY).1 := by
  intro h
  rw [(instrumentalQuantileTreatmentEffectsModel P n (fun _ => 1) X Z Yp Y measurable_const hX
    hZ hYp hY).2] at h
  obtain ⟨_, hω⟩ := h.2.2.2.1.exists
  exact absurd hω.2.2.2.2.1 (by simp)

end DomainsTest.Economics.InstrumentalQuantileTreatmentEffects
