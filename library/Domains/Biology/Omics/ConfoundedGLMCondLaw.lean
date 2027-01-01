/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLMSample

/-!
# Events of a confounded GLM sample through the conditional law of the responses

In the sampling model `IsConfoundedSample`, the responses given `(X, W)` are independent with laws
`F.law θ*_ij`. So, for measurable `A` and `S`, the probability that `(X, W)` lies in `A` and
`((X, W), Y)` lies in `S` is at most any nonnegative bound `b` on the conditional probability of `S`
under the product law that is valid for every `(X, W) ∈ A`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability

namespace Domains.Biology.Omics.ConfoundedGLM

variable {Ω : Type*} [MeasurableSpace Ω] {n p d r : ℕ}

theorem measureReal_le_of_condLaw (F : RegularExpFamily) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (W : Ω → Matrix (Fin n) (Fin r) ℝ)
    (Y : Ω → Fin n → Fin p → ℝ) (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin d) ℝ) (hs : IsConfoundedSample F μ X W Y B Γ D)
    (A : Set (Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ)) (hA : MeasurableSet A)
    (S : Set ((Matrix (Fin n) (Fin d) ℝ × Matrix (Fin n) (Fin r) ℝ) × (Fin n → Fin p → ℝ)))
    (hS : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (hbound : ∀ xw ∈ A, (Measure.pi fun i => Measure.pi fun j =>
        F.law (naturalParamMatrix xw.1 (B + Γ * D) xw.2 Γ i j)).real {y | (xw, y) ∈ S} ≤ b) :
    μ.real {ω | (X ω, W ω) ∈ A ∧ ((X ω, W ω), Y ω) ∈ S} ≤ b := by
  obtain ⟨hX, hW, hY, -, -, -, hcond⟩ := hs
  have hXW : Measurable fun ω => (X ω, W ω) := hX.prodMk hW
  have hS' : MeasurableSet (Prod.fst ⁻¹' A ∩ S) := (measurable_fst hA).inter hS
  -- disintegrate the joint law of `((X, W), Y)` along the law of `(X, W)`
  have key : μ {ω | (X ω, W ω) ∈ A ∧ ((X ω, W ω), Y ω) ∈ S} ≤ ENNReal.ofReal b := by
    calc μ {ω | (X ω, W ω) ∈ A ∧ ((X ω, W ω), Y ω) ∈ S}
        = μ.map (fun ω => ((X ω, W ω), Y ω)) (Prod.fst ⁻¹' A ∩ S) :=
          (Measure.map_apply (hXW.prodMk hY) hS').symm
      _ = (μ.map (fun ω => (X ω, W ω)) ⊗ₘ condDistrib Y (fun ω => (X ω, W ω)) μ)
            (Prod.fst ⁻¹' A ∩ S) := by
          rw [compProd_map_condDistrib hXW.aemeasurable hY.aemeasurable]
      _ = ∫⁻ xw, condDistrib Y (fun ω => (X ω, W ω)) μ xw (Prod.mk xw ⁻¹' (Prod.fst ⁻¹' A ∩ S))
            ∂μ.map (fun ω => (X ω, W ω)) := Measure.compProd_apply hS'
      _ = ∫⁻ ω, condDistrib Y (fun ω => (X ω, W ω)) μ (X ω, W ω)
            (Prod.mk (X ω, W ω) ⁻¹' (Prod.fst ⁻¹' A ∩ S)) ∂μ :=
          lintegral_map (Kernel.measurable_kernel_prodMk_left hS') hXW
      _ ≤ ∫⁻ _, ENNReal.ofReal b ∂μ := by
          refine lintegral_mono_ae (hcond.mono fun ω hω => ?_)
          by_cases hA' : (X ω, W ω) ∈ A
          · have hset : Prod.mk (X ω, W ω) ⁻¹' (Prod.fst ⁻¹' A ∩ S) =
                {y | ((X ω, W ω), y) ∈ S} := by
              ext y
              simp [hA']
            have hfin : condDistrib Y (fun ω => (X ω, W ω)) μ (X ω, W ω)
                {y | ((X ω, W ω), y) ∈ S} ≠ ⊤ := measure_ne_top _ _
            rw [hset, ← ENNReal.ofReal_toReal hfin, hω, ← measureReal_def]
            exact ENNReal.ofReal_le_ofReal (hbound (X ω, W ω) hA')
          · have hset : Prod.mk (X ω, W ω) ⁻¹' (Prod.fst ⁻¹' A ∩ S) = ∅ := by
              ext y
              simp [hA']
            simp [hset]
      _ = ENNReal.ofReal b := by simp
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hb key

end Domains.Biology.Omics.ConfoundedGLM
