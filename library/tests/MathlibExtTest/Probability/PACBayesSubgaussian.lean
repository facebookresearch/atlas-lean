/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PACBayesSubgaussian

/-! Tests for the PAC-Bayes bound for sub-Gaussian losses. -/

@[expose] public section

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Probability.PACBayes MathlibExt.InformationTheory.DonskerVaradhan

namespace MathlibExtTest.Probability.PACBayesSubgaussian

/-- For losses with values in `[0, C]`, the bound for sub-Gaussian losses, with variance proxy
`C² / 4` from Hoeffding's lemma, gives exactly the statement of `catoni_pacBayes`: the
integrability premises hold for bounded losses, and `λ (C² / 4) / (2 n) = λ C² / (8 n)`. -/
example {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵] (π : Measure Θ)
    [IsProbabilityMeasure π] (D : Measure 𝒵) [IsProbabilityMeasure D] {ℓ : Θ → 𝒵 → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) {C : ℝ} (hℓC : ∀ θ z, ℓ θ z ∈ Set.Icc 0 C) {n : ℕ}
    (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => D)
      {S | ¬ ∀ ρ : Measure Θ, IsProbabilityMeasure ρ → klDiv ρ π ≠ ⊤ →
        ∫ θ, (∫ z, ℓ θ z ∂D) ∂ρ ≤ ∫ θ, ((n : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂ρ
          + lam * C ^ 2 / (8 * n) + ((klDiv ρ π).toReal + Real.log (1 / δ)) / lam}
      ≤ ENNReal.ofReal δ := by
  have hsub : ∀ θ, HasSubgaussianMGF (fun z => ℓ θ z - ∫ z', ℓ θ z' ∂D)
      ((‖C - 0‖₊ / 2) ^ 2) D := fun θ =>
    hasSubgaussianMGF_of_mem_Icc (hℓ.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ (hℓC θ))
  refine (measure_mono ?_).trans (pacBayes_of_hasSubgaussianMGF π D hℓ hsub hn hlam hδ)
  intro S hS
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hS ⊢
  obtain ⟨ρ, hρ, hKL, hlt⟩ := hS
  have hR : Measurable fun θ => ∫ z, ℓ θ z ∂D :=
    (hℓ.stronglyMeasurable.integral_prod_right' (ν := D)).measurable
  have hrm : Measurable fun θ => (n : ℝ)⁻¹ * ∑ i, ℓ θ (S i) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hℓ.comp (measurable_id.prodMk measurable_const))
  have hRb : ∀ θ, |∫ z, ℓ θ z ∂D| ≤ C := fun θ => by
    have := risk_mem_Icc D hℓ hℓC θ
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hrb : ∀ θ, |(n : ℝ)⁻¹ * ∑ i, ℓ θ (S i)| ≤ C := fun θ => by
    have := empiricalRisk_mem_Icc hℓC hn θ S
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  refine ⟨ρ, hρ, hKL, (integrable_of_bounded hR hRb).1, (integrable_of_bounded hrm hrb).1, ?_⟩
  have hc : lam * (((‖C - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) / (2 * n) = lam * C ^ 2 / (8 * n) := by
    push_cast
    rw [sub_zero, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hc]
  exact hlt

end MathlibExtTest.Probability.PACBayesSubgaussian
