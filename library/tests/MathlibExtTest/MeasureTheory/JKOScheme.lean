/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.JKOScheme
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the convergence of the JKO scheme

The theorem is applied to the uniform law on the unit interval in the quadratic potential `x²` on
the real line, tested against the discontinuous indicator of a half-line, and to the zero potential,
where the limit equation is the heat equation. A corollary checks that the limit has total mass one.
-/

open MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ENNReal ContDiff

open MathlibExt.Probability.Diffusion.JKOScheme
open MathlibExt.Probability.Diffusion.JKOSchemeWanted

namespace MathlibExtTest.MeasureTheory.JKOScheme

/-- The uniform law on the unit interval. -/
private noncomputable def unif : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Set.Icc 0 1), ⟨by simp⟩⟩

private theorem coe_unif : (unif : Measure ℝ) = volume.restrict (Set.Icc 0 1) := rfl

private theorem lintegral_sq_unif : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(unif : Measure ℝ) ≤ 1 := by
  rw [coe_unif]
  calc _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, 1 := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hx.1, hx.2])
    _ = 1 := by simp

private theorem isAdmissible_unif : IsAdmissible unif := by
  refine ⟨Measure.restrict_le_self.absolutelyContinuous, ?_⟩
  refine (lintegral_congr fun x => ?_).trans_lt (lintegral_sq_unif.trans_lt ENNReal.one_lt_top)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

private theorem negEntropy_unif : negEntropy (unif : Measure ℝ) = 0 := by
  have h : ∀ᵐ x : ℝ, ((unif : Measure ℝ).rnDeriv volume x).toReal *
      Real.log ((unif : Measure ℝ).rnDeriv volume x).toReal = 0 := by
    rw [coe_unif]
    filter_upwards [Measure.rnDeriv_restrict_self (volume : Measure ℝ)
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))] with x hx
    rw [hx]
    by_cases h : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [h]
  have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (((unif : Measure ℝ).rnDeriv volume x).toReal *
      Real.log ((unif : Measure ℝ).rnDeriv volume x).toReal) = 0 :=
    (lintegral_congr_ae (h.mono fun x hx => by simp only [hx, ENNReal.ofReal_zero])).trans
      lintegral_zero
  have h2 : ∫⁻ x : ℝ, ENNReal.ofReal (-(((unif : Measure ℝ).rnDeriv volume x).toReal *
      Real.log ((unif : Measure ℝ).rnDeriv volume x).toReal)) = 0 :=
    (lintegral_congr_ae (h.mono fun x hx => by
      simp only [hx, neg_zero, ENNReal.ofReal_zero])).trans lintegral_zero
  rw [negEntropy, h1, h2]
  simp

private theorem freeEnergy_unif_ne_top (β : ℝ) :
    freeEnergy (fun x : ℝ => x ^ 2) β (unif : Measure ℝ) ≠ ⊤ := by
  rw [freeEnergy, negEntropy_unif, mul_zero, add_zero, potentialEnergy, ne_eq,
    EReal.coe_ennreal_eq_top_iff]
  exact (lintegral_sq_unif.trans_lt ENNReal.one_lt_top).ne

private theorem norm_fderiv_sq_le (x : ℝ) :
    ‖fderiv ℝ (fun y : ℝ => y ^ 2) x‖ ≤ 1 * (x ^ 2 + 1) := by
  rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, abs_le]
  have h : deriv (fun y : ℝ => y ^ 2) x = 2 * x := by simp
  rw [h]
  constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

/-- The uniform law in a quadratic potential at inverse temperature two: the masses of all
half-lines converge along the scheme. -/
example : ∃ ρ : ℝ → ℝ → ℝ,
    ContDiffOn ℝ ∞ (Function.uncurry ρ) (Set.Ioi 0 ×ˢ Set.univ) ∧
    (∀ t > 0, ∀ x, deriv (fun s => ρ s x) t =
      inner ℝ (gradient (ρ t) x) (gradient (fun y : ℝ => y ^ 2) x) +
        ρ t x * Δ (fun y : ℝ => y ^ 2) x + 2⁻¹ * Δ (ρ t) x) ∧
    ∀ ρh : ℝ → ℕ → ProbabilityMeasure ℝ, (∀ h > 0, ρh h 0 = unif) →
      (∀ h > 0, IsJKOSequence (fun x => x ^ 2) 2 h (ρh h)) → ∀ t > 0, ∀ a : ℝ,
        Tendsto (fun h => (ρh h ⌊t / h⌋₊ : Measure ℝ).real (Set.Ioi a)) (𝓝[>] 0)
          (𝓝 (∫ x in Set.Ioi a, ρ t x)) := by
  obtain ⟨ρ, h1, h2, -, -, h5⟩ := tendsto_jko_fokkerPlanck (E := ℝ) (Ψ := fun x => x ^ 2)
    (contDiff_id.pow 2) (fun x => sq_nonneg x) ⟨1, norm_fderiv_sq_le⟩ (β := 2) two_pos unif
    isAdmissible_unif (freeEnergy_unif_ne_top 2)
  refine ⟨ρ, h1, h2, fun ρh h0 hs t ht a => ?_⟩
  have h := h5 ρh h0 hs t ht ((Set.Ioi a).indicator fun _ => 1)
    (measurable_const.indicator measurableSet_Ioi) ⟨1, fun x => by
      by_cases hx : x ∈ Set.Ioi a <;> simp [hx]⟩
  have e1 : ∀ μ : ProbabilityMeasure ℝ, ∫ x, (Set.Ioi a).indicator (fun _ => (1 : ℝ)) x
      ∂(μ : Measure ℝ) = (μ : Measure ℝ).real (Set.Ioi a) := fun μ => by
    rw [integral_indicator measurableSet_Ioi]
    simp
  have e2 : ∫ x, (Set.Ioi a).indicator (fun _ => (1 : ℝ)) x * ρ t x = ∫ x in Set.Ioi a, ρ t x := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioi a <;> simp [hx]
  simpa only [e1, e2] using h

/-- With zero potential the limit solves the heat equation `∂ₜρ = β⁻¹ Δρ`, in every dimension. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {β : ℝ} (hβ : 0 < β) (ρ₀ : ProbabilityMeasure E)
    (hρ₀ : IsAdmissible ρ₀) (hF : freeEnergy (fun _ : E => 0) β (ρ₀ : Measure E) ≠ ⊤) :
    ∃ ρ : ℝ → E → ℝ, (∀ t > 0, ∀ x, deriv (fun s => ρ s x) t = β⁻¹ * Δ (ρ t) x) ∧
      Tendsto (fun t => ∫⁻ x, ‖ρ t x - ((ρ₀ : Measure E).rnDeriv volume x).toReal‖ₑ)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ, -, h2, h3, -⟩ := tendsto_jko_fokkerPlanck (E := E) (Ψ := fun _ => 0) contDiff_const
    (fun _ => le_rfl) ⟨0, fun x => by simp⟩ hβ ρ₀ hρ₀ hF
  refine ⟨ρ, fun t ht x => ?_, h3⟩
  rw [h2 t ht x]
  have e : Δ (fun _ : E => (0 : ℝ)) x = 0 := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp
  rw [e]
  simp [gradient]

/-- The limit of a scheme started at an admissible law of finite free energy has total mass one at
every positive time. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨ0 : ∀ x, 0 ≤ Ψ x)
    (hΨgrad : ∃ C : ℝ, ∀ x, ‖fderiv ℝ Ψ x‖ ≤ C * (Ψ x + 1)) {β : ℝ} (hβ : 0 < β)
    (ρ₀ : ProbabilityMeasure E) (hρ₀ : IsAdmissible ρ₀)
    (hF : freeEnergy Ψ β (ρ₀ : Measure E) ≠ ⊤) (ρh : ℝ → ℕ → ProbabilityMeasure E)
    (h0 : ∀ h > 0, ρh h 0 = ρ₀) (hs : ∀ h > 0, IsJKOSequence Ψ β h (ρh h)) :
    ∃ ρ : ℝ → E → ℝ, ContDiffOn ℝ ∞ (Function.uncurry ρ) (Set.Ioi 0 ×ˢ Set.univ) ∧
      ∀ t > 0, ∫ x, ρ t x = 1 := by
  obtain ⟨ρ, h1, -, -, -, h5⟩ := tendsto_jko_fokkerPlanck hΨ hΨ0 hΨgrad hβ ρ₀ hρ₀ hF
  refine ⟨ρ, h1, fun t ht => ?_⟩
  have h := h5 ρh h0 hs t ht (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end MathlibExtTest.MeasureTheory.JKOScheme
