/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.Defs
public import MathlibExt.Probability.ItoIntegralProperties
public import MathlibExt.Probability.ItoDensity

/-!
# Integrands of finite energy and their Itô integrals

* `isProgressive_of_continuous`, `adapted_comp`, `energy_ne_top_of_bounded`: for a finite measure, a
  bounded continuous function of a continuous adapted process is a progressive integrand of finite
  energy.
* `tendsto_energy_sub_of_dominated`: dominated convergence of integrands in `L²(P ⊗ du)`, for bounds
  that hold almost surely. (The private lemma `tendsto_integrandDist_of_dominated` of
  `MathlibExt.Probability.ItoDensity` is similar, but asks for a bound at every `ω`.)
* `itoIntegral_ae_eq_of_ae`: for a pre-Brownian motion adapted to `F` with increments independent of
  the past, the Itô integrals of progressive integrands of finite energy that agree for almost every
  `ω` at all times in `(0, t]` agree almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ}

/-- A continuous adapted process is progressive. -/
theorem isProgressive_of_continuous {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) : IsProgressive F X :=
  (hX.stronglyAdapted.isStronglyProgressive_of_continuous hc).isProgressive

/-- A continuous function of an adapted process is adapted. -/
theorem adapted_comp {X : ℝ≥0 → Ω → ℝ} (hX : Adapted F X) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Adapted F fun u ω ↦ φ (X u ω) :=
  fun u ↦ hφ.measurable.comp (hX u)

/-- For a finite measure, a bounded process has finite energy `E ∫_0^t X_u² du`. -/
theorem energy_ne_top_of_bounded [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hXC : ∀ u ω, |X u ω| ≤ C) (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖X u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞ := by
  have hb : ∀ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖X u.toNNReal ω‖ₑ ^ 2) ≤
      ENNReal.ofReal (C ^ 2) * ENNReal.ofReal t := by
    intro ω
    calc _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (C ^ 2) := by
          refine lintegral_mono fun u ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by
            have h := hXC u.toNNReal ω
            nlinarith [abs_nonneg (X u.toNNReal ω)])
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (C ^ 2) * ENNReal.ofReal t ∂P) ?_
    (lintegral_mono hb)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (measure_ne_top P _)

/-- **Dominated convergence of integrands.** For a finite measure, let `H` be jointly measurable
with finite energy on `(0, t]`, and let `L ≥ 0`. Jointly measurable integrands that almost surely
are bounded by `L (1 + |H|)` and converge to `H` at each time in `(0, t]` converge to `H` in
`L²(P ⊗ du)` on `(0, t] × Ω`. -/
theorem tendsto_energy_sub_of_dominated [IsFiniteMeasure P] {Y : ℕ → ℝ≥0 → Ω → ℝ}
    {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hY : ∀ n, Measurable fun p : ℝ × Ω ↦ Y n p.1.toNNReal p.2)
    (hH : Measurable fun p : ℝ × Ω ↦ H p.1.toNNReal p.2) {L : ℝ} (hL : 0 ≤ L)
    (hbd : ∀ᵐ ω ∂P, ∀ n u, |Y n u ω| ≤ L * (1 + |H u ω|))
    (hHE : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hlim : ∀ᵐ ω ∂P, ∀ u ∈ Set.Ioc 0 t, Tendsto (fun n ↦ Y n u ω) atTop (𝓝 (H u ω))) :
    Tendsto (fun n ↦ ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t,
      ‖Y n u.toNNReal ω - H u.toNNReal ω‖ₑ ^ 2) ∂P) atTop (𝓝 0) := by
  set ν := volume.restrict (Set.Ioc (0 : ℝ) t) with hν
  have hνfin : ν Set.univ ≠ ∞ := by
    rw [hν, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hm (n : ℕ) : Measurable fun p : Ω × ℝ ↦
      ‖Y n p.2.toNNReal p.1 - H p.2.toNNReal p.1‖ₑ ^ 2 :=
    (((hY n).sub hH).comp measurable_swap).eNorm.pow_const 2
  have hHm : Measurable fun p : Ω × ℝ ↦ ‖H p.2.toNNReal p.1‖ₑ ^ 2 :=
    (hH.comp measurable_swap).eNorm.pow_const 2
  have hprod (n : ℕ) : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t,
      ‖Y n u.toNNReal ω - H u.toNNReal ω‖ₑ ^ 2) ∂P =
      ∫⁻ p, ‖Y n p.2.toNNReal p.1 - H p.2.toNNReal p.1‖ₑ ^ 2 ∂P.prod ν :=
    (lintegral_prod _ (hm n).aemeasurable).symm
  have hHprod : ∫⁻ p, ‖H p.2.toNNReal p.1‖ₑ ^ 2 ∂P.prod ν ≠ ∞ := by
    rw [lintegral_prod _ hHm.aemeasurable]
    exact hHE
  refine Tendsto.congr (fun n ↦ (hprod n).symm) ?_
  have h := tendsto_lintegral_of_dominated_convergence (μ := P.prod ν)
    (F := fun n p ↦ ‖Y n p.2.toNNReal p.1 - H p.2.toNNReal p.1‖ₑ ^ 2) (f := fun _ ↦ 0)
    (fun p ↦ ENNReal.ofReal (2 * L ^ 2) +
      ENNReal.ofReal (2 * (L + 1) ^ 2) * ‖H p.2.toNNReal p.1‖ₑ ^ 2)
    hm
    (fun n ↦ by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbd] with p hp
      have h1 := hp n p.2.toNNReal
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : |Y n p.2.toNNReal p.1 - H p.2.toNNReal p.1| ≤
          L + (L + 1) * |H p.2.toNNReal p.1| :=
        (abs_sub _ _).trans (by linarith)
      calc |Y n p.2.toNNReal p.1 - H p.2.toNNReal p.1| ^ 2
          ≤ (L + (L + 1) * |H p.2.toNNReal p.1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ ≤ _ := by nlinarith [sq_nonneg (L - (L + 1) * |H p.2.toNNReal p.1|)])
    (by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hHm]
      refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHprod⟩
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top P _) hνfin)
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hlim,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hu
      have h1 := (hp p.2.toNNReal ⟨Real.toNNReal_pos.2 hu.1,
        Real.toNNReal_le_iff_le_coe.2 hu.2⟩).sub_const (H p.2.toNNReal p.1)
      rw [sub_self] at h1
      have h2 := (((ENNReal.continuous_pow 2).comp continuous_eNorm).tendsto (0 : ℝ)).comp h1
      simpa only [Function.comp_def, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using h2)
  simpa only [lintegral_zero] using h

/-- **Itô integrals of almost surely equal integrands.** Let `B` be a pre-Brownian motion adapted to
`F` with `B t - B s` independent of `F s` for `s ≤ t`. For progressive integrands of finite energy
on `(0, t]` that agree for almost every `ω` at all times in `(0, t]`, the Itô integrals with respect
to `B` at time `t` agree almost surely. -/
theorem itoIntegral_ae_eq_of_ae (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    {H₁ H₂ : ℝ≥0 → Ω → ℝ} (hH₁ : IsProgressive F H₁) (hH₂ : IsProgressive F H₂) (t : ℝ≥0)
    (hH₁2 : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H₁ u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (hH₂2 : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H₂ u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞)
    (heq : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ∈ Set.Ioc 0 t → H₁ u ω = H₂ u ω) :
    itoIntegral P F B H₁ t =ᵐ[P] itoIntegral P F B H₂ t := by
  have h := (itoIntegral_isometry_sub_of_isPreBrownianReal hB hBF hInd hH₁ hH₂ t hH₁2 hH₂2).2
  have h0 : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H₁ u.toNNReal ω - H₂ u.toNNReal ω‖ₑ ^ 2) ∂P =
      0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [heq] with ω hω
    have hz : ∀ u ∈ Set.Ioc (0 : ℝ) t,
        ‖H₁ u.toNNReal ω - H₂ u.toNNReal ω‖ₑ ^ 2 = 0 := fun u hu ↦ by
      rw [hω u.toNNReal ⟨Real.toNNReal_pos.2 hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩,
        sub_self]
      simp
    rw [setLIntegral_congr_fun measurableSet_Ioc hz]
    simp
  rw [h0] at h
  have hm : AEMeasurable (fun ω ↦ ‖itoIntegral P F B H₁ t ω - itoIntegral P F B H₂ t ω‖ₑ ^ 2)
      P :=
    ((itoIntegral_isometry_sub_of_isPreBrownianReal hB hBF hInd hH₁ hH₂ t hH₁2 hH₂2).1
      ).aestronglyMeasurable.aemeasurable.eNorm.pow_const 2
  have hz := (lintegral_eq_zero_iff' hm).1 h
  filter_upwards [hz] with ω hω
  simp only [Pi.zero_apply, pow_eq_zero_iff (two_ne_zero), eNorm_eq_zero, sub_eq_zero] at hω
  exact hω

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
