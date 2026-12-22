/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Mean generation interval contraction

This module proves `mean_generationInterval_le_mean_contactInterval` in the namespace
`WantedExt.Biology.GenerationIntervalContractionWanted`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure
open scoped ENNReal

namespace WantedExt.Biology.GenerationIntervalContractionWanted

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma selected_integral (μ : Measure Ω) (X : Ω → ℝ) (A B : Set Ω)
    (S : ℝ → ℝ) (hX : Measurable X) (hS : Measurable S)
    (hSnonneg : ∀ x, 0 ≤ S x)
    (hselection : Measure.map X (μ.restrict B) =
      (Measure.map X (μ.restrict A)).withDensity (fun x => ENNReal.ofReal (S x)))
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ ω, f (X ω) ∂μ.restrict B) = ∫ ω, S (X ω) * f (X ω) ∂μ.restrict A := by
  rw [← integral_map_of_stronglyMeasurable hX hf.stronglyMeasurable, hselection,
    integral_withDensity_eq_integral_toReal_smul hS.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hSnonneg _), smul_eq_mul]
  exact integral_map_of_stronglyMeasurable hX (hS.mul hf).stronglyMeasurable

private lemma weighted_mean_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (S : ℝ → ℝ) (hX : Integrable X P)
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hS : Measurable S) (hXm : Measurable X)
    (hrange : ∀ x, 0 ≤ S x ∧ S x ≤ 1) (hanti : AntitoneOn S (Set.Ioi 0)) :
    (∫ ω, X ω * S (X ω) ∂P) ≤ (∫ ω, X ω ∂P) * ∫ ω, S (X ω) ∂P := by
  let m := ∫ ω, X ω ∂P
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ X ω := hpos.mono fun _ h => h.le
  have hm : 0 < m := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) ?_
    intro heq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hX).mp heq.symm
    have : ∀ᵐ ω ∂P, False := by
      filter_upwards [hpos, hz] with ω hp hz
      exact (ne_of_gt hp) hz
    have hzero : P = 0 := by simpa using this
    have hmass := measure_univ (μ := P)
    rw [hzero] at hmass
    simp at hmass
  have hbound : ∀ᵐ ω ∂P, ‖S (X ω)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hrange _).1]
      exact (hrange _).2
  have hSi : Integrable (fun ω => S (X ω)) P :=
    Integrable.of_bound (hS.comp hXm).aestronglyMeasurable 1 hbound
  have hmul : Integrable (fun ω => X ω * S (X ω)) P :=
    hX.mul_bdd (hS.comp hXm).aestronglyMeasurable hbound
  have hpoint : ∀ᵐ ω ∂P, X ω * S (X ω) - m * S (X ω) ≤
      S m * (X ω - m) := by
    filter_upwards [hpos] with ω hp
    have hprod : (X ω - m) * (S (X ω) - S m) ≤ 0 := by
      rcases le_total (X ω) m with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
          (sub_nonneg.mpr (hanti hp hm h))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
          (sub_nonpos.mpr (hanti hm hp h))
    nlinarith
  have hi := integral_mono_ae (hmul.sub (hSi.const_mul m))
    ((hX.sub (integrable_const m)).const_mul (S m)) hpoint
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hmul (hSi.const_mul m), integral_const_mul, integral_const_mul,
    integral_sub hX (integrable_const m)] at hi
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
  change (∫ ω, X ω * S (X ω) ∂P) - m * (∫ ω, S (X ω) ∂P) ≤ S m * (m - m) at hi
  change (∫ ω, X ω * S (X ω) ∂P) ≤ m * ∫ ω, S (X ω) ∂P
  nlinarith [hi]

end Helpers

/-- **Mean generation interval contraction under competing infectious contacts.**
For a fixed ordered pair in the general stochastic SIR model, `τ` is the positive
infectious-contact interval, with `∞` denoting no contact, and `transmission` is the event
that the first individual infects the second. On this event the generation interval `G`
equals `τ`. The function `S x` is the probability of escaping all competing contacts,
including importations, between the first individual's infection and time `x` later.

The source's escape-weighting mechanism is expressed by `hselection`: the unnormalized
contact-interval law on actual transmissions is the finite-contact law weighted by `S`.
This identity is required after marginalizing the random recovery period. Measurability,
positive conditioning probabilities and integrability make both conditional means finite.
Finite recovery almost surely alone does not imply integrability.

The observed mean is at most the intrinsic mean. Equality holds if the finite contact
interval is almost surely constant or there is no competition (`S = 1` almost surely on
finite contacts). Constancy only within recovery strata does not imply unconditional
equality, since transmission can change the distribution of recovery periods.

Global prevalence and rapid transmission within contact clusters supply global and local
competition, respectively. The source's discussion of fastest contraction and the effect
on estimates using a fixed generation or serial interval distribution is qualitative.
Generation laws can be used with
`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber`; no ordering of those
reproduction-number estimates follows from a mean comparison alone.

Source: E. Kenah, M. Lipsitch and J. M. Robins, "Generation interval contraction and epidemic
data analysis" (2007), Sections 2–3, Lemma 1,
https://doi.org/10.48550/arXiv.0706.2024. -/
public theorem mean_generationInterval_le_mean_contactInterval
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Ω → ℝ≥0∞) (G : Ω → ℝ) (transmission : Set Ω) (S : ℝ → ℝ)
    (hτ : Measurable τ) (hτpos : ∀ᵐ ω ∂μ, 0 < τ ω)
    (htransmission : MeasurableSet transmission)
    (hfinite : transmission ⊆ {ω | τ ω < ∞})
    (hcfinite : 0 < μ {ω | τ ω < ∞}) (hctransmission : 0 < μ transmission)
    (hG : ∀ᵐ ω ∂μ.restrict transmission, G ω = (τ ω).toReal)
    (hS : Measurable S) (hSrange : ∀ x, 0 ≤ S x ∧ S x ≤ 1)
    (hSanti : AntitoneOn S (Set.Ioi 0))
    (hselection :
      Measure.map (fun ω => (τ ω).toReal) (μ.restrict transmission) =
        (Measure.map (fun ω => (τ ω).toReal) (μ.restrict {ω | τ ω < ∞})).withDensity
          (fun x => ENNReal.ofReal (S x)))
    (hcontactMean : Integrable (fun ω => (τ ω).toReal) μ[|{ω | τ ω < ∞}])
    (hgenerationMean : Integrable G μ[|transmission]) :
    (∫ ω, G ω ∂μ[|transmission]) ≤ ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}] ∧
      ((∃ c : ℝ, ∀ᵐ ω ∂μ[|{ω | τ ω < ∞}], (τ ω).toReal = c) →
        (∫ ω, G ω ∂μ[|transmission]) = ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}]) ∧
      ((∀ᵐ ω ∂μ[|{ω | τ ω < ∞}], S (τ ω).toReal = 1) →
        (∫ ω, G ω ∂μ[|transmission]) = ∫ ω, (τ ω).toReal ∂μ[|{ω | τ ω < ∞}])
    := by
  let A := {ω | τ ω < ∞}
  let X := fun ω => (τ ω).toReal
  let P := μ[|A]
  let Q := μ[|transmission]
  have hA : MeasurableSet A := hτ measurableSet_Iio
  have hX : Measurable X := hτ.ennreal_toReal
  have : IsProbabilityMeasure P := cond_isProbabilityMeasure hcfinite.ne'
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hctransmission.ne'
  have hpc : 0 < (μ A).toReal := ENNReal.toReal_pos hcfinite.ne' (measure_ne_top μ A)
  have hqc : 0 < (μ transmission).toReal :=
    ENNReal.toReal_pos hctransmission.ne' (measure_ne_top μ transmission)
  have hGQ : G =ᵐ[Q] X := ae_smul_measure hG _
  have hpos : ∀ᵐ ω ∂P, 0 < X ω := by
    have hp : ∀ᵐ ω ∂P, 0 < τ ω := cond_absolutelyContinuous.ae_le hτpos
    filter_upwards [hp, ae_cond_mem hA] with ω hp hf
    exact ENNReal.toReal_pos hp.ne' hf.ne
  have hXQ : Integrable X Q := hgenerationMean.congr hGQ
  have hraw := selected_integral μ X A transmission S hX hS
    (fun x => (hSrange x).1) hselection
  have hmass : (μ transmission).toReal = ∫ ω, S (X ω) ∂μ.restrict A := by
    simpa [integral_const, Measure.restrict_apply, measureReal_def] using
      hraw (fun _ => 1) measurable_const
  have hmoment : (∫ ω, G ω ∂Q) =
      (μ transmission).toReal⁻¹ * ∫ ω, X ω * S (X ω) ∂μ.restrict A := by
    have hGX : (∫ ω, G ω ∂Q) = ∫ ω, X ω ∂Q := by
      have hz : (∫ ω, G ω - X ω ∂Q) = 0 :=
        integral_eq_zero_of_ae (hGQ.mono fun _ h => sub_eq_zero.mpr h)
      rw [integral_sub hgenerationMean hXQ] at hz
      exact sub_eq_zero.mp hz
    rw [hGX]
    change (∫ ω, X ω ∂(μ transmission)⁻¹ • μ.restrict transmission) = _
    have hxraw : (∫ ω, X ω ∂μ.restrict transmission) =
        ∫ ω, S (X ω) * X ω ∂μ.restrict A := hraw id measurable_id
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, hxraw]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => mul_comm (S (X ω)) (X ω)
  have hnorm : ∀ f : Ω → ℝ, (∫ ω, f ω ∂P) =
      (μ A).toReal⁻¹ * ∫ ω, f ω ∂μ.restrict A := by
    intro f
    exact (integral_smul_measure f _).trans (by rw [ENNReal.toReal_inv, smul_eq_mul])
  have hb : (∫ ω, S (X ω) ∂P) = (μ A).toReal⁻¹ * (μ transmission).toReal := by
    rw [hnorm, ← hmass]
  have hbpos : 0 < ∫ ω, S (X ω) ∂P := by
    rw [hb]
    positivity
  have hweighted : (∫ ω, G ω ∂Q) * (∫ ω, S (X ω) ∂P) =
      ∫ ω, X ω * S (X ω) ∂P := by
    rw [hmoment, hb, hnorm]
    field_simp
  have hle := weighted_mean_le P X S hcontactMean hpos hS hX hSrange hSanti
  refine ⟨?_, ?_, ?_⟩
  · change (∫ ω, G ω ∂Q) ≤ ∫ ω, X ω ∂P
    exact (mul_le_mul_iff_left₀ hbpos).mp (by rw [hweighted]; exact hle)
  · rintro ⟨c, hc⟩
    have hcraw : X =ᵐ[μ.restrict A] fun _ => c :=
      (ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top μ A))).mp hc
    have hcQ : X =ᵐ[Q] fun _ => c := ae_smul_measure
      ((ae_restrict_iff' htransmission).mpr (by
        have hcμ := (ae_restrict_iff' hA).mp hcraw
        filter_upwards [hcμ] with ω hω hmem
        exact hω (hfinite hmem))) _
    calc (∫ ω, G ω ∂Q) = c := by
           rw [integral_congr_ae (hGQ.trans hcQ), integral_const]
           simp
         _ = ∫ ω, X ω ∂P := by rw [integral_congr_ae hc, integral_const]; simp
  · intro hnone
    have hb1 : (∫ ω, S (X ω) ∂P) = 1 := by
      rw [integral_congr_ae hnone, integral_const]
      simp
    have heq : (∫ ω, X ω * S (X ω) ∂P) = ∫ ω, X ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hnone] with ω hω
      rw [show S (X ω) = 1 from hω, mul_one]
    change (∫ ω, G ω ∂Q) = ∫ ω, X ω ∂P
    simpa only [hb1, mul_one, heq] using hweighted

end WantedExt.Biology.GenerationIntervalContractionWanted
