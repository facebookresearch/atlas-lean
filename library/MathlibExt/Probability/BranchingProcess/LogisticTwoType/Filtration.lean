/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Identification
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Testing martingales on finite observations

Under a probability measure, use the natural filtration of a real process with strongly
measurable evaluations. Test increments of an integrable, strongly adapted real process
against continuous functions of finite past vectors. Equality against these multipliers identifies
the images of its positive and negative densities on all finite projections. Uniqueness of
projective limits identifies their laws on the whole past.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integral_positive_density {D H : Ω → ℝ} (hd : Integrable D P) :
    (∫ ω, H ω ∂P.withDensity (fun ω => ENNReal.ofReal (D ω))) =
      ∫ ω, H ω * max (D ω) 0 ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  rcases le_total 0 (D ω) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_left h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_right h]

private lemma weighted_projective {T : Type} {Y : Ω → T → ℝ} (hy : Measurable Y)
    {D : Ω → ℝ} (hd : Integrable D P)
    (h : ∀ (I : Finset T) (G : (I → ℝ) → ℝ), Continuous G →
      (∫ ω, G (I.restrict (Y ω)) * D ω ∂P) = 0) :
    (P.withDensity (fun ω => ENNReal.ofReal (D ω))).map Y =
      (P.withDensity (fun ω => ENNReal.ofReal (-D ω))).map Y := by
  let μ := P.withDensity (fun ω => ENNReal.ofReal (D ω))
  let ν := P.withDensity (fun ω => ENNReal.ofReal (-D ω))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hd.hasFiniteIntegral
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hd.neg.hasFiniteIntegral
  refine IsProjectiveLimit.unique (α := fun _ : T => ℝ)
    (P := fun I => (ν.map Y).map I.restrict) ?_ (fun _ => rfl)
  intro I
  change (μ.map Y).map I.restrict = (ν.map Y).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) hy,
    Measure.map_map (Finset.measurable_restrict I) hy]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
  have hr := (Finset.measurable_restrict I).comp hy
  rw [integral_map hr.aemeasurable G.continuous.aestronglyMeasurable,
    integral_map hr.aemeasurable G.continuous.aestronglyMeasurable]
  let H ω := G (I.restrict (Y ω))
  have hm : Measurable H := G.continuous.measurable.comp hr
  have hb : ∀ᵐ ω ∂P, ‖H ω‖ ≤ ‖G‖ := .of_forall fun ω => G.norm_coe_le_norm _
  change (∫ ω, H ω ∂μ) = ∫ ω, H ω ∂ν
  rw [integral_positive_density hd, integral_positive_density (D := fun ω => -D ω) hd.neg,
    ← sub_eq_zero, ← integral_sub (hd.pos_part.bdd_mul hm.aestronglyMeasurable hb)
      ((show Integrable (fun ω => -D ω) P from hd.neg).pos_part.bdd_mul hm.aestronglyMeasurable hb)]
  refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) (h I G G.continuous)
  change H ω * max (D ω) 0 - H ω * max (-D ω) 0 = H ω * D ω
  rw [← mul_sub]
  congr 1
  rcases le_total 0 (D ω) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

variable {W M : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}

private lemma natural_integral_zero (hm : ∀ t, StronglyMeasurable (W t))
    {D : Ω → ℝ} (hd : Integrable D P)
    (h : ∀ {ι : Type} [Finite ι] (r : ι → ℝ≥0) (G : (ι → ℝ) → ℝ),
      (∀ i, r i ≤ s) → Continuous G → (∫ ω, G (fun i => W (r i) ω) * D ω ∂P) = 0)
    {A : Set Ω} (ha : MeasurableSet[Filtration.natural W hm s] A) :
    ∫ ω in A, D ω ∂P = 0 := by
  let Y (ω : Ω) (u : Set.Iic s) := W u ω
  have hy : Measurable Y := measurable_pi_iff.mpr fun _ => (hm _).measurable
  have he := weighted_projective hy hd (fun I G => h (fun i : I => i.val.val) G
    (fun i => i.val.property))
  rw [Filtration.natural_eq_comap] at ha
  obtain ⟨B, hb, rfl⟩ := ha
  have he' := congrArg (fun μ : Measure (Set.Iic s → ℝ) => μ B) he
  rw [Measure.map_apply hy hb, Measure.map_apply hy hb, withDensity_apply _ (hy hb),
    withDensity_apply _ (hy hb)] at he'
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hd.integrableOn, sub_eq_zero]
  exact congrArg ENNReal.toReal he'

variable [IsProbabilityMeasure P]

/-- For a real process adapted to the natural filtration of a real process `W` with
strongly measurable time sections, under a probability measure, integrability at each
time and orthogonality of every forward increment to continuous functions of finitely
many past values of `W` imply the martingale property. -/
lemma martingale_of_observations (hm : ∀ t, StronglyMeasurable (W t))
    (ha : StronglyAdapted (Filtration.natural W hm) M) (hi : ∀ t, Integrable (M t) P)
    (h : ∀ {s t : ℝ≥0}, s ≤ t → ∀ {ι : Type} [Finite ι] (r : ι → ℝ≥0) (G : (ι → ℝ) → ℝ),
      (∀ i, r i ≤ s) → Continuous G → (∫ ω, G (fun i => W (r i) ω) *
        (M t ω - M s ω) ∂P) = 0) :
    Martingale M (Filtration.natural W hm) P := by
  refine ⟨ha, fun s t hst => EventuallyEq.symm ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq ((Filtration.natural W hm).le s)
    (hi t) (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable
  intro A hA _
  have he := natural_integral_zero hm ((hi t).sub (hi s)) (h hst) hA
  rw [integral_sub' (hi t).integrableOn (hi s).integrableOn, sub_eq_zero] at he
  exact he.symm

end

end MathlibExt.Probability.LogisticBranching
