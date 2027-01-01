/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.RootMarks
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Discounted mark integrals

Translate observation time by the age of a single mark. This introduces
a discount in addition to the lifetime tail. The transforms of the mark
ages then form a geometric series.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν r v : ℝ} {u : PMF ℕ}

private lemma translate_discount (hv : 0 ≤ v) (a r : ℝ) (f : ℝ → ℝ) :
    (∫ t in Set.Ioi 0, exp (-(r * t)) *
      (if v ≤ t then exp (-(a * v)) * f (t - v) else 0)) =
      exp (-((r + a) * v)) * ∫ t in Set.Ioi 0, exp (-(r * t)) * f t := by
  have h (t : ℝ) : exp (-(r * t)) * (if v ≤ t then exp (-(a * v)) * f (t - v) else 0) =
      (Set.Ici v).indicator (fun t ↦ exp (-(r * t)) * (exp (-(a * v)) * f (t - v))) t := by
    simp [Set.indicator, mul_ite]
  simp_rw [h]
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_indicator measurableSet_Ici,
    Set.Ici_inter_Ici, max_eq_right hv, integral_Ici_eq_integral_Ioi, integral_shift_tail,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  rw [add_sub_cancel_left, mul_add, add_mul, neg_add, neg_add, exp_add, exp_add]
  ring

private noncomputable def delayed (a ν : ℝ) (u : PMF ℕ) (H : ℕ → Prop)
    (n : ℕ) (t : ℝ) (v : ℕ → unitInterval) : ℝ :=
  if age ν v n ≤ t then exp (-(a * age ν v n)) * testProb a u H (t - age ν v n) else 0

private lemma delayed_mem (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ)
    (H : ℕ → Prop) (n : ℕ) (t : ℝ) (v : ℕ → unitInterval) :
    delayed a ν u H n t v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold delayed
  split
  · have h := testProb_mem a (t - age ν v n) u H
    have he : exp (-(a * age ν v n)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (age_nonneg hν v n)))
    exact ⟨mul_nonneg (exp_pos _).le h.1, (mul_le_of_le_one_right (exp_pos _).le h.2).trans he⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma measurable_delayed (a ν : ℝ) (u : PMF ℕ) (H : ℕ → Prop) (n : ℕ) :
    Measurable (Function.uncurry (delayed a ν u H n)) := by
  have hm : Measurable (fun x : ℝ × (ℕ → unitInterval) ↦ age ν x.2 n) :=
    (measurable_age ν n).comp measurable_snd
  exact Measurable.ite (measurableSet_le hm measurable_fst)
    ((measurable_const.mul hm).neg.exp.mul
      ((measurable_testProb a u H).comp (measurable_fst.sub hm))) measurable_const

private lemma delayed_integrable (ha : 0 < a) (hν : 0 < ν) (hr : 0 < r)
    (u : PMF ℕ) (H : ℕ → Prop) (n : ℕ) :
    Integrable (Function.uncurry (fun t v ↦ exp (-(r * t)) * delayed a ν u H n t v))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod markLaw) := by
  have hi : IntegrableOn (fun x ↦ exp (-(r * x))) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0
  refine (hi.comp_fst markLaw).mono'
    (Measurable.mul (by fun_prop) (measurable_delayed a ν u H n)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x ↦ ?_
  have h := delayed_mem ha hν u H n x.1 x.2
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _),
    abs_of_nonneg h.1]
  exact mul_le_of_le_one_right (exp_pos _).le h.2

/-- Discounting the mean contribution of mark `n` at any positive rate `r`
gives the discounted test probability times the mark-age transform at
`r + a`, for positive lifetime and mark rates and binary offspring. -/
public theorem discount_singleMark (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1) (hr : 0 < r)
    (H : ℕ → Prop) (n : ℕ) :
    (∫ t in Set.Ioi 0, exp (-(r * t)) * avg u (singleMark a ν H n) t) =
      (ν / (ν + (r + a))) ^ (n + 1) * ∫ t in Set.Ioi 0, exp (-(r * t)) * testProb a u H t := by
  have he (t : ℝ) : exp (-(r * t)) * avg u (singleMark a ν H n) t =
      ∫ v, exp (-(r * t)) * delayed a ν u H n t v ∂markLaw := by
    rw [integral_const_mul, avg_singleMark ha hν hu]
    rfl
  simp_rw [he]
  rw [integral_integral_swap (delayed_integrable ha hν hr u H n),
    ← laplace_age hν (add_pos hr ha).le, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun v ↦
    translate_discount (age_nonneg hν v n) a r (testProb a u H))

private lemma avg_markToll_series (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ)
    (H : ℕ → Prop) (t : ℝ) :
    HasSum (fun n ↦ avg u (singleMark a ν H n) t) (avg u (markToll a ν H) t) := by
  classical
  let B (n : ℕ) (ω : Noise) := if mutationAge ν ω [] n < lifetime a ω [] then (1 : ℝ) else 0
  have hi : Integrable (fun ω ↦ ∑' n, B n ω) (noiseLaw u) := by
    have he := ((capacity_bound ha hν u).2.integrable one_le_two).sub (integrable_const (1 : ℝ))
    simpa only [Pi.sub_def, capacity, add_sub_cancel_left] using he
  refine hasSum_integral_of_dominated_convergence (F := fun n ↦ singleMark a ν H n t) B
    (fun n ↦ Measurable.aestronglyMeasurable ?_) (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    ?_ hi ?_
  · have hm : Measurable (fun ω ↦ mutationAge ν ω [] n) :=
      (measurable_age ν n).comp (measurable_pi_apply ([] : Individual)).snd.snd
    unfold singleMark
    refine Measurable.ite ?_ (Measurable.of_discrete.comp
      ((measurable_popSize a).comp (measurable_const.prodMk measurable_id))) measurable_const
    simp only [Set.ofPred_and]
    exact (measurableSet_lt hm (by unfold lifetime; fun_prop)).inter
      (measurableSet_le hm measurable_const)
  · by_cases hl : mutationAge ν ω [] n < lifetime a ω []
    · simp only [singleMark, B, hl, true_and, ↓reduceIte]
      split
      · rw [Real.norm_eq_abs, abs_of_nonneg (test_mem _ _).1]
        exact (test_mem _ _).2
      · simp
    · simp [singleMark, B, hl]
  · filter_upwards [(capacity_bound ha hν u).1] with ω hw
    exact summable_of_ne_finset_zero (s := hw.toFinset) fun i hi ↦
      ite_eq_right (fun h ↦ hi ((Set.Finite.mem_toFinset _).mpr h))
  · filter_upwards [(capacity_bound ha hν u).1] with ω hw
    let S := {n | mutationAge ν ω [] n < lifetime a ω [] ∧ mutationAge ν ω [] n ≤ t}
    have hs : S.Finite := hw.subset fun _ h ↦ h.1
    have he : (∑ n ∈ hs.toFinset, singleMark a ν H n t ω) = markToll a ν H t ω := by
      trans ∑ _ ∈ hs.toFinset, test H (popSize a ω t)
      · exact Finset.sum_congr rfl fun _ h ↦ ite_eq_left ((Set.Finite.mem_toFinset _).mp h)
      · have hc : mutationCount a ν ω t [] = hs.toFinset.card := by
          simpa only [mutationCount, birthTime, zero_add, S] using Set.ncard_eq_toFinset_card S hs
        by_cases h : H (popSize a ω t) <;> simp [markToll, test, h, hc]
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦
      ite_eq_right (fun h ↦ hi ((Set.Finite.mem_toFinset _).mpr h))

private lemma transform_series (ha : 0 < a) (hν : 0 < ν) (hr : 0 < r) :
    HasSum (fun n : ℕ ↦ (ν / (ν + (r + a))) ^ (n + 1)) (ν / (r + a)) := by
  have h : ν / (ν + (r + a)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he := (hasSum_geometric_of_lt_one (by positivity) h).mul_right (ν / (ν + (r + a)))
  simp_rw [pow_succ]
  convert he using 1
  rw [show 1 - ν / (ν + (r + a)) = (r + a) / (ν + (r + a)) by field_simp; ring]
  field_simp

/-- With positive lifetime and mutation rates and binary offspring, the
discounted root mean for a test of clone size is the discounted population
test probability multiplied by `ν / (r + a)` for every discount `r > 0`. -/
public theorem discount_markToll (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (hr : 0 < r) (H : ℕ → Prop) :
    (∫ t in Set.Ioi 0, exp (-(r * t)) * avg u (markToll a ν H) t) =
      ν / (r + a) * ∫ t in Set.Ioi 0, exp (-(r * t)) * testProb a u H t := by
  let F (n : ℕ) (t : ℝ) := exp (-(r * t)) * avg u (singleMark a ν H n) t
  have he (n : ℕ) (t : ℝ) : F n t =
      ∫ v, exp (-(r * t)) * delayed a ν u H n t v ∂markLaw := by
    rw [integral_const_mul]
    unfold F
    rw [avg_singleMark ha hν hu]
    rfl
  have hi (n : ℕ) : IntegrableOn (F n) (Set.Ioi 0) := by
    rw [funext (he n)]
    exact (delayed_integrable ha hν hr u H n).integral_prod_left
  have hp (n : ℕ) (t : ℝ) : 0 ≤ F n t := by
    rw [he]
    exact integral_nonneg fun v ↦ mul_nonneg (exp_pos _).le (delayed_mem ha hν u H n t v).1
  have hs : HasSum (fun n ↦ ∫ t in Set.Ioi 0, F n t)
      (ν / (r + a) * ∫ t in Set.Ioi 0, exp (-(r * t)) * testProb a u H t) := by
    unfold F
    simp_rw [discount_singleMark ha hν hu hr]
    exact (transform_series ha hν hr).mul_right _
  have he' (t : ℝ) : exp (-(r * t)) * avg u (markToll a ν H) t = ∑' n, F n t :=
    ((avg_markToll_series ha hν u H t).mul_left _).tsum_eq.symm
  simp_rw [he']
  rw [← integral_tsum_of_summable_integral_norm hi, hs.tsum_eq]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp _ _)]
  exact hs.summable

/-- At positive growth the coefficient of the mark sum is the mutation rate
times the discounted size test probability, for positive lifetime and mutation
rates and binary offspring. -/
public theorem coefficient_markToll (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (hr : 0 < growthRate a u) (H : ℕ → Prop) :
    coefficient a u (markToll a ν H) =
      ν * ∫ t in Set.Ioi 0, exp (-(growthRate a u * t)) * testProb a u H t := by
  rw [coefficient, discount_markToll ha hν hu hr, ← mul_assoc, add_comm a,
    mul_div_cancel₀ _ (add_pos hr ha).ne']

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
