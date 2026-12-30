/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.GeneratingFunction
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Tactic

/-!
# One mark at the root

For positive rates, the root lifetime is independent of the entire sequence
of mutation ages. At any fixed nonnegative age, conditional on being alive,
the root's remaining lifetime has the original exponential law. Translating
the lifetime in the size formula leaves the child trees unchanged.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {a ν t v : ℝ} {u : PMF ℕ}

/-- Indicator of a test on the population size. -/
@[expose] public noncomputable def test (H : ℕ → Prop) : ℕ → ℝ :=
  {k | H k}.indicator (fun _ ↦ 1)

/-- A size test has values in `[0,1]`. -/
public lemma test_mem (H : ℕ → Prop) (k : ℕ) : test H k ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : H k <;> simp [test, h]

/-- Probability that the size at time `t` passes the test `H`. -/
@[expose] public noncomputable def testProb (a : ℝ) (u : PMF ℕ) (H : ℕ → Prop) (t : ℝ) : ℝ :=
  ∫ ω, test H (popSize a ω t) ∂noiseLaw u

/-- The test probability is measurable as a function of time. -/
public lemma measurable_testProb (a : ℝ) (u : PMF ℕ) (H : ℕ → Prop) :
    Measurable (testProb a u H) :=
  measurable_avg (X := fun t ω ↦ test H (popSize a ω t)) u
    (Measurable.of_discrete.comp (measurable_popSize a))

/-- The mean indicator is the probability under the given tree law. -/
public lemma testProb_eq (a t : ℝ) (u : PMF ℕ) (H : ℕ → Prop) :
    testProb a u H t = (noiseLaw u).real {ω | H (popSize a ω t)} := by
  have hm : Measurable (fun ω ↦ H (popSize a ω t)) :=
    Measurable.of_discrete.comp
      ((measurable_popSize a).comp (measurable_const.prodMk measurable_id))
  change (∫ ω, {ω | H (popSize a ω t)}.indicator (1 : Noise → ℝ) ω ∂noiseLaw u) = _
  exact integral_indicator_one hm.setOf

/-- Test probabilities are in `[0,1]`. -/
public lemma testProb_mem (a t : ℝ) (u : PMF ℕ) (H : ℕ → Prop) :
    testProb a u H t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [testProb_eq]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Translate a Lebesgue tail integral by its left endpoint using
`integral_add_left_eq_self`. -/
public lemma integral_shift_tail (f : ℝ → ℝ) (v : ℝ) :
    (∫ x in Set.Ioi v, f x) = ∫ x in Set.Ioi 0, f (v + x) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ v]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Set.indicator])

private lemma memoryless (ha : 0 < a) (hv : 0 ≤ v) (g : ℝ → ℝ) :
    (∫ l, (if v < l then g l else 0) ∂expMeasure a) =
      exp (-(a * v)) * ∫ l, g (v + l) ∂expMeasure a := by
  rw [integral_expMeasure_eq_setIntegral ha, integral_expMeasure_eq_setIntegral ha]
  have hi (l : ℝ) : a * exp (-(a * l)) * (if v < l then g l else 0) =
      (Set.Ioi v).indicator (fun l ↦ a * exp (-(a * l)) * g l) l := by
    simp [Set.indicator, mul_ite]
  simp_rw [hi]
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hv,
    integral_shift_tail, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun l ↦ ?_
  dsimp only
  rw [mul_add, neg_add, exp_add]
  ring

private noncomputable def branchLaw (u : PMF ℕ) := u.toMeasure.prod ((noiseLaw u).prod (noiseLaw u))

private instance (u : PMF ℕ) : IsProbabilityMeasure (branchLaw u) := by
  unfold branchLaw
  infer_instance

private noncomputable def atSplit (a t : ℝ) (H : ℕ → Prop) (l : ℝ) (w : ℕ × Noise × Noise) : ℝ :=
  test H (rootSize a t l w.1 w.2)

private lemma measurable_atSplit (a t : ℝ) (H : ℕ → Prop) :
    Measurable (Function.uncurry (atSplit a t H)) :=
  Measurable.of_discrete.comp ((measurable_rootSize a).comp
    (measurable_const.prodMk measurable_id))

private lemma split_mean (ha : 0 < a) (hu : u 0 + u 2 = 1) (ht : 0 ≤ t) (H : ℕ → Prop) :
    testProb a u H t = ∫ l, ∫ w, atSplit a t H l w ∂branchLaw u ∂expMeasure a := by
  let := isProbabilityMeasure_expMeasure ha
  have hi : Integrable (Function.uncurry (atSplit a t H)) ((expMeasure a).prod (branchLaw u)) :=
    (integrable_const (1 : ℝ)).mono' (measurable_atSplit ..).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.uncurry, atSplit]
        rw [Real.norm_eq_abs, abs_of_nonneg (test_mem _ _).1]
        exact (test_mem _ _).2)
  rw [integral_integral hi]
  refine Eq.trans ?_ ((measurePreserving_split ha u).hasLaw.integral_comp hi.aestronglyMeasurable)
  exact integral_congr_ae ((ae_good ha one_pos hu).mono fun _ hw ↦
    congrArg (test H) (popSize_split ha hw ht))

private lemma eligible_mean (ha : 0 < a) (hu : u 0 + u 2 = 1) (hv : 0 ≤ v)
    (t : ℝ) (H : ℕ → Prop) :
    (∫ x : ℝ × ℕ × Noise × Noise, (if v < x.1 ∧ v ≤ t then atSplit a t H x.1 x.2 else 0)
      ∂(expMeasure a).prod (branchLaw u)) =
      if v ≤ t then exp (-(a * v)) * testProb a u H (t - v) else 0 := by
  by_cases ht : v ≤ t
  · let := isProbabilityMeasure_expMeasure ha
    simp only [ht, and_true, ↓reduceIte]
    let g (l : ℝ) := ∫ w, atSplit a t H l w ∂branchLaw u
    trans ∫ l, (if v < l then g l else 0) ∂expMeasure a
    · have hi : Integrable (fun x : ℝ × ℕ × Noise × Noise ↦
          if v < x.1 then atSplit a t H x.1 x.2 else 0) ((expMeasure a).prod (branchLaw u)) := by
        refine (integrable_const (1 : ℝ)).mono' (Measurable.ite
          (measurableSet_lt measurable_const measurable_fst) (measurable_atSplit a t H)
          measurable_const).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        split
        · unfold atSplit
          rw [Real.norm_eq_abs, abs_of_nonneg (test_mem _ _).1]
          exact (test_mem _ _).2
        · simp
      rw [integral_prod _ hi]
      exact integral_congr_ae (Eventually.of_forall fun l ↦ by by_cases h : v < l <;> simp [h, g])
    rw [memoryless ha hv, split_mean ha hu (sub_nonneg.mpr ht)]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun l ↦ integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [atSplit, rootSize, sub_lt_iff_lt_add', sub_sub]
  · simp [ht]

/-- The contribution of one specified mark to the root count, testing the
size at observation and requiring the mark to be strictly before death. -/
@[expose] public noncomputable def singleMark (a ν : ℝ) (H : ℕ → Prop)
    (n : ℕ) (t : ℝ) (ω : Noise) : ℝ :=
  if mutationAge ν ω [] n < lifetime a ω [] ∧ mutationAge ν ω [] n ≤ t then
    test H (popSize a ω t) else 0

/-- The mean of one mark at any observation time for positive rates and binary
offspring, expressed by averaging over its age. Conditional on reaching that
age alive, the size test uses the original tree law over the remaining time. -/
public theorem avg_singleMark (ha : 0 < a) (hν : 0 < ν) (hu : u 0 + u 2 = 1)
    (H : ℕ → Prop) (n : ℕ) (t : ℝ) :
    avg u (singleMark a ν H n) t = ∫ v, (if age ν v n ≤ t then
      exp (-(a * age ν v n)) * testProb a u H (t - age ν v n) else 0) ∂markLaw := by
  let := isProbabilityMeasure_expMeasure ha
  let F (x : (ℕ → unitInterval) × ℝ × ℕ × Noise × Noise) :=
    if age ν x.1 n < x.2.1 ∧ age ν x.1 n ≤ t then atSplit a t H x.2.1 x.2.2 else 0
  have hm : Measurable F := by
    unfold F
    refine Measurable.ite ?_ ((measurable_atSplit a t H).comp measurable_snd) measurable_const
    simp only [Set.ofPred_and]
    exact (measurableSet_lt ((measurable_age ν n).comp measurable_fst) measurable_snd.fst).inter
      (measurableSet_le ((measurable_age ν n).comp measurable_fst) measurable_const)
  have hi : Integrable F (markLaw.prod ((expMeasure a).prod (branchLaw u))) := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    unfold F
    split
    · unfold atSplit
      rw [Real.norm_eq_abs, abs_of_nonneg (test_mem _ _).1]
      exact (test_mem _ _).2
    · simp
  refine Eq.trans (b := ∫ x, F x ∂markLaw.prod ((expMeasure a).prod (branchLaw u))) ?_ ?_
  · refine Eq.trans ?_ ((measurePreserving_clocks ha u).hasLaw.integral_comp
      hi.aestronglyMeasurable)
    apply integral_congr_ae
    filter_upwards [ae_good ha hν hu] with ω hw
    change singleMark a ν H n t ω =
      if mutationAge ν ω [] n < lifetime a ω [] ∧ mutationAge ν ω [] n ≤ t then
        atSplit a t H (lifetime a ω []) (offspring ω [], subtree [0] ω, subtree [1] ω) else 0
    unfold singleMark
    split
    · rename_i he
      rw [popSize_split ha hw ((age_nonneg hν (ω []).2.2 n).trans he.2)]
      rfl
    · rfl
  · rw [integral_prod _ hi]
    exact integral_congr_ae (Eventually.of_forall fun v ↦
      eligible_mean ha hu (age_nonneg hν v n) t H)

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
