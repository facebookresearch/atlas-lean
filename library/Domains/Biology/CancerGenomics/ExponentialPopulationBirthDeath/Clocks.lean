/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath.Subtree
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
import Domains.Biology.CancerGenomics.DriftDivisionThreshold
import Domains.Biology.CancerGenomics.BirthDeathTumourTree
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith

/-!
# Binary offspring, lifetime and mutation clocks

Removing the uniform lifetime coordinate in favor of its exponential image
leaves the marks independent of both the split and the two descendant trees.
The mutation age transform is a finite product of gap transforms.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath

variable {u : PMF ℕ} {a ν : ℝ}

private lemma binary_mass (hu : u 0 + u 2 = 1) :
    u.toMeasure ({0} ∪ {2} : Set ℕ) = 1 := by
  rw [measure_union (by simp) (measurableSet_singleton _),
    u.toMeasure_apply_singleton _ (measurableSet_singleton _),
    u.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  exact hu

/-- When the atoms at zero and two exhaust the offspring law, integrating any real
function of the number of children is a weighted sum of its two values. -/
public theorem integral_binary (hu : u 0 + u 2 = 1) (f : ℕ → ℝ) :
    ∫ k, f k ∂u.toMeasure = (u 0).toReal * f 0 + (u 2).toReal * f 2 := by
  have hae : ∀ᵐ k ∂u.toMeasure, k ∈ ({0} ∪ {2} : Set ℕ) :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (by measurability)).2 (binary_mass hu))
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae]
  rw [setIntegral_union (by simp) (measurableSet_singleton _)
    (integrableOn_singleton (by simp)) (integrableOn_singleton (by simp)),
    integral_singleton, integral_singleton]
  simp [measureReal_def, u.toMeasure_apply_singleton _ (measurableSet_singleton _)]

/-- Under a law concentrated on zero and two, all potential individuals have
either zero or two offspring almost surely. -/
public theorem ae_binary (hu : u 0 + u 2 = 1) :
    ∀ᵐ ω ∂noiseLaw u, ∀ c, offspring ω c = 0 ∨ offspring ω c = 2 := by
  have hae : ∀ᵐ k ∂u.toMeasure, k ∈ ({0} ∪ {2} : Set ℕ) :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (by measurability)).2 (binary_mass hu))
  refine ae_all_iff.mpr fun c ↦ ?_
  have hc : MeasurePreserving (fun ω : Noise ↦ offspring ω c) (noiseLaw u) u.toMeasure :=
    (measurePreserving_fst.comp measurePreserving_snd).comp
      (measurePreserving_eval_infinitePi (fun _ : Individual ↦ individualLaw u) c)
  exact hc.quasiMeasurePreserving.ae hae

/-- For a law concentrated on zero and two the growth rate is the birth rate minus
the death rate, for any real lifetime parameter. -/
public theorem growthRate_binary (hu : u 0 + u 2 = 1) (a : ℝ) :
    growthRate a u = a * (u 2).toReal - a * (u 0).toReal := by
  have hs := (u.toMeasure_apply_eq_one_iff (by measurability)).1 (binary_mass hu)
  have hm : offspringMean u = 2 * (u 2).toReal := by
    unfold offspringMean
    rw [tsum_eq_single 2]
    · simp
    intro k hk
    by_cases h : k = 0
    · simp [h]
    have hz := (u.apply_eq_zero_iff k).2 (fun hh ↦ (hs hh).elim h hk)
    simp [hz]
  have h := congrArg ENNReal.toReal hu
  rw [ENNReal.toReal_add (u.apply_ne_top _) (u.apply_ne_top _), ENNReal.toReal_one] at h
  rw [growthRate, hm, mul_sub]
  linarith only [congrArg (a * ·) h]

/-- Independent uniform coordinates for the successive mutation gaps of one individual. -/
@[expose] public noncomputable def markLaw : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)

public instance : IsProbabilityMeasure markLaw := by
  unfold markLaw
  infer_instance

/-- The age at the mutation indexed by `n` from zero, written on the mark coordinates alone. -/
@[expose] public noncomputable def age (ν : ℝ) (v : ℕ → unitInterval) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), -log (v i : ℝ) / ν

/-- Mutation ages are measurable in the sequence of uniform coordinates. -/
public theorem measurable_age (ν : ℝ) (n : ℕ) : Measurable fun v ↦ age ν v n :=
  Finset.measurable_sum _ fun i _ ↦
    (BirthDeathTumourTree.measurable_negLog ν).comp (measurable_pi_apply i)

/-- Every mutation age at a positive rate is nonnegative, including at the
endpoints of the uniform coordinates. -/
public theorem age_nonneg (hν : 0 < ν) (v : ℕ → unitInterval) (n : ℕ) : 0 ≤ age ν v n :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg
    (neg_nonneg.mpr (log_nonpos (v i).property.1 (v i).property.2)) hν.le

/-- For a positive lifetime rate, every potential individual's birth time is
nonnegative, whether or not the individual is born. -/
public theorem birthTime_nonneg (ha : 0 < a) (ω : Noise) (c : Individual) :
    0 ≤ birthTime a ω c := by
  induction c with
  | nil => exact le_rfl
  | cons k c ih =>
    rw [birthTime]
    exact add_nonneg ih (div_nonneg (neg_nonneg.mpr
      (log_nonpos (ω c).1.property.1 (ω c).1.property.2)) ha.le)

/-- For a positive lifetime rate, the parent lifetime and offspring number are
independent of the marks and the two potential child trees. The four groups have
the indicated product law, without any hypothesis on the offspring law. -/
public theorem measurePreserving_clocks (ha : 0 < a) (u : PMF ℕ) :
    MeasurePreserving
      (fun ω : Noise ↦ ((ω []).2.2, lifetime a ω [], offspring ω [], subtree [0] ω, subtree [1] ω))
      (noiseLaw u)
      (markLaw.prod ((expMeasure a).prod (u.toMeasure.prod ((noiseLaw u).prod (noiseLaw u))))) := by
  let := isProbabilityMeasure_expMeasure ha
  let μ := (noiseLaw u).prod (noiseLaw u)
  have h₁ := (BirthDeathTumourTree.hasLaw_negLog ha).measurePreserving
    (BirthDeathTumourTree.measurable_negLog a)
  have h₂ := (h₁.prod (MeasurePreserving.id (u.toMeasure.prod markLaw))).comp
    (MeasurePreserving.id (individualLaw u))
  have h₃ := (MeasurePreserving.symm _ (measurePreserving_prodAssoc
    (expMeasure a) u.toMeasure markLaw)).comp h₂
  have h₄ := (Measure.measurePreserving_swap.comp h₃).prod (MeasurePreserving.id μ)
  have h₅ := (measurePreserving_prodAssoc markLaw ((expMeasure a).prod u.toMeasure) μ).comp h₄
  exact ((MeasurePreserving.id markLaw).prod (measurePreserving_prodAssoc
    (expMeasure a) u.toMeasure μ)).comp (h₅.comp (measurePreserving_root_children u))

/-- At positive lifetime rate the joint law of the lifetime, offspring and both
potential child trees factors, for any offspring law. -/
public theorem measurePreserving_split (ha : 0 < a) (u : PMF ℕ) :
    MeasurePreserving
      (fun ω : Noise ↦ (lifetime a ω [], offspring ω [], subtree [0] ω, subtree [1] ω))
      (noiseLaw u) ((expMeasure a).prod (u.toMeasure.prod ((noiseLaw u).prod (noiseLaw u)))) := by
  let := isProbabilityMeasure_expMeasure ha
  exact measurePreserving_snd.comp (measurePreserving_clocks ha u)

/-- At any nonnegative discount `s`, the transform of the mutation age indexed by
`n` is the product of `n + 1` gap transforms at the positive mutation rate `ν`,
using `DriftDivisionThreshold.extinctionThreshold_expMeasure` for each gap. -/
public theorem laplace_age (hν : 0 < ν) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    ∫ v, exp (-(s * age ν v n)) ∂markLaw = (ν / (ν + s)) ^ (n + 1) := by
  let Y (i : ℕ) (v : ℕ → unitInterval) := -log (v i : ℝ) / ν
  let X (i : ℕ) (v : ℕ → unitInterval) := exp (-(s * Y i v))
  have hy (i : ℕ) : HasLaw (Y i) (expMeasure ν) markLaw :=
    (BirthDeathTumourTree.hasLaw_negLog hν).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) i).hasLaw
  have hx (i : ℕ) : ∫ v, X i v ∂markLaw = ν / (ν + s) := by
    exact ((hy i).integral_comp (f := fun x ↦ exp (-(s * x)))
      (by fun_prop)).trans ((DriftDivisionThreshold.extinctionThreshold_expMeasure hν).1 s hs)
  have hi : iIndepFun X markLaw := by
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ (volume : Measure unitInterval))
      (X := fun _ t ↦ exp (-(s * (-log (t : ℝ) / ν)))) (fun _ ↦ by fun_prop)
  have hm (i : Fin (n + 1)) : AEStronglyMeasurable (X i) markLaw := by
    apply Measurable.aestronglyMeasurable
    unfold X Y
    fun_prop
  have he (v : ℕ → unitInterval) :
      exp (-(s * age ν v n)) = ∏ i : Fin (n + 1), X i v := by
    rw [age, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
      Fin.prod_univ_eq_prod_range (fun i ↦ X i v)]
  simp_rw [he]
  rw [(hi.precomp (g := fun i : Fin (n + 1) ↦ i.val) Fin.val_injective
    ).integral_fun_prod_eq_prod_integral hm]
  simp [hx, div_pow]

end Domains.Biology.CancerGenomics.ExponentialPopulationBirthDeath
