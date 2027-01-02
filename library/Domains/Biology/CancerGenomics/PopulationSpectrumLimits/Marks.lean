/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PopulationSpectrumLimits.Paths
import Domains.Biology.CancerGenomics.BirthDeathTumourTree
import Domains.Biology.CancerGenomics.DriftDivisionThreshold
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Probability.Independence.Integration

/-!
# Mutation arrivals before the death of the root

For positive lifetime and mutation rates, the probability of an indexed
arrival preceding death is a product of Laplace transforms. A weighted sum
of these probabilities controls the second moment of the pre-death count.
-/

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace Domains.Biology.CancerGenomics.PopulationSpectrumLimits

noncomputable section

variable {a ν r : ℝ} {u : PMF ℕ}

/-- The arrival age for mark index `n` as a function of the mutation uniforms,
using exactly `n + 1` gaps. -/
@[expose] public def arrival (ν : ℝ) (n : ℕ) (v : ℕ → unitInterval) :=
  ∑ i ∈ Finset.range (n + 1), -log (v i : ℝ) / ν

/-- The age of each indexed arrival is measurable for any rate parameter. -/
public theorem measurable_arrival (ν : ℝ) (n : ℕ) : Measurable (arrival ν n) := by
  unfold arrival
  fun_prop

/-- At a positive mutation rate every indexed arrival has nonnegative age,
including on paths with endpoint coordinates. -/
public theorem arrival_nonneg (hν : 0 < ν) (n : ℕ) (v : ℕ → unitInterval) :
    0 ≤ arrival ν n v :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg
    (neg_nonneg.mpr (log_nonpos (v i).property.1 (v i).property.2)) hν.le

/-- At positive mutation rate and nonnegative discount, the arrival transform is
the product of the `n + 1` exponential transforms from
`DriftDivisionThreshold.extinctionThreshold_expMeasure`. -/
public theorem arrival_transform (hν : 0 < ν) (hr : 0 ≤ r) (n : ℕ) :
    (∫ v, exp (-(r * arrival ν n v)) ∂gapLaw) = (ν / (ν + r)) ^ (n + 1) := by
  let f (x : unitInterval) := exp (-(r * (-log (x : ℝ) / ν)))
  have hf : Measurable f := by unfold f; fun_prop
  have he : (∫ x, f x) = ν / (ν + r) :=
    ((BirthDeathTumourTree.hasLaw_negLog hν).integral_comp
      (f := fun y ↦ exp (-(r * y))) (by fun_prop)).trans
        ((DriftDivisionThreshold.extinctionThreshold_expMeasure hν).1 r hr)
  let X (i : ℕ) (v : ℕ → unitInterval) := f (v i)
  have hi : iIndepFun X gapLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ (volume : Measure unitInterval))
      (X := fun _ ↦ f) (fun _ ↦ hf)
  have hx (i : ℕ) : (∫ v, X i v ∂gapLaw) = ν / (ν + r) :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))
      i).hasLaw.integral_comp hf.aestronglyMeasurable).trans he
  have heq (v : ℕ → unitInterval) :
      exp (-(r * arrival ν n v)) = ∏ i : Fin (n + 1), X i v := by
    rw [arrival, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum, ← Fin.prod_univ_eq_prod_range]
  simp_rw [heq]
  have hj : iIndepFun (fun i : Fin (n + 1) ↦ X i) gapLaw :=
    hi.precomp Fin.val_injective
  rw [hj.integral_fun_prod_eq_prod_integral
    (fun i ↦ (hf.comp (measurable_pi_apply i.val)).aestronglyMeasurable)]
  simp [hx, div_pow]

/-- Indices of the root arrivals strictly before its death, with no
restriction from an observation time. -/
@[expose] public def prior (a ν : ℝ) (ω : Noise) : Set ℕ :=
  {n | mutationAge ν ω [] n < lifetime a ω []}

/-- The set of pre-death indices is measurable in the tree noise. -/
public theorem measurable_prior (a ν : ℝ) : Measurable (prior a ν) := by
  refine measurable_set_iff.mpr fun n ↦ measurableSet_setOfPred.mp ?_
  exact measurableSet_lt ((measurable_arrival ν n).comp
    (show Measurable (fun w : Noise ↦ (w []).2.2) by fun_prop))
    (show Measurable (fun w ↦ lifetime a w []) by unfold lifetime; fun_prop)

open Classical in
private def gate (a ν : ℝ) (n : ℕ) (ω : Noise) := if n ∈ prior a ν ω then (1 : ℝ) else 0

private theorem gate_measurable (a ν : ℝ) (n : ℕ) : Measurable (gate a ν n) :=
  by
    classical
    exact Measurable.ite (measurableSet_setOfPred.mpr
      (measurable_set_iff.mp (measurable_prior a ν) n)) measurable_const measurable_const

private theorem gate_nonneg (a ν : ℝ) (n : ℕ) (ω : Noise) : 0 ≤ gate a ν n ω := by
  unfold gate
  split <;> norm_num

private theorem gate_integral (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) (n : ℕ) :
    Integrable (gate a ν n) (noiseLaw u) ∧
    (∫ ω, gate a ν n ω ∂noiseLaw u) = (ν / (ν + a)) ^ (n + 1) := by
  let := isProbabilityMeasure_expMeasure ha
  have hp : MeasurePreserving (fun w : Noise ↦ ((w []).2.2, lifetime a w [])) (noiseLaw u)
      (gapLaw.prod (expMeasure a)) :=
    ((MeasurePreserving.id gapLaw).prod
      (measurePreserving_fst.comp measurePreserving_fst)).comp (clocks_forest ha u)
  let F (p : (ℕ → unitInterval) × ℝ) := if arrival ν n p.1 < p.2 then (1 : ℝ) else 0
  have hi : Integrable F (gapLaw.prod (expMeasure a)) := by
    refine (integrable_const (1 : ℝ)).mono_nonneg (Measurable.aestronglyMeasurable
      (Measurable.ite (measurableSet_lt ((measurable_arrival ν n).comp measurable_fst)
        measurable_snd) measurable_const measurable_const)) ?_ ?_ <;>
      filter_upwards with p <;> dsimp [F] <;> split <;> norm_num
  refine ⟨hp.integrable_comp_of_integrable hi, (hp.hasLaw.integral_comp
    hi.aestronglyMeasurable).trans ?_⟩
  rw [integral_prod F hi, ← arrival_transform hν ha.le]
  apply integral_congr_ae
  filter_upwards with v
  have he : (fun x ↦ F (v, x)) = (Set.Ioi (arrival ν n v)).indicator (1 : ℝ → ℝ) := by
    funext x
    simp [F, Set.indicator]
  rw [he, integral_indicator_one measurableSet_Ioi,
    expMeasure_real_Ioi_of_nonneg ha (arrival_nonneg hν n v)]

private theorem card_square (S : Finset ℕ) :
    (S.card : ℝ) ^ 2 ≤ ∑ i ∈ S, (2 * (i : ℝ) + 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S h ih =>
    have hn : i ∉ S := fun hi ↦ (lt_irrefl _) (h i hi)
    have hle : S.card ≤ i := (Finset.card_le_card (show S ⊆ Finset.range i from
      fun j hj ↦ Finset.mem_range.mpr (h j hj))).trans_eq (Finset.card_range _)
    rw [Finset.card_insert_of_notMem hn, Finset.sum_insert hn, Nat.cast_add, Nat.cast_one]
    nlinarith [show (S.card : ℝ) ≤ i by exact_mod_cast hle]

/-- For positive mutation and lifetime rates the set of pre-death indices is
almost surely finite, and its cardinality (zero on infinite sets) is square
integrable, for any offspring law. -/
public theorem prior_moment (ha : 0 < a) (hν : 0 < ν) (u : PMF ℕ) :
    (∀ᵐ ω ∂noiseLaw u, (prior a ν ω).Finite) ∧
    MemLp (fun ω ↦ ((prior a ν ω).ncard : ℝ)) 2 (noiseLaw u) := by
  let p := ν / (ν + a)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one (by positivity : 0 < ν + a)).mpr (by linarith)
  let F (n : ℕ) (ω : Noise) := (2 * (n : ℝ) + 1) * gate a ν n ω
  have h₀ (n : ℕ) (ω : Noise) : 0 ≤ F n ω :=
    mul_nonneg (by positivity) (gate_nonneg ..)
  have hi (n : ℕ) : Integrable (F n) (noiseLaw u) :=
    (gate_integral ha hν u n).1.const_mul _
  have hs : Summable fun n ↦ ∫ ω, ‖F n ω‖ ∂noiseLaw u := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖p‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hp])
    have h₂ := summable_geometric_of_lt_one hp.le hp'
    refine (((h₁.mul_left 2).add h₂).mul_right p).congr fun n ↦ ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (h₀ ..), F, integral_const_mul,
      (gate_integral ha hν u n).2, p, pow_succ]
    ring
  obtain ⟨hs', hi', _⟩ := tree_series (F := F)
    (fun n ↦ measurable_const.mul (gate_measurable ..)) hi hs
  have hf : ∀ᵐ ω ∂noiseLaw u, (prior a ν ω).Finite := by
    filter_upwards [hs'] with w hw
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos))
    refine (Finset.range N).finite_toSet.subset fun n hn ↦ Finset.mem_range.mpr ?_
    by_contra! h
    have hh := hN n h
    simp only [F, gate, ite_eq_left hn, mul_one] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : Measurable (fun w ↦ ((prior a ν w).ncard : ℝ)) :=
    measurable_from_nat.comp (measurable_ncard.comp (measurable_prior ..))
  refine ⟨hf, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (hi'.mono_nonneg (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ sq_nonneg _) ?_)⟩
  filter_upwards [hf, hs'] with w hw hs
  rw [Set.ncard_eq_toFinset_card _ hw]
  refine (card_square hw.toFinset).trans ((le_of_eq ?_).trans
    (hs.sum_le_tsum hw.toFinset fun i _ ↦ h₀ i w))
  exact Finset.sum_congr rfl fun i hi ↦ by simp [F, gate, hw.mem_toFinset.mp hi]

end

end Domains.Biology.CancerGenomics.PopulationSpectrumLimits
