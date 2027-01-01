/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Defs

/-!
# Pairwise SMC′ at a candidate recombination

The detached lineage can meet its own branch before that branch is deleted. The kernel
therefore samples at all candidate events, not just those that change the tree.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Domains.Biology.PopulationGenetics.Coalescent.PairwiseSMCPrime

/-- The SMC′ height kernel at a candidate recombination for two lineages at constant population
size, in units where each pair coalesces at rate one. Given height $t > 0$, take a uniform cut
$U$ on $(0,t)$ and three rate-one exponential clocks $X,Y,Z$, all four draws independent.
The clocks $X$ and $Y$ run from the cut on the original and the other branch, respectively.
If $X \le Y$ and $U+X < t$, keep $t$ as a self-transition. If $Y < X$ and $U+Y < t$, use $U+Y$.
Otherwise use $t+Z$, with $Z$ the waiting time above the old root. The kernel assigns each
Borel set of positive heights the probability that the resulting height lies in it.

Source: [P. Marjoram and J. D. Wall, *Fast "coalescent" simulation*, BMC Genetics 7 (2006),
article 16 (Implementation, The SMC' algorithm, steps 3–5)][marjoram2006fast] for uniform
pruning and rate-one reattachment before deletion. The independent clocks specialize these
rules to two lineages; the tie convention is part of this definition. -/
def candidateKernel : Kernel (Ioi (0 : ℝ)) ℝ :=
  let height (t : Ioi (0 : ℝ)) (ω : ℝ × ℝ × ℝ × ℝ) : ℝ :=
    let (u, own, other, above) := ω
    if own ≤ other ∧ u + own < t.val then t.val
    else if other < own ∧ u + other < t.val then u + other
    else t.val + above
  ⟨fun t ↦ ((cond volume (Ioo 0 t.val)).prod
    ((expMeasure 1).prod ((expMeasure 1).prod (expMeasure 1)))).map (height t), by
    have h : Measurable fun p : Ioi (0 : ℝ) × ℝ × ℝ × ℝ × ℝ ↦ height p.1 p.2 := by
      unfold height
      refine Measurable.ite ?_ (by fun_prop) (Measurable.ite ?_ (by fun_prop) (by fun_prop))
      · rw [ofPred_and]
        exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) (by fun_prop))
      · rw [ofPred_and]
        exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) (by fun_prop))
    have ht (t : Ioi (0 : ℝ)) : Measurable (height t) :=
      h.comp (measurable_const.prodMk measurable_id)
    have := isProbabilityMeasure_expMeasure (r := 1) one_pos
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    -- Factor out the cut's normalizing constant. What remains is the measure of a
    -- section at t under a fixed product of Lebesgue measure and the three clock laws.
    simp only [Measure.map_apply (ht _) hs, ProbabilityTheory.cond, Measure.prod_smul_left,
      Measure.restrict_prod_eq_prod_univ, smul_apply, smul_eq_mul,
      Measure.restrict_apply (hs.preimage (ht _)), Real.volume_Ioo, sub_zero]
    refine Measurable.mul (by fun_prop) ?_
    exact measurable_measure_prodMk_left (s := {p : Ioi (0 : ℝ) × ℝ × ℝ × ℝ × ℝ |
      height p.1 p.2 ∈ s} ∩ {p | p.2.1 ∈ Ioo 0 p.1.val ∧ p.2.2 ∈ univ})
      ((hs.preimage h).inter (((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))).inter .univ))⟩

instance instIsMarkovKernelCandidateKernel : IsMarkovKernel candidateKernel where
  isProbabilityMeasure t := by
    have := isProbabilityMeasure_expMeasure (r := 1) one_pos
    have ht : 0 < t.val := t.property
    have : IsProbabilityMeasure (cond volume (Ioo 0 t.val)) :=
      cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ioo, ht])
        (by simp [Real.volume_Ioo])
    simp only [candidateKernel, Kernel.coe_mk]
    infer_instance

end Domains.Biology.PopulationGenetics.Coalescent.PairwiseSMCPrime
