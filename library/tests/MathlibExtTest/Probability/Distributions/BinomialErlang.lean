/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialErlang
import Mathlib.Tactic.NormNum

/-!
# Tests for Erlang laws and their binomial mixtures

The Erlang law of shape `0` is the point mass at `0`, and the Erlang law of shape `1` has no atom
at `0`. With no trial the binomial mixture is the point mass at `0`; it is a probability measure
for success probability `1/2`; and with success probability `1` it has no atom at `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.BinomialErlang

lemma erlangMeasure_zero (r : ℝ) : erlangMeasure 0 r = Measure.dirac 0 := by
  have hm : Measurable fun x : Fin 0 → ℝ => ∑ i, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  ext s hs
  rw [erlangMeasure, Measure.pi_of_empty, Measure.map_apply hm hs,
    Measure.dirac_apply' _ (hm hs), Measure.dirac_apply' _ hs]
  have hiff : ∀ y : Fin 0 → ℝ, y ∈ (fun x : Fin 0 → ℝ => ∑ i, x i) ⁻¹' s ↔ (0 : ℝ) ∈ s :=
    fun y => by rw [Set.mem_preimage, Fin.sum_univ_zero]
  simp only [Set.indicator, Pi.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((hiff _).mp h1) h2
  · exact absurd ((hiff _).mpr h2) h1
  · rfl

/-- The Erlang law of shape `1` and rate `1` has no atom at `0`. -/
lemma erlangMeasure_one_singleton : erlangMeasure 1 1 {0} = 0 := by
  have hm : Measurable fun x : Fin 1 → ℝ => ∑ i, x i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  rw [erlangMeasure, Measure.map_apply hm (measurableSet_singleton 0)]
  have hs : (fun x : Fin 1 → ℝ => ∑ i, x i) ⁻¹' {0} = Set.univ.pi fun _ => {0} := by
    ext x
    simp [Fin.forall_fin_one]
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  rw [hs, Measure.pi_pi]
  have : expMeasure 1 {0} = 0 := by
    unfold expMeasure
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  simp [this]

example : IsProbabilityMeasure (erlangMeasure 3 2) := isProbabilityMeasure_erlangMeasure 3 two_pos

example (p r : ℝ) : binomialErlangMeasure 0 p r = Measure.dirac 0 := by
  simp [binomialErlangMeasure, erlangMeasure_zero]

example : IsProbabilityMeasure (binomialErlangMeasure 4 (1 / 2) 3) :=
  isProbabilityMeasure_binomialErlangMeasure 4 (by norm_num) (by norm_num) (by norm_num)

/-- With success probability `1` the mixture has no atom at `0`. -/
example : binomialErlangMeasure 1 1 1 {0} = 0 := by
  simp [binomialErlangMeasure, Finset.sum_range_succ, erlangMeasure_one_singleton]

end MathlibExtTest.Probability.Distributions.BinomialErlang
