/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Percolation.ThetaContinuityThetaContinuousOnNePc

/-!
# Tests for continuity of the percolation probability away from the critical point

In dimension two, the probability tends to zero at density `1/8`. On the supercritical interval
from `3/4` to `7/8`, assuming `p_c(2) < 3/4`, it takes every value between its endpoint values.

## References

* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS (version of
  7 October 2018), Proposition 3.2.
-/

namespace MathlibExtTest.Probability.Percolation.ThetaContinuityThetaContinuousOnNePc

open Filter Set StatMech.Percolation
open MathlibExt.Probability.Percolation.ThetaContinuityWanted
open scoped NNReal Topology

example : Tendsto (thetaOnUnit 2) (𝓝 ⟨1 / 8, by norm_num [← NNReal.coe_le_coe]⟩) (𝓝 0) := by
  let p : {p : ℝ≥0 // p ≤ 1} := ⟨1 / 8, by norm_num [← NNReal.coe_le_coe]⟩
  have hpc : p.1 < pc 2 := lt_of_lt_of_le (by norm_num [p])
    (one_div_two_mul_le_pc (by decide : 0 < 2))
  have hnb : {q : {p : ℝ≥0 // p ≤ 1} | q.1 ≠ pc 2} ∈ 𝓝 p :=
    (isOpen_ne.preimage continuous_subtype_val).mem_nhds hpc.ne
  have h := (theta_continuousOn_ne_pc 2).continuousAt hnb
  have hz : thetaOnUnit 2 p = 0 := theta_eq_zero_of_lt (by decide) p.1 p.2 (by norm_num [p])
  simpa only [hz] using h.tendsto

example (hpc : pc 2 < 3 / 4) (y : ℝ)
    (hy : y ∈ Icc (thetaOnUnit 2 ⟨3 / 4, by norm_num [← NNReal.coe_le_coe]⟩)
      (thetaOnUnit 2 ⟨7 / 8, by norm_num [← NNReal.coe_le_coe]⟩)) :
    ∃ p : {p : ℝ≥0 // p ≤ 1}, 3 / 4 ≤ p.1 ∧ p.1 ≤ 7 / 8 ∧ thetaOnUnit 2 p = y := by
  let a : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  let f (t : unitInterval) : {p : ℝ≥0 // p ≤ 1} := ⟨⟨t.1, t.2.1⟩, t.2.2⟩
  have hf : Continuous f := by
    have hg : Continuous (fun t : unitInterval => (f t).val) := by
      have he : (fun t : unitInterval => (f t).val) = fun t => t.val.toNNReal := by
        funext t
        exact NNReal.eq (Real.coe_toNNReal _ t.property.1).symm
      rw [he]
      exact continuous_real_toNNReal.comp continuous_subtypeVal
    exact hg.subtype_mk (fun t => (f t).property)
  have hab : a ≤ b := by change (3 / 4 : ℝ) ≤ 7 / 8; norm_num
  have hc : ContinuousOn (thetaOnUnit 2 ∘ f) (Icc a b) :=
    (theta_continuousOn_ne_pc 2).comp hf.continuousOn fun t ht =>
      (lt_of_lt_of_le hpc (by exact_mod_cast ht.1)).ne'
  change y ∈ Icc ((thetaOnUnit 2 ∘ f) a) ((thetaOnUnit 2 ∘ f) b) at hy
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hab hc hy
  exact ⟨f t, by exact_mod_cast ht.1, by exact_mod_cast ht.2, hty⟩

end MathlibExtTest.Probability.Percolation.ThetaContinuityThetaContinuousOnNePc
