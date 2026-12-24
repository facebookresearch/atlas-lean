/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ChannelPotentialCutoff
import Mathlib.Tactic

/-! # Saturation, feasible deviations, and unequal welfare shares

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1, p. 90 (capacity cutoff) and Exercise 4.23, p. 98 (exact-potential question). The overloaded comparison, binding-capacity deviation, unequal welfare maximizer and small-population checks below are proved here. -/

open MathlibExt.GameTheory.ChannelPotential MathlibExt.GameTheory.PotentialGame Finset Function

private def full : Fin 2 → unitInterval := fun _ => 1
private noncomputable def halfRate : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

-- Both opponents already fill the channel. With the printed cutoff there is no profitable
-- unilateral deviation; on the very same cube the signed utility is -1, and dropping out helps.
example : IsPureNash (fun i t => -throughput i t) full ∧
    ¬ IsPureNash (fun i t => -signed i t) full ∧
    (throughput 0 full = 0 ∧ signed 0 full = -1) ∧
    ¬ (∀ t : Fin 2 → unitInterval, ranking t ≤ ranking full) := by
  refine ⟨(cutoff_nash full).mpr (Or.inr ?_), ?_, ?_, ?_⟩
  · intro i; norm_num [full, Fin.sum_univ_two]
  · intro h; have dev := h 0 0; norm_num [signed, full, Fin.sum_univ_two] at dev
  · norm_num [throughput, signed, full, Fin.sum_univ_two]
  · intro h; have bad := (ranking_properties full).2.mp h 0; norm_num [full] at bad

-- A binding-capacity profile need not be a constrained equilibrium: reducing just the
-- second user's rate creates strictly positive utility and stays in the feasible simplex.
example : let s : Fin 2 → unitInterval := fun _ => halfRate
    let a : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    (∑ j, (update s 1 a j : ℝ)) ≤ 1 ∧ throughput 1 s < throughput 1 (update s 1 a) ∧
      throughput 1 (update s 1 a) - throughput 1 s = quadratic (update s 1 a) - quadratic s := by
  dsimp only; norm_num [throughput, signed, quadratic, Fin.sum_univ_two, halfRate]

-- Giving the entire half-unit of welfare-maximizing traffic to one of three players
-- has the same total throughput as an equal split, but is not a Nash profile.
private noncomputable def skew (i : Fin 3) : unitInterval := if i = 0 then halfRate else 0

example : (∑ i, throughput i skew) = 1 / 4 ∧ ¬ IsPureNash (fun i t => -throughput i t) skew := by
  have halfSum : (∑ i, (skew i : ℝ)) = 1 / 2 := by norm_num [skew, halfRate, Fin.sum_univ_three]
  refine ⟨(aggregate_optima skew).2.1.mpr halfSum, ?_⟩
  intro hn
  have one := (aggregate_optima skew).2.2 hn |>.mp ((aggregate_optima skew).2.1.mpr halfSum)
  omega

-- Exactness is possible for empty and singleton populations, but already fails for two.
example : (∃ Φ, IsExactPotential (throughput (n := 0)) Φ) ∧
    (∃ Φ, IsExactPotential (throughput (n := 1)) Φ) ∧
    ¬∃ Φ, IsExactPotential (throughput (n := 2)) Φ := by
  simp only [cutoff_exact_iff.1]; decide
