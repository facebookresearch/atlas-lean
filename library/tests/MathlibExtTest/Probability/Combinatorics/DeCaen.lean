/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.DeCaen

import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Combinatorics.SecondMomentMethod

namespace MathlibExtTest.Probability.Combinatorics.DeCaen

private noncomputable abbrev fairBit : Measure (Fin 2) := uniformOn Set.univ

private def events : Fin 3 → Set (Fin 2) := ![{0}, {1}, ∅]

/-- The bound applies to two disjoint fair-bit events and one null event. -/
example :
    (∑ i, fairBit.real (events i) ^ 2 / ∑ j, fairBit.real (events i ∩ events j)) ≤
      fairBit.real (⋃ i, events i) :=
  sum_measureReal_sq_div_sum_inter_le_measureReal_iUnion fairBit events
    (fun _ => MeasurableSet.of_discrete)

/-- The left side is one; the null event contributes `0 / 0 = 0`. -/
example :
    (∑ i, fairBit.real (events i) ^ 2 / ∑ j, fairBit.real (events i ∩ events j)) = 1 := by
  norm_num [events, fairBit, measureReal_def, uniformOn_univ, Measure.count_apply_finite,
    Fin.sum_univ_succ]

/-- The three events cover the fair-bit space. -/
example : fairBit.real (⋃ i, events i) = 1 := by
  have hu : (⋃ i, events i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, by simp [events]⟩
    · exact ⟨1, by simp [events]⟩
  rw [hu, probReal_univ]

end MathlibExtTest.Probability.Combinatorics.DeCaen
