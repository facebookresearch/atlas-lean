/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.IncompleteWitness
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Reciprocal integers in the open positive half-line -/

open Set Filter Topology Metric Bornology

namespace IncompleteWitnessTest

private abbrev P := Ioi (0 : ℝ)
private noncomputable def u (n : ℕ) : P :=
  ⟨1 / ((n : ℝ) + 1), (show 0 < 1 / ((n : ℝ) + 1) by positivity)⟩

private theorem realLimit : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem uc : CauchySeq u := by
  apply Metric.cauchySeq_iff.mpr
  exact (Metric.cauchySeq_iff (u := fun n ↦ (u n : ℝ))).mp realLimit.cauchySeq

private theorem un : ¬ ∃ p, Tendsto u atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  exact p.2.ne (tendsto_nhds_unique realLimit (tendsto_subtype_rng.mp hp))

private theorem pn : ¬ CompleteSpace P := fun _ ↦ un (cauchySeq_tendsto_of_complete uc)

-- Finiteness counts indices, not just distinct points.
example (p : P) : {n | u n = p}.Finite := by
  simpa only [mem_singleton_iff, eq_comm] using
    (locallyFinite_singletons_of_cauchySeq_no_limit uc un).point_finite p

-- The even-indexed terms form a closed subfamily inside the half-line.
example : IsClosed (range (u ∘ (fun n : ℕ ↦ 2 * n))) :=
  isClosed_subset_range_of_cauchySeq_no_limit uc un (range_comp_subset_range _ _)

example : ∃ s : Set P, s.Countable ∧ s.Infinite ∧ IsClosed s ∧ IsBounded s := by
  obtain ⟨s, hcount, hi, hb, _, hcl⟩ := exists_countable_bounded_noncompact_all_subsets_closed P pn
  exact ⟨s, hcount, hi, hcl s Subset.rfl, hb⟩

-- Source: Posed as an exercise in Jiří Lebl, Basic Analysis I, v6.3, §7.4,
-- Exercise 7.4.17, p. 286, https://www.jirka.org/ra/.
example (X : Type*) [MetricSpace X] (hX : ¬ CompleteSpace X) :
    ∃ E : Set X, IsClosed E ∧ IsBounded E ∧ ¬ IsCompact E := by
  by_contra! h
  let : ProperSpace X := ⟨fun x r ↦ h _ isClosed_closedBall isBounded_closedBall⟩
  exact hX inferInstance

end IncompleteWitnessTest
