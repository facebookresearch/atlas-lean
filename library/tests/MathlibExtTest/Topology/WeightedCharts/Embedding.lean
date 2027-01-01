/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.WeightedCharts.DeletedSequenceLine
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The weight coordinate matters, even for two everywhere-positive charts -/

open Set Filter Topology PartitionOfUnity.WeightedCharts
namespace WeightedChartsTest
noncomputable section

private def weight (i x : Bool) : ℝ := if i = x then 1/4 else 3/4

private lemma sum_weight (x : Bool) : ∑ᶠ i, weight i x = 1 := by
  cases x <;> norm_num [finsum_eq_sum_of_fintype, Fintype.sum_bool, weight]

private def f : PartitionOfUnity Bool Bool univ where
  toFun i := ⟨weight i, continuous_of_discreteTopology⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := by change 0 ≤ weight i x; unfold weight; split <;> norm_num
  sum_eq_one' x _ := sum_weight x
  sum_le_one' x := (sum_weight x).le

private def chart (i : Bool) (x : (univ : Set Bool)) : ℝ := if i = x.val then 3 else 1

private lemma chart_emb (i : Bool) : IsEmbedding (chart i) := by
  have hc : Continuous (chart i) := continuous_of_discreteTopology
  apply (hc.isClosedEmbedding ?_).isEmbedding
  rintro ⟨x, _⟩ ⟨y, _⟩ e
  cases i <;> cases x <;> cases y <;> norm_num [chart] at *

-- Both charts overlap everywhere. Dropping the last coordinate makes BOTH blocks collide
-- at 3/4 on both distinct points; the full weighted construction is an embedding.
example : IsEmbedding (blocks f chart) ∧
    (∀ i x, 0 < f i x) ∧ ∀ i x, (blocks f chart x i).1 = 3/4 := by
  refine ⟨isEmbedding f chart (fun _ => isOpen_univ) (fun _ => subset_univ _) chart_emb, ?_, ?_⟩
  · intro i x; change 0 < weight i x; unfold weight; split <;> norm_num
  · intro i x
    rw [block_of_mem f chart i (mem_univ x)]
    change weight i x * chart i ⟨x, mem_univ x⟩ = _
    cases i <;> cases x <;> norm_num [weight, chart]

-- The projection to the usual real line is a continuous bijection. Its inverse cannot be
-- continuous: the reciprocal sequence tends to zero in ℝ but misses a neighborhood upstairs.
open DeletedSequenceLine in
example : Function.Bijective read ∧ Continuous read ∧ ¬ ContinuousAt point 0 := by
  refine ⟨⟨(show Function.LeftInverse point read from point_read).injective,
    (show Function.RightInverse point read from read_point).surjective⟩, continuous_read, ?_⟩
  intro hc
  have h0 : 0 ∉ K := closed_neighborhoods.2.1
  have hn := hc ((open_domain false).mem_nhds (show point 0 ∈ chartDomain false from h0))
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have he : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ∉ K := ht hn
  obtain ⟨n, h⟩ := he.exists
  exact h (mem_range_self n)

end
end WeightedChartsTest
