/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TransmissionTreeSampling

/-!
# Tests for the transmission tree sampler

Single-tip boundary, asymmetric root counts, global addresses, forced inheritance, the three
choices on a planted cherry, and the number of preorder visits.
-/

namespace DomainsTest.Biology.Epidemiology.TransmissionTrees

open Domains.Biology.Epidemiology.TransmissionTrees
open MathlibExt.Biology.PopulationGenetics.CoalescentHistories
open scoped ENNReal

private abbrev pairTree : BinaryTree Unit := .node () .nil .nil
private abbrev tripleTree : BinaryTree Unit := .node () pairTree .nil

example : (tipRow .nil [true]).weight [true] = 1 := by
  simpa using (tipRow_weight .nil [true] []).trans uniform_sampling_transmission_trees.2.1

example : (tipRow .nil [true]).weight [false] = 0 := by
  change (Finsupp.single [true] (1 : ℕ)) [false] = 0
  simp

example : (tipRow .nil [true]).choose (some [false]) [false] = 0 := by
  have h := (choose_outside .nil [true] [false] (by simp [leafAddrs])).1
  simpa [card_admissiblePartitions_plantedNil, card_admissiblePartitions_nil] using h

example : rootTipCount tripleTree [false, true] = 1 ∧ rootTipCount tripleTree [true] = 3 := by
  have recs := rootTipCount_node
  rw [(recs pairTree .nil [true]).1, (recs .nil .nil []).2, (recs pairTree .nil []).2,
    uniform_sampling_transmission_trees.2.1]
  simp [pairTree, card_admissiblePartitions_plantedNode, card_admissiblePartitions_node,
    card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]

example : (tipRow pairTree [false]).choose (some [false, true]) = PMF.pure [false, true] :=
  choose_descendant pairTree [false] [true] (by decide)

example : (tipRow pairTree [false]).choose (some [true]) [true] = (1 : ℝ≥0∞) / 3 ∧
    (tipRow pairTree [false]).choose (some [true]) [false, false] = (1 : ℝ≥0∞) / 3 ∧
    (tipRow pairTree [false]).choose (some [true]) [false, true] = (1 : ℝ≥0∞) / 3 := by
  obtain ⟨join, localTip⟩ := choose_outside pairTree [false] [true] (by simp)
  have recs := rootTipCount_node .nil .nil []
  simp only [List.singleton_append] at localTip
  rw [join, localTip [false] (by decide), localTip [true] (by decide), recs.1, recs.2,
    uniform_sampling_transmission_trees.2.1]
  norm_num [pairTree, card_admissiblePartitions_plantedNode, card_admissiblePartitions_node,
    card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]

example : (preorderLabels (postorderTips tripleTree []).ret).time = 5 := by
  rw [time_preorderLabels]; rfl

example : (postorderTips tripleTree []).time ≤ 19 := time_postorderTips _ _

example (P : Finpartition (nodeAddrs tripleTree))
    (hP : P ∈ admissiblePartitions (nodeAddrs tripleTree) (leafAddrs tripleTree)) :
    samplePartition tripleTree P = (5 : ℝ≥0∞)⁻¹ := by
  rw [samplePartition_apply, ite_eq_left hP]
  norm_num [tripleTree, pairTree, card_admissiblePartitions_plantedNode,
    card_admissiblePartitions_node, card_admissiblePartitions_nil, card_admissiblePartitions_plantedNil]

end DomainsTest.Biology.Epidemiology.TransmissionTrees
