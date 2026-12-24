/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Bioinformatics.Phylogenetics.TripartitionQuartets

/-! Tests for the matching formula, opposite grouped pairs, and repeated gene trees. -/

open Finset MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits

namespace CSLibExtTest.Bioinformatics.Phylogenetics.TripartitionQuartets

example (a b c : ℕ) : matchedQuartetCount a b c = a * b * c * (a + b + c - 3) / 2 := by
  rw [← matchedQuartetCount_eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

example : matchedQuartetCount 0 1 1 = 0 := by decide
example : matchedQuartetCount 3 2 4 = 72 := by decide

private def testFourLeaves : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2}
  | 2 => {3}

private def testOppositeLeaves : Fin 3 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2, 3}

-- Both tripartitions support 01|23, but at opposite sides of this resolution.
example : InducesAtPair testFourLeaves univ {0, 1} ∧
    InducesAtPair testOppositeLeaves univ {2, 3} ∧
    sharedQuartetCount testFourLeaves testFourLeaves = 1 ∧
    sharedQuartetCount testFourLeaves testOppositeLeaves = 0 := by
  have ha : IsTripartition testFourLeaves := by
    unfold IsTripartition ExistsUnique Finset.Nonempty
    decide
  have hb : IsTripartition testOppositeLeaves := by
    unfold IsTripartition ExistsUnique Finset.Nonempty
    decide
  rw [sharedQuartetCount_eq ha ha, sharedQuartetCount_eq ha hb]
  unfold InducesAtPair
  decide

variable {X : Type} [Fintype X] [DecidableEq X] (S : UnrootedBinaryTree X)

-- Each of two identical loci contributes once on every four-taxon set.
example : ∑ v, tripartitionWeight (fun _ : Fin 2 => S) (nodeTripartition S v) =
    4 * (Fintype.card X).choose 4 := by
  classical
  rw [sum_tripartitionWeight, weightedQuartetScore, filter_true_of_mem]
  · simp [quartets, card_product, card_powersetCard, ← mul_assoc]
  · intro z hz
    obtain ⟨ρ, hr, hs⟩ := exists_induces S (mem_product.mp hz).2
    exact ⟨ρ, hr, hs, hs⟩

example : weightedQuartetScore (fun _ : Fin 0 => S) S = 0 := by
  simp [weightedQuartetScore]

#print axioms matchedQuartetCount
#print axioms matchedQuartetCount_eq
#print axioms IsTripartition
#print axioms InducesAtPair
#print axioms InducesAtPair.not_other
#print axioms card_shared_nodes
#print axioms sharedQuartetCount
#print axioms sharedQuartetCount_eq
#print axioms nodeTripartition
#print axioms isTripartition_nodeTripartition
#print axioms nodeTripartition_injective
#print axioms nodeTripartition_induces
#print axioms nodeTripartition_existsUnique
#print axioms tripartitionWeight
#print axioms weightedQuartetScore
#print axioms quartetFrequency
#print axioms weightedQuartetScore_eq_quartetScore
#print axioms sum_tripartitionWeight

end CSLibExtTest.Bioinformatics.Phylogenetics.TripartitionQuartets
