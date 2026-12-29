/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.GeneFamilyHistories

/-!
# Tests for the gene family histories

Witnesses for the definitions of `Domains.Biology.ComputationalBiology.GeneFamilyHistories` on the
species tree `((A, B))` with two leaves, and on small ranked trees:

* the cherry has the histories "extant in both leaves" (size `2`) and "one copy lost" (size `1`);
* the gene tree of the first history satisfies the constraints of the definition;
* the receivers of a transfer in the unranked and in the ranked models;
* the cherry and the tree with a unary node are ranked trees of size `2` and `3`;
* the radicands of the caterpillars and the recursion of the complete trees at the first steps.
-/

namespace DomainsTest.Biology.ComputationalBiology.GeneFamilyHistories

open Domains.Biology.ComputationalBiology.GeneFamilyHistories

/-- The cherry: a root with two leaves. -/
def cherry : STree := .binary .leaf .leaf

example : cherry.sub [] = some cherry ∧ cherry.sub [false] = some .leaf ∧
    cherry.sub [true, false] = none := by
  simp [cherry, STree.sub]

/-- The history of the cherry with an extant gene in each leaf: size `2`. -/
def bothExtant : History cherry noReceivers false [] :=
  .spec ⟨.leaf, .leaf, rfl⟩ rfl (.extant rfl) (.extant rfl)

example : bothExtant.size = 2 := rfl

/-- The history of the cherry in which the copy in the right leaf is lost: size `1`. -/
def rightLost : History cherry noReceivers false [] :=
  .lossRight ⟨.leaf, .leaf, rfl⟩ (.extant rfl)

example : rightLost.size = 1 := rfl

/-- The gene tree of `bothExtant` satisfies the constraints of the definition of a history. -/
example : IsHistoryTree cherry noReceivers false []
    (.binary [] Event.spec (.leaf [false] Event.extant) (.leaf [true] Event.extant)) := by
  refine ⟨rfl, by simp [cherry, STree.sub], ⟨.leaf, .leaf, rfl⟩, Or.inl ⟨rfl, ?_, ?_⟩⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- A lost copy is not an extant leaf: the gene tree with a loss leaf in the right leaf. -/
example : IsHistoryTree cherry noReceivers false []
    (.binary [] Event.spec (.leaf [false] Event.extant) (.leaf [true] Event.loss)) := by
  refine ⟨rfl, by simp [cherry, STree.sub], ⟨.leaf, .leaf, rfl⟩, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
  exact ⟨rfl, rfl, rfl⟩

/-- In the cherry, the two leaves are incomparable: each can receive a transfer from the other in
the unranked model, but the root cannot. -/
example : unrankedReceivers cherry [false] [true] := by
  refine ⟨by simp [cherry, STree.sub], ?_, ?_⟩ <;> simp [List.IsPrefix]

example : ¬ unrankedReceivers cherry [] [true] := by
  intro h
  exact h.2.1 (List.nil_prefix)

/-- In a ranked tree the receivers are the other nodes at the same depth. -/
example : rankedReceivers cherry [false] [true] := by
  refine ⟨by simp [cherry, STree.sub], rfl, by simp⟩

/-- The tree with a unary node on the left branch is ranked of size `3`. -/
def threeRanked : STree := .binary (.unary .leaf) (.binary .leaf .leaf)

example : cherry.IsRanked 2 := by
  simp [cherry, STree.IsRanked, STree.LeavesAtDepth, STree.binaryAt]

example : threeRanked.IsRanked 3 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp [threeRanked, STree.LeavesAtDepth]
  · intro d hd
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> simp [threeRanked, STree.binaryAt]

/-- The radicand of the caterpillar `CT_2` and the first steps of the complete trees. -/
example (X : ℝ) : caterpillarRadicand 2 X = (3 * X - 4) / (X - 3) := by
  simp [caterpillarRadicand]

example : completeRecursion 1 = (3 - Real.sqrt 5) ^ 2 := by
  simp [completeRecursion]

end DomainsTest.Biology.ComputationalBiology.GeneFamilyHistories
