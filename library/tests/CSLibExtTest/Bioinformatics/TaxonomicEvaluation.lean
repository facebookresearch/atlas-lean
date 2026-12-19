/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.TaxonomicEvaluation

/-! # Tests for held-out taxonomy resolution and rankwise scoring -/

namespace CSLibExt.Bioinformatics.TaxonomicEvaluation.Tests

open Cslib.Algorithms.Lean.SuffixArray (lcp)

-- A repeated name at a later rank does not repair an earlier mismatch.
example : lcp [1, 2, 3] [1, 9, 3] = 1 := by decide

private def label : ℕ → Vector ℕ 3
  | 0 => #v[1, 2, 3]
  | 1 => #v[1, 2, 4]
  | 2 | 3 => #v[1, 9, 3]
  | _ => #v[7, 5, 3]

private def db : Finset ℕ := {0, 1, 2, 3, 4}
private def fold (s : ℕ) : Fin 2 := if s = 0 ∨ s = 2 then 0 else 1

-- Use the best individual neighbor, not the first record or the common ancestor of *all* records.
example : expectedTaxonomy label {4} (label 0) = [] ∧
    expectedTaxonomy label {2, 4} (label 0) = [1] ∧
    expectedTaxonomy label {1, 2, 4} (label 0) = [1, 2] := by decide +kernel

-- Distinct records with identical labels have equal `take 4` lists, but only three ranks.
example : (label 2).toList.take 4 = (label 3).toList.take 4 ∧
    ¬ 4 ≤ supportedDepth label {3} (label 2) := by decide +kernel

-- Training and held-out records are complements; identical labels on distinct records survive.
example : heldOut db fold 0 = {0, 2} ∧ trainingFold db fold 0 = {1, 3, 4} ∧
    trainingFold db fold 1 = {0, 2} := by decide +kernel

example : foldExpectedTaxonomy label db fold 0 = [1, 2] ∧
    foldExpectedTaxonomy label db fold 2 = [1, 9, 3] ∧
    foldExpectedTaxonomy label db fold 4 = [] := by decide +kernel

-- Fitting on the full reference restores the singleton's last rank. Keeping a duplicate
-- exclusively in the held-out fold, on the other hand, removes its support.
example : expectedTaxonomy label db (label 0) = [1, 2, 3] ∧
    foldExpectedTaxonomy label db (fun s ↦ if s = 2 ∨ s = 3 then (0 : Fin 2) else 1) 2 = [1] := by
  decide +kernel

-- Moving just the other copy of a label out of training makes both copies singletons.
example : singletonQueries label db {0, 2} = {0} ∧
    singletonQueries label db {0, 2, 3} = {0, 2, 3} := by decide +kernel

-- A one-fold split leaves training empty, as can an explicit empty reference.
example : trainingFold db (fun _ ↦ (0 : Fin 1)) 0 = ∅ ∧
    foldExpectedTaxonomy label db (fun _ ↦ (0 : Fin 1)) 0 = [] ∧
    expectedTaxonomy label ∅ (label 0) = [] := by decide +kernel

-- At depth zero the empty prefix is also the full label, with or without a training witness.
example : let root := fun _ : ℕ ↦ (#v[] : Vector ℕ 0)
    expectedTaxonomy root ∅ (root 0) = (root 0).toList ∧
    (¬ ∃ s ∈ (∅ : Finset ℕ), root s = root 0) ∧ supportedDepth root {1} (root 0) = 0 ∧
    expectedTaxonomy root {1} (root 0) = [] ∧ (root 1).toList.take 1 = (root 0).toList.take 1 := by
  decide +kernel

-- Both groups are split as evenly as their multiplicities permit; lumping the database
-- into one of the same two folds does not satisfy that stratification.
example : Stratified db (fun s ↦ decide (s < 2)) fold ∧
    ¬ Stratified db (fun s ↦ decide (s < 2)) (fun _ ↦ (0 : Fin 2)) := by
  unfold Stratified
  decide +kernel

-- Even among splits stratified by full label, fold count alone does not order the depths.
-- In the three-fold split, the nearest neighbor (carrying a different full label) is held
-- out with the query; the two-fold split puts it in training.
private def group (s : ℕ) : Fin 4 :=
  if s < 2 then 0 else if s < 4 then 1 else if s = 4 then 2 else 3
private def balancedLabel (s : ℕ) : Vector ℕ 2 :=
  if s < 2 then #v[1, 2] else if s < 4 then #v[1, 3] else if s = 4 then #v[7, 1] else #v[7, 2]
private def six : Finset ℕ := {0, 1, 2, 3, 4, 5}
private def twoFolds (s : ℕ) : Fin 2 := if s % 2 = 0 then 0 else 1
private def threeFolds (s : ℕ) : Fin 3 :=
  if s = 0 ∨ s = 2 then 0 else if s = 1 ∨ s = 3 then 1 else 2

example : Stratified six group twoFolds ∧ Stratified six group threeFolds ∧
    foldExpectedTaxonomy balancedLabel six threeFolds 4 = [] ∧
    foldExpectedTaxonomy balancedLabel six twoFolds 4 = [7] := by
  unfold Stratified
  decide +kernel

private def prediction : ℕ → List ℕ
  | 0 => [1, 2]
  | 1 => [1]
  | 2 => [8, 9, 3]
  | s => (label s).toList

-- The true but unsupported third rank is an overcall, not a true positive. It makes no
-- difference at rank two. Conversely, stopping at the expected clade is correct at rank three.
example : let e := foldExpectedTaxonomy label db fold 0
    outcomeAtRank (2 : Fin 3) e (label 0).toList = some .overclassified ∧
    outcomeAtRank (1 : Fin 3) e (label 0).toList = some .correct ∧
    outcomeAtRank (2 : Fin 3) e (prediction 0) = some .correct ∧
    outcomeAtRank (2 : Fin 3) e [1] = some .underclassified ∧
    outcomeAtRank (2 : Fin 3) e [8, 2] = some .misclassified := by decide +kernel

-- Record 4 has no represented first rank and is excluded at every rank. Of the four remaining
-- predictions, rank three has two exact calls, one underclassification and one wrong branch.
example : let c := rankCounts label db fold prediction 2
    c = ⟨2, 1, 2⟩ ∧ c.precision = 2 / 3 ∧ c.recall = 1 / 2 ∧ c.fMeasure = 4 / 7 ∧
    rankCounts label db fold prediction 0 = ⟨3, 1, 1⟩ := by decide +kernel

-- Replacing one correct supported stop by its full, too-deep path converts a TP into FP + FN.
example : rankCounts label db fold (fun s ↦ if s = 0 then (label s).toList else prediction s) 2 =
    ⟨1, 2, 3⟩ := by decide +kernel

-- Two balanced folds of A,A,B,C: each A has a match, but B and C have no represented first
-- rank. Abstentions on B and C earn nothing, and guesses there incur no false positives.
private def four : Finset ℕ := {0, 1, 2, 3}
private def fourLabels (s : ℕ) : Vector ℕ 1 := #v[if s < 2 then 0 else s]

example : heldOut four twoFolds 0 = {0, 2} ∧ heldOut four twoFolds 1 = {1, 3} ∧
    foldExpectedTaxonomy fourLabels four twoFolds 2 = [] ∧
    foldExpectedTaxonomy fourLabels four twoFolds 3 = [] ∧
    outcomeAtRank (0 : Fin 1) ([] : List ℕ) [] = none ∧
    outcomeAtRank (0 : Fin 1) ([] : List ℕ) [2] = none := by decide +kernel

example : let abstain := rankCounts fourLabels four twoFolds (fun _ ↦ []) 0
    abstain = ⟨0, 0, 2⟩ ∧ abstain.fMeasure = 0 ∧
    rankCounts fourLabels four twoFolds (fun s ↦ if s = 0 then [0] else []) 0 = ⟨1, 0, 1⟩ ∧
    rankCounts fourLabels four twoFolds (fun s ↦ if s = 1 then [] else (fourLabels s).toList) 0 =
      ⟨1, 0, 1⟩ := by decide +kernel

-- No observations: the three count denominators or harmonic-mean denominator can vanish.
example : let c := rankCounts label ∅ fold prediction 2
    c = ⟨0, 0, 0⟩ ∧ c.precision = 0 ∧ c.recall = 0 ∧ c.fMeasure = 0 := by decide +kernel

-- Group frequencies count records, not distinct labels. One first-rank clade occurs four times.
example : groupFrequency db (fun s ↦ (label s).toList.take 1) [1] = 4 / 5 := by
  have h : (db.filter fun s ↦ (label s).toList.take 1 = [1]).card = 4 := by decide +kernel
  rw [groupFrequency, h, show db.card = 5 by decide +kernel]
  norm_num

-- The natural-log convention gives log 2, not one bit, on two equiprobable labels.
example : empiricalEntropy ({0, 1} : Finset ℕ) id = Real.log 2 := by
  simp [empiricalEntropy, groupFrequency, Finset.filter_eq', one_div, Real.log_inv]
  ring

example : empiricalEntropy db (fun _ ↦ (1 : ℕ)) = 0 := empiricalEntropy_const _ _

end CSLibExt.Bioinformatics.TaxonomicEvaluation.Tests
