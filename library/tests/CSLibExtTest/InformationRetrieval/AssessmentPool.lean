/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.AssessmentPool

/-!
# Assessment pool tests
-/

namespace Cslib.InformationRetrieval

private def rankings : Bool → Bool → List (Fin 4)
  | false, false => [0, 0, 1]
  | true, false => [0, 2]
  | false, true => [3]
  | true, true => []

/-- Repetition uses up both slots in the first list. The two systems share document 0. -/
example : assessmentPool rankings false 2 = {0, 2} := by decide

/-- A short list contributes all its documents for its own topic. -/
example : assessmentPool rankings true 2 = {3} := by decide

/-- Positive judgments alone count as relevant. Absent and negative judgments give the same
relevance decision but their recorded values differ. -/
example {N : ℕ} {Q : Type*} (T : TestCollection N Q) (q : Q) (d e : Fin N)
    (hd : T.qrels q d = none) (he : T.qrels q e = some false) :
    (∀ i, T.relevant q i ↔ T.qrels q i = some true) ∧ ¬T.relevant q d ∧
      ¬T.relevant q e ∧ T.qrels q d ≠ T.qrels q e :=
  ⟨T.relevant_iff q, T.not_relevant_of_unjudged q d hd,
    T.not_relevant_of_judged_nonrelevant q e he, by simp [hd, he]⟩

end Cslib.InformationRetrieval
