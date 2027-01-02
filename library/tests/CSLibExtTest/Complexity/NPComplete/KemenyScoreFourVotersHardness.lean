/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KemenyScoreFourVotersHardness

/-!
# Boundary cases of the reduction to KEMENY SCORE with four voters
-/

open MetaMathlibExt.Complexity.NPComplete.KemenyScoreFourVoters
open MetaMathlibExt.Complexity.NPComplete.KemenyScore (KemenyScoreInstance KemenyScoreFeasible)
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∃ i : KemenyScoreInstance, bitDecode (f (encodeCNF [])) = some i ∧
      i.2.1.length = 4 ∧ KemenyScoreFeasible i) ∧
    kemenyScoreFourVotersDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → kemenyScoreFourVotersDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_kemenyScoreFourVoters
  refine ⟨f, hf, ?_, ?_, fun x hx => ?_⟩
  · have ha : kemenyScoreFourVotersDec (f (encodeCNF [])) = true := by
      rw [← h]
      exact ite_eq_left (show encodeCNF [] ∈ SATLang from ⟨[], rfl, fun _ => false, by simp⟩)
    unfold kemenyScoreFourVotersDec at ha
    split at ha
    · rename_i i hi
      classical
      obtain ⟨hw, hs⟩ := of_decide_eq_true ha
      exact ⟨i, hi, hw.2, hs⟩
    · contradiction
  · rw [← h]
    apply ite_eq_right
    rintro ⟨φ, he, v, hv⟩
    have := encodeCNF_injective he
    subst φ
    simpa using hv [] (by simp)
  · rw [← h]
    apply ite_eq_right
    rintro ⟨φ, rfl, _⟩
    simp at hx
