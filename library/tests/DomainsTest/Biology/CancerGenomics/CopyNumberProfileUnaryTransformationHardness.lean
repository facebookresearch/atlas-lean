/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsExactCoverBy3SetsMemNP
import Domains.Biology.CancerGenomics.CopyNumberProfileUnaryTransformationHardness

/-!
# Tests for the unary copy-number profile transformation problem

* **Encoding.** The bits of the instance `((1), (1), 0)`, and a bit string that encodes no instance.
* **Budget.** `((2, 3, 4), (1, 1, 1), k)` is accepted for `k = 3` and rejected for `k = 2`, for each
  choice of the two restrictions.
* **Restrictions.** `((1), (0), 1)` is accepted exactly when null positions are allowed, and
  `((1), (2), 1)` exactly when amplifications are.
* **Dimensions.** Empty profiles and profiles of different dimensions are rejected.
* **Hardness.** The reduction that the theorem supplies maps an instance of EXACT COVER BY 3-SETS
  with a cover to an accepted instance, and one without a cover to a rejected instance.
-/

namespace DomainsTest.Biology.CancerGenomics.CopyNumberProfileUnaryTransformationHardness

open Domains.Biology.CancerGenomics.CopyNumberProfileTransformation
open WantedExt.Biology.CopyNumberProfileWanted
open MetaMathlibExt.BitstringEncoding

-- The instance `(u, v, k)` with its numbers in unary.
private def unaryBits (i : List ℕ × List ℕ × ℕ) : List Bool :=
  letI : MetaMathlibExt.BitstringEncoding ℕ := { toEncoding := Computability.unaryEncodingNat }
  bitEncode i

private theorem problem_unaryBits (f : CostFunction) (positiveOnly deletionsOnly : Bool)
    (u v : List ℕ) (k : ℕ) :
    unaryTransformationProblem f positiveOnly deletionsOnly (unaryBits (u, v, k)) = true ↔
      0 < u.length ∧ u.length = v.length ∧ (positiveOnly = true → ∀ c ∈ u ++ v, 0 < c) ∧
        distance (fun x => if deletionsOnly = true ∧ 0 ≤ x.2 then ⊤ else f x)
          (fun i : Fin u.length => u.getD i 0) (fun i => v.getD i 0) ≤ (k : ℕ∞) := by
  simp only [unaryTransformationProblem, unaryBits, bitDecode_bitEncode, decide_eq_true_eq]

/-! ### Encoding -/

-- Each number `1` is the bit string `(true)`, framed once in its list and once more in the pair.
example : unaryBits ([1], [1], 0) =
    [true, true, true, true, true, false, false, true, true, true, true, true, false, false] := by
  decide

example : unaryTransformationProblem any false false [true] = false := rfl

/-! ### Budget -/

private theorem isUnitCost_restricted (deletionsOnly : Bool) :
    IsUnitCost fun x => if deletionsOnly = true ∧ 0 ≤ x.2 then ⊤ else any x := fun c δ => by
  dsimp only
  split_ifs
  exacts [Or.inr rfl, Or.inl rfl]

example (positiveOnly deletionsOnly : Bool) :
    unaryTransformationProblem any positiveOnly deletionsOnly
      (unaryBits ([2, 3, 4], [1, 1, 1], 3)) = true := by
  refine (problem_unaryBits _ _ _ _ _ _).2 ⟨by decide, rfl, fun _ => by decide, ?_⟩
  refine iInf₂_le_of_le [⟨0, 2, -1, by decide, by decide⟩, ⟨1, 2, -1, by decide, by decide⟩,
    ⟨2, 2, -1, by decide, by decide⟩] (by decide) ?_
  simp only [seqCost_cons, seqCost_nil, eventCost, any, show ¬(0 : ℤ) ≤ -1 by decide, and_false,
    ↓reduceIte]
  decide

example (positiveOnly deletionsOnly : Bool) :
    unaryTransformationProblem any positiveOnly deletionsOnly
      (unaryBits ([2, 3, 4], [1, 1, 1], 2)) = false := by
  rw [Bool.eq_false_iff, ne_eq, problem_unaryBits]
  rintro ⟨-, -, -, h⟩
  have hv : NoNullPosition (fun i : Fin 3 => [1, 1, 1].getD i 0) := by
    unfold NoNullPosition
    decide
  have hs : IsStaircase (difference (fun i : Fin 3 => [2, 3, 4].getD i 0)
      fun i => [1, 1, 1].getD i 0) 0 2 :=
    ⟨by decide, by decide, fun x _ y _ => by revert x y; decide⟩
  have := (le_distance_of_isStaircase (isUnitCost_restricted deletionsOnly) hv hs).trans h
  exact absurd this (by decide)

/-! ### Restrictions -/

example (positiveOnly deletionsOnly : Bool) :
    unaryTransformationProblem any positiveOnly deletionsOnly (unaryBits ([1], [0], 1)) =
      !positiveOnly := by
  rw [Bool.eq_iff_iff, problem_unaryBits]
  constructor
  · rintro ⟨-, -, h, -⟩
    cases positiveOnly
    · rfl
    · exact absurd (h rfl 0 (by decide)) (by decide)
  · intro h
    refine ⟨by decide, rfl, fun hp => by simp [hp] at h, ?_⟩
    refine iInf₂_le_of_le [⟨0, 0, -1, by decide, by decide⟩] (by decide) ?_
    simp [eventCost, any]

example (positiveOnly deletionsOnly : Bool) :
    unaryTransformationProblem any positiveOnly deletionsOnly (unaryBits ([1], [2], 1)) =
      !deletionsOnly := by
  rw [Bool.eq_iff_iff, problem_unaryBits]
  constructor
  · rintro ⟨-, -, -, h⟩
    cases deletionsOnly
    · rfl
    obtain ⟨E, hE, hcost⟩ := exists_seqCost_eq_distance
      (fun x => if true = true ∧ 0 ≤ x.2 then ⊤ else any x)
      (u := fun i : Fin 1 => [1].getD i 0) (v := fun i => [2].getD i 0)
      ⟨[⟨0, 0, 1, by decide, by decide⟩], by decide⟩
    have h' := hcost.le.trans h
    have hlen : E.length ≤ 1 := by
      exact_mod_cast (length_le_seqCost (isUnitCost_restricted true) _ E).trans h'
    match E with
    | [] => exact absurd (congrFun hE 0) (by decide)
    | [e] =>
      have hδ := congrFun hE 0
      have ha : e.Affects 0 := ⟨by omega, by omega⟩
      simp [Event.apply, ha] at hδ
      have hδ' : 0 ≤ e.δ := by omega
      simp [eventCost, hδ', Finset.sup_const (Finset.nonempty_Icc.2 e.s_le_t)] at h'
  · intro h
    refine ⟨by decide, rfl, fun _ => by decide, ?_⟩
    refine iInf₂_le_of_le [⟨0, 0, 1, by decide, by decide⟩] (by decide) ?_
    simp_all [eventCost, any]

/-! ### Dimensions -/

example (positiveOnly deletionsOnly : Bool) :
    unaryTransformationProblem any positiveOnly deletionsOnly (unaryBits ([], [], 0)) = false := by
  rw [Bool.eq_false_iff, ne_eq, problem_unaryBits]
  exact fun h => absurd h.1 (by decide)

example (positiveOnly deletionsOnly : Bool) :
    unaryTransformationProblem any positiveOnly deletionsOnly (unaryBits ([1], [1, 1], 5)) =
      false := by
  rw [Bool.eq_false_iff, ne_eq, problem_unaryBits]
  exact fun h => absurd h.2.1 (by decide)

/-! ### Hardness -/

open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets in
example : ∃ g : List Bool → List Bool, Cslib.Complexity.IsPolyTime g ∧
    unaryTransformationProblem dbl true true
      (g (bitEncode ((1, [[0, 1, 2]]) : ExactCoverBy3SetsInstance))) = true ∧
    unaryTransformationProblem dbl true true
      (g (bitEncode ((2, [[0, 1, 2], [2, 3, 4]]) : ExactCoverBy3SetsInstance))) = false := by
  obtain ⟨g, hg, h⟩ := stronglyNPHard_transformation dbl isUnitCost_dbl isDeletionPermissive_dbl
    true true _ exactCoverBy3Sets_mem_NP
  refine ⟨g, hg, ?_, ?_⟩
  · rw [← h]
    simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by unfold WellFormed; decide, [[0, 1, 2]], List.Sublist.refl _, fun x hx => ?_⟩
    exact ⟨[0, 1, 2], by simpa using by omega, by simp⟩
  · rw [← h]
    simp only [exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    rintro ⟨-, sub, hsub, hcover⟩
    obtain ⟨s, ⟨hs, h₅⟩, -⟩ := hcover 5 (by decide)
    have := hsub.subset hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp at h₅

end DomainsTest.Biology.CancerGenomics.CopyNumberProfileUnaryTransformationHardness
