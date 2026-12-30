/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVotersMemNP

/-!
# CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS NP membership tests

The tests decide an instance where deleting two of five votes makes `0` the Condorcet winner, the
same votes with room for only one deletion, and the first instance with its bound written in a
second, noncanonical way. They extract the verifier that NP membership provides: it accepts a
short certificate for both encodings of the first instance and rejects every short certificate
for the second.

The decidability instance, `majority_iff`, `feasible_iff`, the instances `votes`, `yes` and `no`,
and the proofs of `yes_accepted` and `no_rejected` are copied or adapted from the private ones of
`CSLibExtTest.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVotersDefs`, and the
closing example follows the one of
`CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVotersMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVoters
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)
open MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters
  (IsCondorcetWinner profile voteOrder)

private instance (m : ℕ) (v : List ℕ) (a b : Fin m) : Decidable ((voteOrder v).lt a b) :=
  inferInstanceAs (Decidable (v.idxOf (a : ℕ) < v.idxOf (b : ℕ) ∨
    (v.idxOf (a : ℕ) = v.idxOf (b : ℕ) ∧ (a : ℕ) < b)))

-- Pairwise majority as a computable count of supporting votes.
private theorem majority_iff (m : ℕ) (E : List (List ℕ)) (a b : Fin m) :
    MajorityPrefers (profile m E) a b ↔ E.length <
      2 * (Finset.univ.filter fun j : Fin E.length => (voteOrder (m := m) E[j]).lt a b).card := by
  simp only [MajorityPrefers, supporters, profile, Fintype.card_fin]
  exact Iff.of_eq (congrArg (fun s : Finset (Fin E.length) => E.length < 2 * s.card)
    (Finset.filter_congr_decidable _ _ _))

-- Feasibility ranges over the finitely many sublists of the votes.
private theorem feasible_iff (i : CondorcetConstructiveControlByDeletingVotersInstance) :
    CondorcetConstructiveControlByDeletingVotersFeasible i ↔ ∃ V' ∈ i.2.1.sublists,
      i.2.1.length ≤ V'.length + i.2.2.2 ∧ ∀ a d : Fin i.1, (a : ℕ) = i.2.2.1 → d ≠ a →
        V'.length < 2 * (Finset.univ.filter fun j : Fin V'.length =>
          (voteOrder (m := i.1) V'[j]).lt a d).card := by
  simp only [CondorcetConstructiveControlByDeletingVotersFeasible, List.mem_sublists,
    IsCondorcetWinner, majority_iff]

-- Five votes; `0` beats `1` in only two of them.
private abbrev votes : List (List ℕ) := [[0, 1, 2], [0, 2, 1], [1, 2, 0], [2, 1, 0], [1, 0, 2]]

-- Deleting up to two votes: deleting `1 2 0` and `1 0 2` makes `0` the Condorcet winner.
private abbrev yes : CondorcetConstructiveControlByDeletingVotersInstance := (3, votes, 0, 2)

-- Deleting at most one vote leaves at least four, of which `0` beats `1` in at most two.
private abbrev no : CondorcetConstructiveControlByDeletingVotersInstance := (3, votes, 0, 1)

-- The encoding of `yes` with the bound `2` written as the noncanonical payload `[false]`.
private def yes' : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode votes) ++ (delimit (bitEncode (0 : ℕ)) ++
    [false]))

private theorem yes_accepted :
    condorcetConstructiveControlByDeletingVotersDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  have hf : CondorcetConstructiveControlByDeletingVotersFeasible yes := by
    refine ⟨[[0, 1, 2], [0, 2, 1], [2, 1, 0]], by decide, by decide, ?_⟩
    unfold IsCondorcetWinner
    simp only [majority_iff]
    decide
  simp [condorcetConstructiveControlByDeletingVotersDec, bitDecode_bitEncode, hw, hf]

private theorem yes'_eq : yes' ≠ bitEncode yes ∧
    bitDecode (α := CondorcetConstructiveControlByDeletingVotersInstance) yes' = some yes :=
  ⟨by decide, rfl⟩

private theorem yes'_accepted : condorcetConstructiveControlByDeletingVotersDec yes' = true := by
  have h := yes_accepted
  simp only [condorcetConstructiveControlByDeletingVotersDec, bitDecode_bitEncode] at h ⊢
  rw [yes'_eq.2]
  exact h

private theorem no_rejected :
    condorcetConstructiveControlByDeletingVotersDec (bitEncode no) = false := by
  have hf : ¬ CondorcetConstructiveControlByDeletingVotersFeasible no := by
    rw [feasible_iff]
    decide
  simp [condorcetConstructiveControlByDeletingVotersDec, bitDecode_bitEncode, hf]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yes'.length ∧ R (yes', w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := condorcetConstructiveControlByDeletingVoters_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yes'_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVotersMemNP
