/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapley
public meta import CSLibExt.Algorithms.Lean.Matching.GaleShapley

/-!
A standalone downstream client of the published deferred-acceptance module. Number A,x by 0
and B,y by 1. A ranking maps *position* to partner. The second choice on either side is still
acceptable. Each stability check quantifies over all four pairs, including the assigned pairs.
-/
@[expose] public section

namespace MatchingMarketsCheckpoint
open Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable IsBlockingPair)

abbrev straight := Equiv.refl (Fin 2)
abbrev crossed := Equiv.swap (0 : Fin 2) 1
def applicants (i : Fin 2) : Equiv.Perm (Fin 2) := if i = 0 then straight else crossed
def programs (i : Fin 2) : Equiv.Perm (Fin 2) := if i = 0 then crossed else straight

/-- Applicant-proposing DA returns the straight bijection on these complete lists. -/
theorem applicant_proposing : gsMatching applicants programs = straight := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, gsMatching applicants programs i = straight i)

theorem program_proposing : (gsMatching programs applicants).symm = crossed := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ i, (gsMatching programs applicants).symm i = crossed i)

/-- Under the straight assignment no applicant strictly prefers any program to their partner. -/
theorem straight_no_applicant_gain (a p : Fin 2) :
    ¬ (mprefs applicants a).lt p (straight a) := by
  revert a p
  change ∀ a p : Fin 2, ¬ (applicants a).symm p < (applicants a).symm (straight a)
  decide +kernel

/-- Under the crossed assignment no program strictly prefers any applicant to its assignee. -/
theorem crossed_no_program_gain (a p : Fin 2) :
    ¬ (wprefs programs p).lt a (crossed.symm p) := by
  revert a p
  change ∀ a p : Fin 2, ¬ (programs p).symm a < (programs p).symm (crossed.symm p)
  decide +kernel

theorem no_blocking_pairs (a p : Fin 2) :
    ¬ IsBlockingPair (mprefs applicants) (wprefs programs) straight a p ∧
    ¬ IsBlockingPair (mprefs applicants) (wprefs programs) crossed a p :=
  ⟨fun h => straight_no_applicant_gain a p h.1, fun h => crossed_no_program_gain a p h.2⟩

theorem straight_stable : IsStable (mprefs applicants) (wprefs programs) straight :=
  fun a p => (no_blocking_pairs a p).1

theorem crossed_stable : IsStable (mprefs applicants) (wprefs programs) crossed :=
  fun a p => (no_blocking_pairs a p).2

theorem feasible_classification (μ : Equiv.Perm (Fin 2)) : μ = straight ∨ μ = crossed := by
  have cases2 (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  have distinct : μ 0 ≠ μ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (μ.injective h)
  rcases cases2 (μ 0) with h | h
  · left
    have k : μ 1 = 1 := (cases2 _).resolve_left (fun e => distinct (h.trans e.symm))
    apply Equiv.ext
    intro i
    rcases cases2 i with rfl | rfl <;> assumption
  · right
    have k : μ 1 = 0 := (cases2 _).resolve_right (fun e => distinct (h.trans e.symm))
    apply Equiv.ext
    intro i
    rcases cases2 i with rfl | rfl
    · simpa using h
    · simpa using k

theorem all_feasible_stable (μ : Equiv.Perm (Fin 2))
    : IsStable (mprefs applicants) (wprefs programs) μ := by
  rcases feasible_classification μ with rfl | rfl
  · exact straight_stable
  · exact crossed_stable

theorem opposite_interests :
    (∀ a, (mprefs applicants a).lt (straight a) (crossed a)) ∧
    (∀ p, (wprefs programs p).lt (crossed.symm p) (straight.symm p)) := by
  change (∀ a, (applicants a).symm (straight a) < (applicants a).symm (crossed a)) ∧
    (∀ p, (programs p).symm (crossed.symm p) < (programs p).symm (straight.symm p))
  decide +kernel

/-- All programs have different favorite applicants. Their first proposals give a genuine
3-cycle, whose inverse maps an applicant to a different index from the forward permutation. -/
def program3 (p : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 0 (p + 1)
def applicant3 (_ : Fin 3) : Equiv.Perm (Fin 3) := Equiv.refl _

theorem inversion_matters :
    (∀ p : Fin 3, gsMatching program3 applicant3 p = p + 1) ∧
    (∀ a : Fin 3, (gsMatching program3 applicant3).symm a = a + 2) ∧
    gsMatching program3 applicant3 0 ≠ (gsMatching program3 applicant3).symm 0 := by decide +kernel

#print axioms opposite_interests
#print axioms inversion_matters
#print axioms all_feasible_stable
#eval (List.finRange 2).map (gsMatching applicants programs)
#eval (List.finRange 2).map (gsMatching programs applicants).symm
#print axioms applicant_proposing
#print axioms program_proposing
#print axioms no_blocking_pairs
#print axioms straight_stable
#print axioms crossed_stable
#print axioms feasible_classification
end MatchingMarketsCheckpoint
