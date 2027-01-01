/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.UnionQueryHomomorphisms

/-!
# Tests for unions of conjunctive queries under database homomorphisms

* An answer that comes from a disjunct with an equality atom is carried along a map that moves it.
* The constant of an equality atom has to be fixed.
* An equality atom may use a constant outside the active domain, and two equality atoms may
  contradict each other.
* Without equality atoms the answers are those of `uanswers`.
* The query `x = c ∧ ¬R(c)` is not preserved over a schema with a second relation.
-/

namespace CSLibExtTest.Databases.UnionQueryHomomorphismsTests

open Cslib.Databases.ConjunctiveQueries (DB)
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- `Answer(x) :- R₀(x, 7)` or `Answer(x) :- R₁(x, y), y = 5`. -/
private def union : List EqualityQuery :=
  [(⟨[.var 0], [(0, [.var 0, .const 7])]⟩, []),
   (⟨[.var 0], [(1, [.var 0, .var 1])]⟩, [(1, 5)])]

private def source : DB := fun r => if r = 1 then {[1, 5]} else ∅

private def target : DB := fun r => if r = 1 then {[9, 5]} else ∅

private theorem mem_domain_source (x : ℕ) :
    x ∈ databaseActiveDomain source ↔ x = 1 ∨ x = 5 := by
  constructor
  · rintro ⟨r, row, hrow, hx⟩
    by_cases hr : r = 1
    · simp_all [source]
    · simp [source, hr] at hrow
  · intro hx
    exact ⟨1, [1, 5], by simp [source], by simpa using hx⟩

private theorem mem_domain_target (x : ℕ) :
    x ∈ databaseActiveDomain target ↔ x = 9 ∨ x = 5 := by
  constructor
  · rintro ⟨r, row, hrow, hx⟩
    by_cases hr : r = 1
    · simp_all [target]
    · simp [target, hr] at hrow
  · intro hx
    exact ⟨1, [9, 5], by simp [target], by simpa using hx⟩

-- The answer `(1)` comes from the second disjunct, whose constant `5` the map fixes.
example : [9] ∈ equalityUnionAnswers target union := by
  refine mem_equalityUnionAnswers_of_databaseHom union source target [1] [9] ?_ ?_
  · refine ⟨rfl, by simp [mem_domain_source], by simp [mem_domain_target],
      fun x => if x = 1 then 9 else x, ?_, ?_, ?_, rfl⟩
    · intro x hx
      rcases (mem_domain_source x).mp hx with rfl | rfl <;> simp [mem_domain_target]
    · intro c hc hcD
      rcases (mem_domain_source c).mp hcD with rfl | rfl
      · simp [union, EqualityQuery.consts, Query.consts, Term.consts] at hc
      · rfl
    · intro r row hrow
      by_cases hr : r = 1
      · simp_all [source, target]
      · simp [source, hr] at hrow
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      fun v => if v = 0 then 1 else 5, by simp [Satisfies, source, Term.eval], by simp, rfl⟩

/-- `Answer(x) :- R₀(x), x = 5`. -/
private def pinned : EqualityQuery := (⟨[.var 0], [(0, [.var 0])]⟩, [(0, 5)])

private def single (c : ℕ) : DB := fun r => if r = 0 then {[c]} else ∅

private theorem mem_domain_single (c x : ℕ) :
    x ∈ databaseActiveDomain (single c) ↔ x = c := by
  constructor
  · rintro ⟨r, row, hrow, hx⟩
    by_cases hr : r = 0
    · simp_all [single]
    · simp [single, hr] at hrow
  · rintro rfl
    exact ⟨0, [x], by simp [single], by simp⟩

-- A map that moves the constant of an equality atom does not preserve the answers.
example : DatabaseHom ∅ (single 5) (single 6) [5] [6] ∧
    [5] ∈ equalityUnionAnswers (single 5) [pinned] ∧
    [6] ∉ equalityUnionAnswers (single 6) [pinned] := by
  refine ⟨⟨rfl, by simp [mem_domain_single], by simp [mem_domain_single], fun _ => 6, ?_, by simp,
    ?_, rfl⟩, ?_, ?_⟩
  · intro x _
    exact (mem_domain_single 6 6).mpr rfl
  · intro r row hrow
    by_cases hr : r = 0
    · simp_all [single]
    · simp [single, hr] at hrow
  · exact ⟨_, List.mem_singleton_self _, fun _ => 5, by simp [Satisfies, pinned, single, Term.eval],
      by simp [pinned], rfl⟩
  · rintro ⟨q, hq, σ, _, heq, hhead⟩
    obtain rfl := List.mem_singleton.mp hq
    have h5 : σ 0 = 5 := heq (0, 5) (by simp [pinned])
    have h6 : σ 0 = 6 := by simpa [pinned, Term.eval] using hhead
    omega

-- The Boolean query `R₀(x), y = 8` holds although `8` is not in the active domain.
example : [] ∈ EqualityQuery.answers (single 5) (⟨[], [(0, [.var 0])]⟩, [(1, 8)]) ∧
    8 ∉ databaseActiveDomain (single 5) :=
  ⟨⟨fun v => if v = 0 then 5 else 8, by simp [Satisfies, single, Term.eval], by simp, rfl⟩,
    by simp [mem_domain_single]⟩

-- Two equality atoms can contradict each other: `R₀(x), x = 1, x = 2` has no answer.
example (D : DB) : EqualityQuery.answers D (⟨[], [(0, [.var 0])]⟩, [(0, 1), (0, 2)]) = ∅ := by
  ext t
  simp only [EqualityQuery.answers, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨σ, _, heq, _⟩
  have h1 : σ 0 = 1 := heq (0, 1) (by simp)
  have h2 : σ 0 = 2 := heq (0, 2) (by simp)
  omega

-- Without equality atoms, the answers are those of a union of conjunctive queries.
example (D : DB) (U : List Query) :
    equalityUnionAnswers D (U.map fun q => (q, [])) = uanswers D U := by
  ext t
  simp [equalityUnionAnswers, uanswers, EqualityQuery.answers, answers]

-- Over a schema with a second unary relation, `x = 5 ∧ ¬R₀(5)` is not preserved: add the fact
-- `R₀(5)` to a database whose only fact is `R₁(5)`.
example : DatabaseHom {5} (fun r => if r = 1 then {[5]} else ∅)
      (fun r => if r = 0 ∨ r = 1 then {[5]} else ∅) [5] [5] ∧
    [5] ∈ negatedFactAnswers 0 5 (fun r => if r = 1 then {[5]} else ∅) ∧
    [5] ∉ negatedFactAnswers 0 5 (fun r => if r = 0 ∨ r = 1 then {[5]} else ∅) := by
  have hsub (r : ℕ) (row : List ℕ) (hrow : row ∈ (if r = 1 then {[5]} else ∅ : Finset (List ℕ))) :
      row ∈ (if r = 0 ∨ r = 1 then {[5]} else ∅ : Finset (List ℕ)) := by
    by_cases hr : r = 1
    · simpa [hr] using hrow
    · simp [hr] at hrow
  refine ⟨⟨rfl, ?_, ?_, id, ?_, fun _ _ _ => rfl, ?_, rfl⟩, ⟨5, rfl, rfl, by simp⟩, ?_⟩
  · intro x hx
    exact ⟨1, [5], by simp, hx⟩
  · intro x hx
    exact ⟨1, [5], by simp, hx⟩
  · rintro x ⟨r, row, hrow, hx⟩
    exact ⟨r, row, hsub r row hrow, hx⟩
  · intro r row hrow
    simpa using hsub r row hrow
  · rintro ⟨_, _, _, h⟩
    exact h (by simp)

end CSLibExtTest.Databases.UnionQueryHomomorphismsTests
