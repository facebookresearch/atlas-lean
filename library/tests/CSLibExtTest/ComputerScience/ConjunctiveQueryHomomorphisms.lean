/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.ConjunctiveQueryHomomorphisms

/-!
# Tests of conjunctive query preservation

Concrete examples cover changing answers, repeated head variables, a fixed body constant,
a noninjective database map, and a satisfied Boolean query.
-/

namespace CSLibExtTest.ComputerScience.ConjunctiveQueryHomomorphisms

open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.ConjunctiveQueries.WithConstants

private def schema : Schema := ⟨{0}, fun _ => 3⟩

private def query : Query :=
  ⟨[.var 0, .var 0, .var 1], [(0, [.var 0, .var 1, .const 7])]⟩

private def booleanQuery : Query :=
  ⟨[], [(0, [.var 0, .var 1, .const 7])]⟩

private def source : DB := fun _ => {[1, 2, 7]}

private def target : DB := fun _ => {[9, 9, 7]}

private def transport (x : ℕ) : ℕ := if x = 7 then 7 else 9

private theorem source_domain (x : ℕ) :
    x ∈ databaseActiveDomain source ↔ x = 1 ∨ x = 2 ∨ x = 7 := by
  simp [databaseActiveDomain, source]

private theorem target_domain (x : ℕ) :
    x ∈ databaseActiveDomain target ↔ x = 9 ∨ x = 7 := by
  simp [databaseActiveDomain, target]

private theorem admissible : query.Admissible schema := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [query, schema, Term.isVar]

private theorem boolean_admissible : booleanQuery.Admissible schema := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> simp [booleanQuery, schema]

private theorem hom : DatabaseHom query.consts.toFinset source target
    [1, 1, 2] [9, 9, 9] := by
  refine ⟨rfl, ?_, ?_, transport, ?_, ?_, ?_, rfl⟩
  · simp [source_domain]
  · simp [target_domain]
  · intro x hx
    rw [source_domain] at hx
    rcases hx with rfl | rfl | rfl <;> simp [transport, target_domain]
  · intro c hc _
    have heq : c = 7 := by simpa [query, Query.consts, Term.consts] using hc
    subst c
    rfl
  · intro r row hrow
    have heq : row = [1, 2, 7] := Finset.mem_singleton.mp hrow
    subst row
    exact Finset.mem_singleton.mpr rfl

private theorem source_answer : [1, 1, 2] ∈ answers source query := by
  refine ⟨fun v => if v = 0 then 1 else 2, ?_, rfl⟩
  intro atom hatom
  have heq : atom = (0, [Term.var 0, Term.var 1, Term.const 7]) := by
    simpa [query] using hatom
  subst atom
  exact Finset.mem_singleton.mpr rfl

example : transport 1 = transport 2 ∧ (1 : ℕ) ≠ 2 := by decide

example : transport 7 = 7 := by decide

example : [9, 9, 9] ∈ answers target query := by
  exact mem_answers_of_databaseHom schema query admissible source target
    [1, 1, 2] [9, 9, 9] rfl hom source_answer

example : [] ∈ answers target booleanQuery := by
  have hhom : DatabaseHom booleanQuery.consts.toFinset source target [] [] := by
    obtain ⟨_, _, _, h, hmap, hconst, hfact, _⟩ := hom
    refine ⟨rfl, by simp, by simp, h, hmap, ?_, hfact, rfl⟩
    simpa [booleanQuery, query, Query.consts, Term.consts] using hconst
  have ha : [] ∈ answers source booleanQuery := by
    obtain ⟨σ, hσ, _⟩ := source_answer
    exact ⟨σ, hσ, rfl⟩
  exact mem_answers_of_databaseHom schema booleanQuery boolean_admissible
    source target [] [] rfl hhom ha

end CSLibExtTest.ComputerScience.ConjunctiveQueryHomomorphisms
