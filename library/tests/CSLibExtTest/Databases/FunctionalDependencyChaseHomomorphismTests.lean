/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FunctionalDependencyChaseHomomorphism

/-! # A fixed chase map on a unary relation -/

namespace Cslib.Databases.FDChaseHomomorphismTests

open FDChase

private abbrev schema : RelationalSchema where
  Name := Unit
  Attr _ := Unit

private abbrev row (x : Bool ⊕ ℕ) : Unit → Bool ⊕ ℕ := fun _ => x

private def input : AtomSet schema Bool ℕ where
  val _ := {row (.inr 0), row (.inl true)}
  property _ := (Set.finite_singleton _).insert _

-- The empty determinant forces all rows to agree in the only column.
private def deps : (R : schema.Name) → Set (FD (schema.Attr R)) :=
  fun _ => {⟨∅, {()}⟩}

private theorem finiteDeps : (⋃ R, Sigma.mk R '' deps R).Finite :=
  Set.finite_iUnion fun _ => (Set.finite_singleton _).image _

private abbrev action : ℕ × (Bool ⊕ ℕ) := (0, .inl true)

private theorem first {p} : Step deps input p ↔ p = some action := by
  constructor
  · rintro ⟨_, _, _, _, _, u, hu, v, hv, _, ne, rfl⟩
    simp only [input, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (ne rfl).elim
    · rfl
    · rfl
    · exact (ne rfl).elim
  · rintro rfl
    exact ⟨(), ⟨∅, {()}⟩, rfl, (), by simp, row (.inr 0), .inl rfl, row (.inl true),
      .inr rfl, by simp, by decide, rfl⟩

private def output := mapTerms (replace action) input

private theorem saturated : ¬ ∃ p, Step deps output p := by
  rintro ⟨_, _, _, _, _, _, _, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, _, ne, _⟩
  apply ne
  simp only [input, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rfl

private def oneStep : Sequence deps input where
  replacements := [action]
  outcome := some output
  run := .next (first.mpr rfl) (.nil _)
  saturated := by rintro _ ⟨⟩; exact saturated

private theorem forced (s : Sequence deps input) :
    s.replacements = [action] ∧ s.outcome = some output := by
  obtain ⟨ps, o, run, sat⟩ := s
  change ps = [action] ∧ o = some output
  cases run with
  | nil => exact (sat _ rfl ⟨_, first.mpr rfl⟩).elim
  | fail h => cases first.mp h
  | next h rest =>
    cases first.mp h
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | fail h => exact (saturated ⟨_, h⟩).elim
    | next h _ => exact (saturated ⟨_, h⟩).elim

private theorem unique : ∃! o, ∃ s : Sequence deps input, s.outcome = o := by
  refine ⟨some output, ⟨oneStep, rfl⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (forced s).2

private theorem success : result unique ≠ none := by
  rw [result_eq_outcome unique oneStep]
  exact Option.some_ne_none _

example : mapTerms (hom finiteDeps unique success) input = output :=
  Option.some.inj ((map_hom finiteDeps unique success).trans (result_eq_outcome unique oneStep))

-- The selected sequence replaces variable 0 and fixes variable 7, absent from the input.
example : hom finiteDeps unique success (.inr 0) = .inl true ∧
    hom finiteDeps unique success (.inr 7) = .inr 7 := by
  unfold hom
  rw [Sequence.hom_apply, Sequence.hom_apply, (forced _).1]
  exact ⟨rfl, rfl⟩

end Cslib.Databases.FDChaseHomomorphismTests
