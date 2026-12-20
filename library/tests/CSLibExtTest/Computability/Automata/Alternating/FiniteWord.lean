/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Alternating.FiniteWord

/-! # Finite-word alternating automata: trees, branching and initial states -/

namespace AlternatingFiniteTest

open Cslib.Automata AlternatingFinite

private def machine (f : PositiveFormula Bool) (final : Set Bool) : AlternatingFinite Bool Unit :=
  ⟨false, final, fun _ _ => f⟩

private theorem epsilonFinal : [] ∈ (machine (.const false) {false}).language :=
  ((machine (.const false) {false}).mem_language_iff []).mpr rfl

private theorem epsilonNonfinal : [] ∉ (machine (.const true) {true}).language := by
  intro h
  exact Bool.noConfusion (((machine (.const true) {true}).mem_language_iff []).mp h : false = true)

private theorem falseHasNoRun (w : List Unit) :
    IsEmpty ((machine (.const false) Set.univ).Run false (() :: w)) := by
  constructor
  intro r
  cases r with
  | branch _ _ _ valid _ => exact Bool.noConfusion valid

private theorem trueStopsBeforeEnd (w : List Unit) :
    ∃ r : (machine (.const true) ∅).Run false (() :: w), r.depth = 0 ∧ r.Accepting :=
  ((machine (.const true) ∅).exists_depth_eq_zero_accepting_iff false () w).mpr rfl

private theorem compoundStopsWithoutFinals (w : List Unit) :
    ∃ r : (machine (.or (.var true) (.const true)) ∅).Run false (() :: w),
      r.depth = 0 ∧ r.Accepting :=
  ((machine _ ∅).exists_depth_eq_zero_accepting_iff false () w).mpr (.inr rfl)

/-- The translation numbers each state by `index` and produces a negation-free formula. -/
private theorem toBooleanFormulaExample :
    ((PositiveFormula.var false).and (.const true)).toBooleanFormula
        (fun b : Bool => if b then (0 : Fin 2) else 1) =
      .and (.input 1) (.const true) :=
  rfl

private def both := PositiveFormula.and (.var false) (.var true)
private def either := PositiveFormula.or (.var false) (.var true)

private theorem onlyOneFinal :
    [()] ∉ (machine both {true}).language ∧ [()] ∈ (machine either {true}).language := by
  constructor
  · intro h
    exact Bool.noConfusion (((machine both {true}).mem_language_iff _).mp h).1
  · exact ((machine either {true}).mem_language_iff _).mpr (.inr rfl)

/-- Exhibit two distinctly labelled, final children; existential branching alone is not the model. -/
private def twoLeaves : (machine both Set.univ).Run false [()] :=
  let label (i : Fin 2) := decide (i = 1)
  .branch 2 (by decide) label ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩ (fun i => .leaf (label i))

private theorem twoLeavesAccept : twoLeaves.Accepting ∧ twoLeaves.arity = 2 :=
  ⟨fun _ => Set.mem_univ _, rfl⟩

private theorem bothLabelsNecessary {k : ℕ} (label : Fin k → Bool)
    (valid : both.Satisfies (Set.range label)) : 2 ≤ k := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := valid
  have hne : i ≠ j := by
    rintro rfl
    simp_all
  by_contra! h
  exact hne (Fin.ext (by omega))

private def switchNFA (starts : Set Bool) : NFA Bool Bool where
  start := starts
  accept := {true}
  step q a := if a then { !q } else ∅

private theorem emptyStartRejects (w : List Bool) : w ∉ (ofNFA (switchNFA ∅)).language := by
  rw [language_ofNFA, NFA.accepts_iff_exists_path]
  rintro ⟨_, h, _⟩
  exact h

private theorem multipleStartEpsilon : [] ∈ (ofNFA (switchNFA Set.univ)).language := by
  apply ((ofNFA (switchNFA Set.univ)).mem_language_iff []).mpr
  exact (ofNFA_start_mem_final _).mpr ⟨true, Set.mem_univ _, rfl⟩

private theorem nonfinalStartEpsilon : [] ∉ (ofNFA (switchNFA {false})).language := by
  rw [language_ofNFA, NFA.accepts_eq_acceptsFrom_start, NFA.nil_mem_acceptsFrom]
  simp [switchNFA]

/-- Starting in `true` alone would lose this word: only the other start reaches the final state. -/
private theorem multipleStartLetter : [true] ∈ (ofNFA (switchNFA Set.univ)).language := by
  rw [language_ofNFA, NFA.accepts_eq_acceptsFrom_start, NFA.cons_mem_acceptsFrom,
    NFA.nil_mem_acceptsFrom]
  exact ⟨true, NFA.mem_stepSet.mpr ⟨false, Set.mem_univ _, rfl⟩, rfl⟩

private theorem noSuccessorRejects : [false] ∉ (ofNFA (switchNFA Set.univ)).language := by
  rw [language_ofNFA, NFA.accepts_eq_acceptsFrom_start, NFA.cons_mem_acceptsFrom,
    NFA.nil_mem_acceptsFrom]
  simp [NFA.mem_stepSet, switchNFA]

private theorem canCombineWithBounds (w : List Bool) (hw : w ∈ (switchNFA Set.univ).accepts) :
    ∃ r : (ofNFA (switchNFA Set.univ)).Run none w, r.Accepting ∧ r.depth ≤ w.length := by
  rw [← language_ofNFA] at hw
  obtain ⟨r, hr⟩ := hw
  exact ⟨r, hr, r.depth_le⟩

end AlternatingFiniteTest
