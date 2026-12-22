/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.DisjointURASeparation

/-!
# Verification Tests for Disjoint NRA Separation by No-Guessing URAs

End-to-end instantiation and type checks for `DisjointURASeparation`:
* 1-register no-guessing URA separation of `(lastColorLang .red, lastColorLang .blue)` over `(ℕ, =)`
  (`test_one_query_ura_separable`).
* Concrete witness words in `twoQueryRedOrLang` and `twoQueryBlueOrdLang`, forward no-guessing URA
  non-separability (`test_twoQuery_not_ura_separable`, `test_exists_disjoint_nra_not_ura_separable`),
  reverse 2-URA separability, and complement non-closure (`test_asymmetric_ura_and_compl`).
-/

@[expose] public section

namespace Cslib.Automata.Register.DisjointURASeparationTests

open Cslib.Language
open Cslib.Automata.Register.DisjointSeparation
open Cslib.Automata.Register.DisjointURANonSeparation

/-- The one-query disjoint NRA pair `(lastColorLang .red, lastColorLang .blue)` over `(ℕ, =)` is
separated by a 1-register no-guessing URA. -/
theorem test_one_query_ura_separable :
    ∃ L : Language (Label × ℕ), IsURARecognizable (eqStructure ℕ) L ∧
      (∀ w ∈ (lastColorLang .red : Language (Label × ℕ)), w ∈ L) ∧
      (∀ w ∈ (lastColorLang .blue : Language (Label × ℕ)), w ∉ L) :=
  exists_ura_separator_lastColorLang (eqStructure ℕ)

/-- Concrete positive witness words in `twoQueryRedOrLang` and `twoQueryBlueOrdLang` over `ℕ`. -/
theorem test_mem_twoQueryRedOrLang :
    [(TQLabel.red, (1 : ℕ)), (TQLabel.blue, 2), (TQLabel.q1, 1), (TQLabel.q2, 2)] ∈
      (twoQueryRedOrLang : Language (TQLabel × ℕ)) := by
  refine ⟨[(TQLabel.red, 1), (TQLabel.blue, 2)], 1, 2, rfl, ?_, Or.inl ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl rfl
    · rw [List.mem_singleton.mp hp']
      exact Or.inr rfl
  · exact ⟨[], [(TQLabel.blue, 2)], rfl, by simp⟩

theorem test_mem_twoQueryBlueOrdLang :
    [(TQLabel.blue, (1 : ℕ)), (TQLabel.blue, 2), (TQLabel.q1, 1), (TQLabel.q2, 2)] ∈
      (twoQueryBlueOrdLang : Language (TQLabel × ℕ)) := by
  refine ⟨[], [], [], 1, 2, rfl, ?_, ?_, ?_, by decide, by simp, by simp, by simp⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

/-- Both `twoQueryRedOrLang` and `twoQueryBlueOrdLang` are NRA-recognizable over `(ℕ, =)` and
disjoint, yet no no-guessing URA (with any number of registers and states) separates
`twoQueryRedOrLang` from `twoQueryBlueOrdLang`. -/
theorem test_twoQuery_not_ura_separable :
    IsOneNRARecognizable (eqStructure ℕ) (twoQueryRedOrLang : Language (TQLabel × ℕ)) ∧
    IsNRARecognizable (eqStructure ℕ) (twoQueryBlueOrdLang : Language (TQLabel × ℕ)) ∧
    (∀ w ∈ (twoQueryRedOrLang : Language (TQLabel × ℕ)),
      w ∉ (twoQueryBlueOrdLang : Language (TQLabel × ℕ))) ∧
    ¬ ∃ L : Language (TQLabel × ℕ),
        IsURARecognizable (eqStructure ℕ) L ∧
        (∀ w ∈ (twoQueryRedOrLang : Language (TQLabel × ℕ)), w ∈ L) ∧
        (∀ w ∈ (twoQueryBlueOrdLang : Language (TQLabel × ℕ)), w ∉ L) :=
  ⟨isOneNRARecognizable_twoQueryRedOrLang (eqStructure ℕ),
   isNRARecognizable_twoQueryBlueOrdLang (eqStructure ℕ),
   fun _ hw => disjoint_twoQueryLang hw,
   not_exists_ura_separator_twoQuery⟩

/-- Packaged existential counterexample over `(ℕ, =)` to disjoint NRA separation by no-guessing
URAs. -/
theorem test_exists_disjoint_nra_not_ura_separable :
    ∃ L₁ L₂ : Language (TQLabel × ℕ),
      IsOneNRARecognizable (eqStructure ℕ) L₁ ∧
      IsNRARecognizable (eqStructure ℕ) L₂ ∧
      (∀ w ∈ L₁, w ∉ L₂) ∧
      ¬ ∃ L : Language (TQLabel × ℕ),
          IsURARecognizable (eqStructure ℕ) L ∧
          (∀ w ∈ L₁, w ∈ L) ∧ (∀ w ∈ L₂, w ∉ L) :=
  exists_disjoint_nra_not_ura_separable (Atom := ℕ)

/-- Reverse `2`-`URA` separability (`twoQueryBlueOrdLang → twoQueryRedOrLang`) and failure of
complement closure for no-guessing `URA` over `(ℕ, =)`. -/
theorem test_asymmetric_ura_and_compl :
    (∃ L : Language (TQLabel × ℕ),
      IsURARecognizable (eqStructure ℕ) L ∧
      (∀ w ∈ (twoQueryBlueOrdLang : Language (TQLabel × ℕ)), w ∈ L) ∧
      (∀ w ∈ (twoQueryRedOrLang : Language (TQLabel × ℕ)), w ∉ L)) ∧
    ¬ IsURARecognizable (eqStructure ℕ)
      (twoQueryBlueOrdLang : Language (TQLabel × ℕ))ᶜ :=
  ⟨exists_ura_separator_twoQuery_reverse (eqStructure ℕ),
   not_isURARecognizable_compl_twoQueryBlueOrdLang⟩

end Cslib.Automata.Register.DisjointURASeparationTests
