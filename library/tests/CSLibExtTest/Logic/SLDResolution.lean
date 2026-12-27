/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logic.SLDResolution

/-! # SLD derivations -/

namespace CSLibExtTest.Logic.SLDResolution

open Cslib.LogicProgramming.SLD

variable {L : FirstOrder.Language} (P : Set (Clause L)) (Q₀ : Query L)

/-- The empty derivation is an SLD derivation of every query. -/
example : Derivation P Q₀ [] := .nil

/-- The empty derivation ends at its initial query. -/
example : terminal Q₀ ([] : List (Step L)) = Q₀ := rfl

/-- The composed substitution of the empty derivation is the identity. -/
example : composedSubstitution ([] : List (Step L)) = FirstOrder.Language.Term.var := rfl

/-- A derivation extended by one step ends at that step's resulting query. -/
example (d : List (Step L)) (s : Step L) : terminal Q₀ (d ++ [s]) = s.after := by
  simp [terminal]

/-- The empty derivation is successful exactly for the empty query. -/
example : Successful P [] ([] : List (Step L)) := ⟨.nil, rfl⟩

/-- The computed instance of the empty derivation is the query itself. -/
example : computedInstance Q₀ ([] : List (Step L)) = Q₀.map fun a ↦ a.subst FirstOrder.Language.Term.var := rfl

/-- Every finite prefix of an infinite derivation is an SLD derivation. -/
example (d : ℕ → Step L) (h : InfiniteDerivation P Q₀ d) (n : ℕ) :
    Derivation P Q₀ ((List.range n).map d) := h n

/-- A failed derivation is an SLD derivation. -/
example (d : List (Step L)) (i : Fin (terminal Q₀ d).length) (h : Failed P Q₀ d i) :
    Derivation P Q₀ d := h.1

/-- The rule that always selects the first occurrence is the leftmost selection rule. -/
example : Leftmost P Q₀ fun _ _ hne ↦ ⟨0, List.length_pos_of_ne_nil hne⟩ :=
  fun _ _ _ ↦ rfl

end CSLibExtTest.Logic.SLDResolution
