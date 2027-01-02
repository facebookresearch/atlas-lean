/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ExactLearning.ObservationTable

/-!
# Tests for observation tables

* The table over the alphabet `Bool` with $S = E = \{\varepsilon\}$, whose entries (at the words
  $\varepsilon$, `[false]` and `[true]`) are all $0$, is an observation table, and it records
  observations of the empty language.
* A table recording observations of a language has the value $1$ exactly at the words of its
  domain that lie in the language.
-/

namespace CSLibExtTest.MachineLearning.ExactLearning

open Cslib.MachineLearning.ExactLearning

-- The smallest observation table over `Bool`: $S = E = \{\varepsilon\}$, so `T` is defined at
-- `[]`, `[false]` and `[true]`, here all `false`.
private def trivialTable : ObservationTable Bool where
  S := {[]}
  E := {[]}
  S_nonempty := Finset.singleton_nonempty _
  S_isPrefixClosed := by
    intro w hw u hu
    simp only [Finset.coe_singleton] at hw ⊢
    subst hw
    exact List.prefix_nil.mp hu
  E_nonempty := Finset.singleton_nonempty _
  E_suffixClosed := by
    intro x y h
    simp only [Finset.mem_singleton, List.append_eq_nil_iff] at h ⊢
    exact h.2
  T := fun _ => false

-- This table records observations of the empty language, which is regular: a one-state
-- automaton with no accepting state accepts no word.
example : trivialTable.RecordsObservationsOf (0 : Language Bool) := by
  refine ⟨⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, ?_⟩, fun w => ?_⟩
  · ext w
    simp [DFA.mem_accepts, Language.notMem_zero]
  · simp [trivialTable, Language.notMem_zero]

-- A table recording observations of `U` has the value `true` exactly at the words of its domain
-- that lie in `U`.
example {α : Type*} (O : ObservationTable α) (U : Language α)
    (h : O.RecordsObservationsOf U) (w) : O.T w = true ↔ w.1 ∈ U :=
  h.2 w
