/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnificationWithCommutativeOperators
import CSLibExt.Computability.Complexity.Consequences
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-! # Tests for the NP-completeness of UNIFICATION WITH COMMUTATIVE OPERATORS -/

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.UnificationWithCommutativeOperators

-- The theorem is the library's notion of NP-completeness.
example : NPComplete unificationWithCommutativeOperatorsDec :=
  unificationWithCommutativeOperators_npComplete

example (h : unificationWithCommutativeOperatorsDec ∈ P) : P = NP :=
  NPComplete.P_eq_NP unificationWithCommutativeOperators_npComplete h

-- One reduction from 3SAT accepts the empty formula and rejects an empty clause and a malformed
-- bit string.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    unificationWithCommutativeOperatorsDec (f (encodeCNF [])) = true ∧
    unificationWithCommutativeOperatorsDec (f (encodeCNF [[]])) = false ∧
    unificationWithCommutativeOperatorsDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := unificationWithCommutativeOperators_npComplete.2 _ sat3Dec_npComplete.1
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, sat3Dec, decide_eq_true_eq]
    exact ⟨[], rfl, rfl, fun _ => false, by simp⟩
  · rw [← h, sat3Dec, decide_eq_false_iff_not]
    rintro ⟨φ, he, _, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] List.mem_cons_self
  · rw [← h, sat3Dec, decide_eq_false_iff_not]
    exact fun ⟨φ, he, _⟩ => encodeCNF_ne_nil φ he
