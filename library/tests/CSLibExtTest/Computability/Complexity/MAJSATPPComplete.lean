/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.MAJSATPPComplete

open Cslib.Logic.LegacyPL MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.MAJSATPPComplete

-- A missing pair frame is not the valid zero-variable empty formula.
example : majSatDec [] = false := rfl

example : majSatDec (bitEncode (([] : List Bool), ([] : CNF))) = true := by
  classical
  simp [majSatDec]

-- The negative literal on an out-of-range variable must not pass by reading false.
example : majSatDec (bitEncode (([] : List Bool), ([[(0, false)]] : CNF))) = false := by
  classical
  simp [majSatDec]

-- Exactly one of the two assignments satisfies this formula: a tie is rejected.
example : majSatDec (bitEncode ([false], ([[(0, true)]] : CNF))) = false := by
  classical
  let a : Fin 1 → Bool := fun _ => true
  have h : {r : Fin 1 → Bool | r 0 = true} = {a} := by
    ext r
    constructor
    · intro hr
      apply funext
      intro i
      exact Subsingleton.elim i 0 ▸ hr
    · rintro rfl
      rfl
  simp [majSatDec, h]

-- A nonconstant two-variable clause accepts three of the four assignments.
example : majSatDec (bitEncode ([false, false], ([[(0, true), (1, true)]] : CNF))) = true := by
  classical
  let s : Set (Fin 2 → Bool) := {r | r 0 = true ∨ r 1 = true}
  have hc : sᶜ = {fun _ => false} := by
    ext r
    change (¬ (r 0 = true ∨ r 1 = true)) ↔ r = _
    constructor
    · intro h
      funext i
      fin_cases i <;> simp_all
    · rintro rfl
      decide
  have hs := s.ncard_add_ncard_compl
  rw [hc, Set.ncard_singleton] at hs
  have hcard : s.ncard = 3 := by simpa using hs
  simpa [majSatDec, s] using (show 2 * s.ncard > 4 by omega)

example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (h : L ∈ Cslib.Complexity.Classes.PP) : Cslib.CookLevin.PolyManyOneRed L majSatDec :=
  majsat_pp_complete.2 L h
