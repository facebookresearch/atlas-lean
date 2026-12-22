/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin.Tableau
import CSLibExtTest.Computability.Complexity.CookLevinSituationTests

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.Tableau

open Turing Cslib.Complexity.CookLevin.Situation MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tableau

/-! ### The bit layout of the canonical graph encoding -/

-- `6 = 110₂`, so the number part is `true, 0, true, 1, true, 1, false`.
example : (List.range 15).map (fun j => (bitEncode ((6, [true, false]) : ℕ × List Bool))[j]?) =
    (List.range 15).map (xLayout 6 [true, false]) := by decide

example : (List.range 15).map (xLayout 6 [true, false]) =
    [some true, some false, some true, some true, some true, some true, some false,
      some true, some true, some false, some true, some false, some false, none, none] := by
  decide

-- The empty graph on zero vertices: `0` has binary length `0`.
example : (List.range 4).map (fun j => (bitEncode ((0, []) : ℕ × List Bool))[j]?) =
    (List.range 4).map (xLayout 0 []) := by decide

example : (List.range 16).map
      (fun j => (bitEncode ((1, [false, true, true]) : ℕ × List Bool))[j]?) =
    (List.range 16).map (xLayout 1 [false, true, true]) := by decide

example : (bitEncode ((5, [true, true, false, true]) : ℕ × List Bool)).length = 19 := by
  rw [length_bitEncode_graph]; decide

-- Negative control: the layout differs from the one with the entries of `t` flipped.
example : xLayout 6 [true, false] 8 ≠ xLayout 6 [false, false] 8 := by decide

/-! ### The step constraint on the first Cook–Levin example machine

`exM` has window depth `6`; on its input of length `3`, stack cap `16` covers `T = 1`. -/

example : exE.code (initList exM [true, false, true]) = 3 := by
  rw [code_initList]; decide

example : exE.cell (initList exM [true, false, true]) 0 1 = 1 := by
  rw [cell_initList exE _ _ _ (by decide)]; decide

/-- The codes of the run satisfy the step constraint at time `0`. -/
example : StepOK exE 16 (fun t => exE.code (runI exM (initList exM [true, false, true]) t))
    (fun t => exE.cell (runI exM (initList exM [true, false, true]) t)) 0 :=
  tableau_complete exE [true, false, true] (T := 1) (by decide) 0 (by decide)

/-- Negative control: a tableau whose row `1` carries a wrong label code violates the step
constraint at time `0`. -/
example : ¬ StepOK exE 16
    (fun t => if t = 1 then 0 else exE.code (runI exM (initList exM [true, false, true]) t))
    (fun t => exE.cell (runI exM (initList exM [true, false, true]) t)) 0 := by
  intro h
  have hi := exE.sitIdx_spec (initList exM [true, false, true]) (exE.good_init _)
  have h1 := (h _ hi.1 (by exact hi.2.1) hi.2.2).1
  revert h1
  decide

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.Tableau
