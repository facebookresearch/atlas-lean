/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.IntegralWitness
meta import CSLibExt.Complexity.IntegralWitness

/-! # Integer-only feasibility, signs and slacks, rational rows, and binary field boundaries -/
open Cslib.Complexity.IntegralWitness
-- -2x/3 ≤ -2 and x/5 ≤ 3/5 together force x = 3.
private def forced : System 2 1 := fun i f => match f with
  | none => if i = 0 then -2 else 3/5
  | some _ => if i = 0 then -2/3 else 1/5
#guard check forced (fun _ => 3)
#guard !(check forced (fun _ => 2))
#guard !(check forced (fun _ => 4))
#guard verify forced 2 [true,true,true]
#guard !(verify forced 2 [true,false,true])
#guard !(verify forced 2 [true,true,true,false])
private def negative : System 1 1 := fun _ j => match j with
  | none => -3/2 | some _ => 1
#guard verify negative 2 [false,true,false]  -- offset 4, so 010 codes -2
#guard !(verify negative 2 [true,true,false]) -- -1 fails the inequality
#guard !(verify negative 2 [false,false,false]) -- -4 satisfies the row but is out of field range
-- 2x=1 has a rational point but does not have an integer certificate.
private def fractionalOnly : System 2 1 := fun i j => match j with
  | none => if i = 0 then 1 else -1
  | some _ => if i = 0 then 2 else -2
example : ¬Feasible fractionalOnly := by
  rintro ⟨x,h⟩; have a := h 0; have b := h 1
  norm_num [fractionalOnly] at a b
  have h0 : 2*x 0 ≤ 1 := by exact_mod_cast a
  have h1 : 1 ≤ 2*x 0 := by exact_mod_cast b
  omega
#guard !(check fractionalOnly (fun _ => 0))
#guard !(check fractionalOnly (fun _ => 1))
#guard verify (m := 0) (n := 1) (fun i => Fin.elim0 i) 0 [true]
#guard !(verify (m := 0) (n := 1) (fun i => Fin.elim0 i) 0 [false])
