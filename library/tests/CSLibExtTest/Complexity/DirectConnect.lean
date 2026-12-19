/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DirectConnect
meta import CSLibExt.Complexity.DirectConnect

/-! # Query the unenumerated diagram and distinguish the two nonedge conventions -/

open Cslib.Complexity.DirectConnect
private abbrev W := Fin 1 → Bool
private def R (x : W) (rows : List W) := match rows with
  | [u,v] => x 0 == (u 0 == v 0)
  | _ => false
private def cir := compile [false,true] R
private def g (tag : Fin 4) (k : Fin 3) (bit : Bool) (a b : Bool) : Address 1 2 1 :=
  (tag,0,k,fun _ => bit,fun i _ => if i = 0 then a else b)
-- A prefix stores the most recent row first; a second row must not replace the first one.
#guard cir.wire (root 1 2 1) (g 3 1 false true false)
#guard cir.wire (g 3 1 false true false) (g 3 2 false false true)
#guard !(cir.wire (g 3 1 false true false) (g 3 2 false true false))
#guard cir.wire (g 3 2 false false true) (g 2 0 false false false)
#guard !(cir.wire (g 3 2 false false true) (g 2 0 true false false))
#guard cir.wire (g 2 0 true false false) (g 1 0 false false false)
#guard !(cir.wire (g 2 0 true false false) (g 0 0 false false false))

private def emptyGate (p : Bool) : Directory 0 Bool := ⟨fun _ => .inr p,fun _ _ => false⟩
private def who (u : W) := u 0
#guard checkPath (emptyGate false) Fin.elim0 who false 1 (fun _ => (fun _ => false,fun _ => true))
  == (true,3)
#guard checkPath (emptyGate true) Fin.elim0 who false 1 (fun _ => (fun _ => false,fun _ => true))
  == (false,3)
