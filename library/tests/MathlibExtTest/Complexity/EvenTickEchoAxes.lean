/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EvenTickEchoAxes
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the (previous,current) states and the actual copy/fresh
-- update, using stationary pair weights. The two pure readers agree
-- at every tested even tick but not at the first hidden odd tick.
example :
    let bit := fun s : Fin 4 => s.val%2
    let old := fun s : Fin 4 => s.val/2
    let go := fun (a b : ℕ) (s t : Fin 4) => if old t=bit s then
      4-a-b+(if bit t=bit s then 2*a else 0)+(if bit t=old s then 2*b else 0) else 0
    let chain := fun (a b : ℕ) (s : Fin 4) => Nat.rec (motive:=fun _ => Fin 4 → ℕ)
      (fun t => if bit t=bit s then 1 else 0) (fun _ v t => ∑ l,go a b t l*v l)
    let hits := fun a b (w : Fin 4 → ℕ) n => ∑ s,w s*chain a b s n s
    let same := fun n => hits 2 0 ![3,1,1,3] n=hits 0 1 ![2,2,2,2] n
    same 0 ∧ same 2 ∧ same 4 ∧ ¬same 1 := by decide
