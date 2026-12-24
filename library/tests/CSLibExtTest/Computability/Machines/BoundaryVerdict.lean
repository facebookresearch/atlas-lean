/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.BoundaryVerdict
public meta import CSLibExt.Computability.Machines.BoundaryVerdict

open BoundaryVerdict
private def verdict (q : Fin 3) := if q = 0 then none else some (q == 1)
private def act (_ : Fin 3) (a : Bool) : Fin 3 × Bool × Bool := (1,!a,true)
private def get (n : Nat) (q : Fin 3) (i : Nat) :=
  (observe verdict act n (q,i,fun _ => false)).map (fun (v,t) => (v,t 0,t i))
#guard get 3 0 0 == some (true,true,true)
#guard get 2 0 0 == none
#guard get 2 2 1 == some (false,false,false)
#guard get 3 2 1 == none
#guard get 1 1 0 == some (true,false,false)
