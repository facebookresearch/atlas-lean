/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.UnaryCopyGap
public meta import CSLibExt.Computability.Machines.UnaryCopyGap

open UnaryCopyGap
private def view (n ticks : Nat) :=
  let s := (List.range ticks).foldl (fun x _ => tick x)
    (Phase.init,0,fun j : Int => decide (0 ≤ j ∧ j < (n:Int)))
  (s.1,s.2.1,(List.range (2*n+2)).map (fun j : Nat => s.2.2 (j : Int)))
#guard view 0 6 == (.halt,0,[false,false])
#guard view 2 80 == (.halt,2,[true,true,false,true,true,false])
