/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.BoundedSkipTestsForTreeTapeSwapHistories
public meta import CSLibExt.Computability.Machines.BoundedSkipTestsForTreeTapeSwapHistories

import Mathlib.Tactic
open SwapDropouts

private def leftEnd (i : Fin 3) : Fin 4 := i.castSucc
private def rightEnd (i : Fin 3) : Fin 4 := i.succ
private def tape (bits : Fin 4 → Bool) : List (Fin 3 × Bool) :=
  List.ofFn (fun i => (![1,0,2,1] i, bits i))
private def cost (bits : Fin 4 → Bool) := (Finset.univ.filter (fun i => bits i=false)).card
example : ∀ a b : Fin 4 → Bool, cost a ≤ 2 → cost b ≤ 2 →
    run leftEnd rightEnd (tape a) = run leftEnd rightEnd (tape b) → a=b := by decide +kernel
example : run leftEnd rightEnd (tape ![true,false,false,false]) =
    run leftEnd rightEnd (tape ![false,false,false,true]) := by decide
