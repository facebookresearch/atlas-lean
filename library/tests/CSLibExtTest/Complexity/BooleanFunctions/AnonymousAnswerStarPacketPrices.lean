/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.AnonymousAnswerStarPacketPrices
public meta import CSLibExt.Complexity.BooleanFunctions.AnonymousAnswerStarPacketPrices

import Mathlib.Tactic
open StarPacket
example : supply (fun i : Fin 3 => if i=0 then 3 else 2) = 4 := by decide
example (x : Fin 3 → Nat) (gain : 3 ≤ supply x) : 14 ≤ 2*x 0+3*x 1+4*x 2 := by
  have a:=Finset.le_sup (f:=x) (Finset.mem_univ (0:Fin 3))
  have b:=Finset.le_sup (f:=x) (Finset.mem_univ (1:Fin 3))
  have c:=Finset.le_sup (f:=x) (Finset.mem_univ (2:Fin 3))
  simp only [supply,Fin.sum_univ_three] at gain; omega
example : supply ![2,2,1] = 3 ∧ 2*2+3*2+4*1=14 := by decide
