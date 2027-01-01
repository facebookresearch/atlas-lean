/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.CircularTapePatrolGapLaw
public meta import CSLibExt.Computability.Machines.CircularTapePatrolGapLaw
public meta import MathlibExt.Combinatorics.Words.BalancedFactorExtremeReturns

open RingPatrol EqualReturns
#guard trace 0 [false,true,true,false] == [0,-1,0,1,0]
#guard height [true,true,true] == 3
private def cost (N : Nat) (S : Finset Nat) :=
  min N (2*(N-(Finset.range (N+1)).sup (fun a => (Finset.range (N+1)).sup fun b =>
    if a≤b ∧ b≤N ∧ ∀ x ∈ S,x≤a ∨ b≤x then b-a else 0)))
#guard cost 8 {1,7} == 4
#guard cost 8 {2,4,6} == 8
#guard cost 1 ∅ == 0
example : ∃ s : List Bool,s.length=4 ∧ height s%(8:Int)=0 ∧
    ∀ x ∈ ({1,7} : Finset Nat),∃ z ∈ trace 0 s,z%(8:Int)=x := by
  obtain ⟨s,hv,cl,ok⟩ := (tour 8 (by decide) {1,7} (by decide)).1
  exact ⟨s,hv.trans (show cost 8 {1,7}=4 by decide),cl,ok⟩
