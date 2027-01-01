/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.CommutingSwitchJointReturnAnonymityBarriers
public meta import CSLibExt.Computability.Automata.CommutingSwitchJointReturnAnonymityBarriers

import Mathlib.Tactic
open JointReturns Finset

private abbrev G := Bool × Bool
private abbrev LeftBank := Fin 2 ⊕ G
private abbrev RightBank := Fin 3 × Bool
private def moveL (g : G) : LeftBank → LeftBank
  | .inl i => .inl i
  | .inr q => .inr (xor g.1 q.1,xor g.2 q.2)
private def moveR (g : G) (q : RightBank) : RightBank :=
  (q.1,xor q.2 (if q.1 = 0 then g.1 else if q.1 = 1 then g.2 else xor g.1 g.2))
private def fixes {X : Type} [Fintype X] [DecidableEq X] (d : G → X → X) (g : G) :=
  univ.filter fun x => d g x = x

example : ∀ g : G, (fixes moveL g).card = (fixes moveR g).card := by decide +kernel
example : (fixes moveL (true,false) ∩ fixes moveL (false,true)).card = 2 ∧
    (fixes moveR (true,false) ∩ fixes moveR (false,true)).card = 0 := by decide +kernel
example : (∑ x ∈ fixes moveL (true,false), ways [fixes moveL (false,true)] x) = 2 ∧
    (∑ x ∈ fixes moveR (true,false), ways [fixes moveR (false,true)] x) = 4 := by decide +kernel
