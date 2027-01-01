/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoMatchingLetterCycleFactors
public meta import CSLibExt.Computability.Automata.TwoMatchingLetterCycleFactors

open MatchingTick
-- The two free reflections exchange cycles of length four.
private def f (x : Bool × ZMod 4) := (!x.1,1-x.2)
private def g (x : Bool × ZMod 4) := (!x.1,2-x.2)
example : matching f ∧ matching g ∧ ∀ x,g (f x)=(x.1,x.2+1) := by
  unfold matching PairingPanels.pairing Function.Involutive; decide
