/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.MealyFirstLetterLookahead
public meta import CSLibExt.Computability.Automata.MealyFirstLetterLookahead

open FirstLook Cslib.Automata
private def delay : MealyMachine Bool Bool Bool := ⟨fun q a => (a,q),false⟩
#guard (false,true) ∈ live delay 0
#guard (false,true) ∉ live delay 1
example : Clear delay 1 := (horizon delay).1 1 |>.2 (by decide)
example : ¬Clear delay 0 := by
  intro h; exact Bool.false_ne_true (h false true [] [] rfl rfl rfl)
private def silent : MealyMachine Unit Bool Unit := ⟨fun _ _ => ((),()),()⟩
example : ¬∃ n,Clear silent n := by rw [(horizon silent).2.1,(horizon silent).1]; decide
