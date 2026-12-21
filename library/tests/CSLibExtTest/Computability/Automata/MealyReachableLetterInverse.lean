/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.MealyReachableLetterInverse
public meta import CSLibExt.Computability.Automata.MealyReachableLetterInverse

open MealyUndo
#guard decode [false,true] ({ step := fun q b => (b, xor q b), start := false } :
    Cslib.Automata.MealyMachine Bool Bool Bool) false [true,false] == some [true,true]
#guard decode [false] ({ step := fun _ b => ((), b), start := () } :
    Cslib.Automata.MealyMachine Unit Bool Bool) () [true] == none
