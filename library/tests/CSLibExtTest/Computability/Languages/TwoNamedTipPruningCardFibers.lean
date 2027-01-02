/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TwoNamedTipPruningCardFibers
public meta import CSLibExt.Computability.Languages.TwoNamedTipPruningCardFibers

open GraftPair Slot
example : (lifts (down true (put false)) (down true (put false))).length=4 ∧
    (lifts (down true (put false)) (down true (put true))).length=2 ∧
    (lifts (down true (put false)) (put true)).length=1 := by decide
