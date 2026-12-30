/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Build

/-!
# Inputs with empty or malformed clause lists

The empty formula needs no columns or flips. A mixed-polarity clause
and a clause referring to an undeclared label give the fixed no-instance.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : Translate.build (0, []) = ([], 0) := by decide

example : Translate.build (1, [[(0, true), (0, false), (0, true)]]) = ([2, 1], 0) := by
  decide

example : Translate.build (0, [[(0, false), (0, false), (0, false)]]) = ([2, 1], 0) := by
  decide
