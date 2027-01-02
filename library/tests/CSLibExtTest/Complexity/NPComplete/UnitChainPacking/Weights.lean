/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Weights

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : guardWeight 1 8 50 6 = 59 ∧ guardWeight 1 8 50 7 = 41 := by decide

example : itemWeight 1 50 1 0 = 50 := by decide

example : threshold 0 6 3 = baseline 0 6 3 * 6 + 3 := by decide
