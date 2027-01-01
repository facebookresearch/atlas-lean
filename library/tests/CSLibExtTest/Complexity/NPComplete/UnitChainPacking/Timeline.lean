/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Timeline

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : (List.range 8).map (guardSlot 2 4) = [0, 1, 2, 4, 5, 7, 8, 9] := by decide

example : reward 0 4 (guardSlot 0 4) = 0 := by decide
