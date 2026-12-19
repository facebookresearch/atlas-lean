/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SumSquares.ConsecutiveLegs

example : SumSquares.consecutiveLegPair 2 = (20, 29) := by decide

example : SumSquares.consecutiveLegPair 3 = (119, 169) := by decide
