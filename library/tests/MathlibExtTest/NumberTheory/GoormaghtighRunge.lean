/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GoormaghtighRunge

open MetaMathlibExt.Goormaghtigh

-- The quadratic and linear approximations for lengths five and three, scaled by eight.
example : rootCheck 5 2 8 [3, 4, 8] && rootCheck 3 2 8 [4, 8] := by decide +kernel

-- Raising the constant coefficient breaks the first required high coefficient.
example : rootCheck 5 2 8 [4, 4, 8] = false := by decide +kernel
