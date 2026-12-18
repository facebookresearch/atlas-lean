/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalSquareProgressions
import Mathlib.Tactic.NormNum

-- The signed triple (1,5,7) gives (-1/2,1/8) before rescaling and (-12,72) after it.
example : ((Rat.squareProgressionEquivCubicTwist (n := 24) (by norm_num))
    ⟨(1, 5, 7), by norm_num⟩).val = (-1 / 2, 1 / 8) := by decide +kernel

example : ((Rat.squareProgressionEquivCongruentNumberCurve (n := 24) (by norm_num))
    ⟨(1, 5, 7), by norm_num⟩).val = (-12, 72) := by decide +kernel

-- The inverse also handles a negative common difference, without sorting the coordinates.
example : ((Rat.squareProgressionEquivCongruentNumberCurve (n := -24) (by norm_num)).symm
    ⟨(48, 288), by norm_num⟩).val = (7, 5, 1) := by decide +kernel
