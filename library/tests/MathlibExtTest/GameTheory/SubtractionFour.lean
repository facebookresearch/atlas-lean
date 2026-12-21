/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.SubtractionFour

open MetaMathlibExt.SpragueGrundy SubtractionGame

example : IsP (game (Finset.Icc 1 4) 25) 25 := (subtractionFour_outcome 25).1.mpr (by decide)

example : 25 ∈ (game (Finset.Icc 1 4) 29).moves 29 ∧ IsP (game (Finset.Icc 1 4) 29) 25 :=
  (subtractionFour_outcome 29).2 (by decide)
