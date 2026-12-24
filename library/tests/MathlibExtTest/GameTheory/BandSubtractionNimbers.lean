/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BandSubtractionNimbers
import Mathlib.Tactic

open MathlibExt.GameTheory.BandSubtractionNimbers

example : block 3 4 6=2 ∧ block 3 4 7=0 ∧ block 3 4 13=2 := by decide
