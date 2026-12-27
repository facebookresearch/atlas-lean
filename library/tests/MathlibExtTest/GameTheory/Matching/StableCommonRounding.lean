/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.StableCommonRounding
import Mathlib.Tactic

open MathlibExt.GameTheory.StableCommonRounding

example : (∑ t ∈ Finset.range 4, ((7 : ℕ) + t) / 4)=7 := by decide
