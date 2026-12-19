/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GowersSpectralFlatnessDeficit
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MathlibExt.Combinatorics.Additive.GowersNorm

example {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    (𝔼 x, ‖f x‖ ^ 2) ^ 2 / (Fintype.card G : ℝ) ≤ gowersNorm 3 f ^ 4 :=
  (gowers_spectral_flatness_deficit f).2.2 3 (by decide)
