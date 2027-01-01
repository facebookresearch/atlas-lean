/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharpStrictAnticoncentration
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {I : Type} [Fintype I] (p y : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (mean : ∑ i, p i * y i = 1) (second : ∑ i, p i * y i ^ 2 ≤ 2) :
    1 / 5 ≤ ∑ i, p i * (if 1 / 2 < y i then 1 else 0) := by
  have b := (sharp_strict_anticoncentration 2 (1 / 2) (by norm_num)
    (by constructor <;> norm_num)).1 p y hp mass mean second
  norm_num at b ⊢
  exact b

example : let t := 3; let L := (1 / 5 : ℝ)
    L * t + (1 - L) * (1 / 2) = 1 ∧ L * t ^ 2 + (1 - L) * (1 / 2) ^ 2 = 2 := by
  norm_num
