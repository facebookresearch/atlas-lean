/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineFourthMomentDeficit
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (p X : Fin 2 → Bool → ℝ) (h : ∀ i, ∑ z, p i z = 1)
    (h₁ : ∀ i, ∑ z, p i z * X i z = 0) (h₃ : ∀ i, ∑ z, p i z * (X i z) ^ 3 = 0) :=
  (affine_fourth_moment_deficit p X h h₁ h₃ 1).1
