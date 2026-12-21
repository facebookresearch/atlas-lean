/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BentTranslationCorrelationDefect
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (sgn : ∀ x, f x = 1 ∨ f x = -1)
    (flat : ∀ S, boolFourierCoeff n f S ^ 2 = 1/(2:ℝ)^n) (z : BoolCube n)
    (ne : z ≠ fun _ => true) : (𝔼 x, if f x = f (cubeMul z x) then (1:ℝ) else 0) = 1/2 :=
  (bent_translation_correlation_defect f sgn).2.mp flat z ne
