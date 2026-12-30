/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.ScaleProduct
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover

example : scalePair id id false ((2, 3) : ℝ × ℝ) = 2 := by norm_num [scalePair]
example : scalePair id id true ((2, 3) : ℝ × ℝ) = 5 := by norm_num [scalePair]

variable {I L : Type} [Fintype I] [Fintype L] (r : I → ℕ) (c a : L → ℝ)

example : mixMass r (scaleCoeff a) (active r c) ({1} : Finset (Fin 2)) =
    (∑ t, scaleWeight r c a true t) * ∑ t, scaleWeight r c a false t := by
  simpa using mixMass_singleton r c a (1 : Fin 2)

example : mixMass r (scaleCoeff a) (active r c) (∅ : Finset (Fin 2)) =
    (∑ t, scaleWeight r c a false t) ^ 2 := by
  simp [mixMass_eq_prod]
