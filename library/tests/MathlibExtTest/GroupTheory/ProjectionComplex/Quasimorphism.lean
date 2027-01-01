/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProjectionComplex.Quasimorphism
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Data.Set.Finite.Basic

/-!
# Signed projection systems: a translation of the line

The integers act on themselves by translation and fix an extra index, whose line carries the
usual coordinate.
-/

open MathlibExt.GroupTheory.QuasimorphismDefectWanted Multiplicative ProjectionComplex

private def coord : Option ℤ → Option ℤ → ℝ
  | none, some n => n
  | _, _ => 0

private theorem smul_int (g : Multiplicative ℤ) (n : ℤ) : g • n = toAdd g + n := rfl

private theorem system : SignedProjectionSystem (Multiplicative ℤ) coord 0 (some 0) where
  nonneg := le_rfl
  coarse_smul := by
    rintro g (_ | y) (_ | x) (_ | z) hx hz <;> simp_all [coord, smul_int]
  behrstock := by
    rintro (_ | y) (_ | x) (_ | z) hx hz hxz h <;> simp_all [coord]
  finite x z := by
    refine (Set.finite_singleton none).subset ?_
    rintro (_ | y) ⟨h1, h2, h3⟩
    · rfl
    · simp [coord] at h3
  base _ _ _ := rfl

example : ∃ (φ : Multiplicative ℤ → ℝ) (C : ℝ), IsQuasimorphism φ ∧
    ∀ m : ℕ, m * 1 - C ≤ φ (ofAdd 1 ^ m) := by
  refine system.exists_isQuasimorphism (y₀ := none) (B := 0) (fun g h => ?_) rfl fun m => ?_
  · simp at h
  · simp [smul_int, coord]
