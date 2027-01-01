/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.LSeries.PrimitiveDirichletZeroReflection

/-!
# Tests for the reflection of primitive Dirichlet zeros

In coordinates the reflection is `β + iγ ↦ (1 - β) + iγ`, it is an involution, it fixes the
points with real part `1 / 2`, and a zero off that line yields a second, distinct zero of the
same order.
-/

namespace DirichletCharacter.PrimitiveDirichletZeroReflectionTest

open Complex ComplexConjugate ComplexZeroCounts

/-- In coordinates the reflection is `β + iγ ↦ (1 - β) + iγ`. -/
example (ρ : ℂ) : (1 - conj ρ).re = 1 - ρ.re ∧ (1 - conj ρ).im = ρ.im := by
  simp

/-- The reflection is an involution. -/
example (ρ : ℂ) : 1 - conj (1 - conj ρ) = ρ := by
  simp

/-- Points with real part `1 / 2` are fixed. -/
example (ρ : ℂ) (h : ρ.re = 1 / 2) : 1 - conj ρ = ρ := by
  apply Complex.ext <;> simp [h]; norm_num

/-- A zero off the line `re s = 1 / 2` yields a second, distinct zero of the same order for the
same character. -/
example {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {ρ : ℂ} (hρ : ρ ∈ openCriticalStrip) (hρ0 : LFunction χ ρ = 0) (hoff : ρ.re ≠ 1 / 2) :
    1 - conj ρ ≠ ρ ∧ LFunction χ (1 - conj ρ) = 0 ∧
      analyticOrderAt (LFunction χ) (1 - conj ρ) = analyticOrderAt (LFunction χ) ρ := by
  obtain ⟨-, h0, hord⟩ := hχ.LFunction_one_sub_conj hq hρ hρ0
  refine ⟨fun h ↦ hoff ?_, h0, hord⟩
  have := congrArg Complex.re h
  simp at this
  linarith

end DirichletCharacter.PrimitiveDirichletZeroReflectionTest
