/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoGeneratorLaws
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-! # Boundary cases for lengths on a tree -/

variable {G : Type*} [Group G] (T : TreeLength G)

/-- A product with an inverse cannot have length smaller than the difference of lengths. -/
example (x y : G) : T.len y ≤ T.len x + T.len (x⁻¹ * y) := by
  simpa using T.mul_le x (x⁻¹ * y)

/-- A step in either direction has length one. -/
example {x : G} (h : T.len x = 1) : T.len x⁻¹ = 1 := by rw [T.inv, h]

private abbrev V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

private def point : TreeLength V where
  len _ := 0
  one := rfl
  left _ _ := rfl
  step := by simp
  descend := by simp
  unique := by simp

open scoped commutatorElement

/-- The one-vertex case needs no positive-length element or surjective height map. -/
example {x y : V} (h : Subgroup.closure {x, y} = ⊤) : ⁅x, y⁆ ^ 2 = 1 := by
  apply point.commutator_sq 1 (by simp) (by simp [point]) _ _ h
  · change ∀ g : V, 0 = 0 → g ^ 2 = 1
    decide
  · change ∀ a : V, 0 = 0 → ∃ z : V, 0 = 0 ∧ z ≠ 1 ∧ z ≠ a
    decide
