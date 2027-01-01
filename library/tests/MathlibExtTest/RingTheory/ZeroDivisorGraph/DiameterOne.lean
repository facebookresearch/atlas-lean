/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.ZeroDivisorGraph.DiameterOne
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Tests for diameter one of the zero-divisor graph

The zero-divisor graphs of `ZMod 2 × ZMod 2` and of `ZMod 9` have diameter one, by the two cases
of the criterion; that of `ZMod 8` does not.
-/

open ZeroDivisorGraph

namespace MathlibExtTest.RingTheory.ZeroDivisorGraphDiameterOne

/-- `ZMod 2 × ZMod 2` has the two vertices `(1, 0)` and `(0, 1)`. -/
instance instNontrivialVertexZModTwoProd : Nontrivial (Vertex (ZMod 2 × ZMod 2)) :=
  ⟨⟨⟨(1, 0), by decide, notMem_nonZeroDivisors_iff_right.mpr ⟨(0, 1), by decide⟩⟩,
    ⟨(0, 1), by decide, notMem_nonZeroDivisors_iff_right.mpr ⟨(1, 0), by decide⟩⟩,
    fun h => absurd (congrArg Subtype.val h) (by decide)⟩⟩

/-- The zero-divisor graph of `ZMod 2 × ZMod 2` has diameter one. -/
example : (zeroDivisorGraph (ZMod 2 × ZMod 2)).ediam = 1 :=
  ediam_eq_one_iff.mpr (Or.inl ⟨RingEquiv.refl _⟩)

/-- `ZMod 9` has the two vertices `3` and `6`. -/
instance instNontrivialVertexZModNine : Nontrivial (Vertex (ZMod 9)) :=
  ⟨⟨⟨3, by decide, notMem_nonZeroDivisors_iff_right.mpr ⟨3, by decide⟩⟩,
    ⟨6, by decide, notMem_nonZeroDivisors_iff_right.mpr ⟨3, by decide⟩⟩,
    fun h => absurd (congrArg Subtype.val h) (by decide)⟩⟩

/-- In `ZMod 9` any two zero divisors multiply to zero, so its zero-divisor graph has diameter
one. -/
example : (zeroDivisorGraph (ZMod 9)).ediam = 1 := by
  refine ediam_eq_one_iff.mpr (Or.inr fun x y hx hy => ?_)
  have key : ∀ x y : ZMod 9, (∃ s : ZMod 9, s * x = 0 ∧ s ≠ 0) →
      (∃ t : ZMod 9, t * y = 0 ∧ t ≠ 0) → x * y = 0 := by
    decide
  exact key x y (notMem_nonZeroDivisors_iff_right.mp hx) (notMem_nonZeroDivisors_iff_right.mp hy)

/-- `ZMod 8` has the two vertices `2` and `4`. -/
instance instNontrivialVertexZModEight : Nontrivial (Vertex (ZMod 8)) :=
  ⟨⟨⟨2, by decide, notMem_nonZeroDivisors_iff_right.mpr ⟨4, by decide⟩⟩,
    ⟨4, by decide, notMem_nonZeroDivisors_iff_right.mpr ⟨2, by decide⟩⟩,
    fun h => absurd (congrArg Subtype.val h) (by decide)⟩⟩

/-- The zero-divisor graph of `ZMod 8` does not have diameter one: `ZMod 8` has eight elements,
and its zero divisors `2` and `6` have product `4`. -/
example : (zeroDivisorGraph (ZMod 8)).ediam ≠ 1 := by
  rw [Ne, ediam_eq_one_iff]
  rintro (hφ | h)
  · obtain ⟨φ⟩ := hφ
    have := Fintype.card_congr φ.toEquiv
    simp at this
  · have h26 := h 2 6 (notMem_nonZeroDivisors_iff_right.mpr ⟨4, by decide⟩)
      (notMem_nonZeroDivisors_iff_right.mpr ⟨4, by decide⟩)
    exact absurd h26 (by decide)

end MathlibExtTest.RingTheory.ZeroDivisorGraphDiameterOne
