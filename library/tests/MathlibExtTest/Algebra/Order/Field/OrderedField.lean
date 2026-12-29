/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Order.Field.OrderedField
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic

/-! Tests for ordered fields: the rational and real numbers with their usual orders are ordered
fields, the usual order is the only ordered field structure on the real numbers, and the complex
numbers carry none (Lebl, *Basic Analysis I*, Example 1.1.10). -/

namespace MathlibExtTest.Algebra.Order.Field.OrderedField

open MathlibExt

-- The usual orders of `ℚ` and `ℝ` are ordered field structures.
example : OrderedField ℚ := OrderedField.ofLinearOrder ℚ

example (x y : ℝ) : (OrderedField.ofLinearOrder ℝ).lt x y ↔ x < y :=
  OrderedField.ofLinearOrder_lt_iff x y

-- The partial order of the ordered field of a linear order is that linear order's.
example : partialOrderOfSO (OrderedField.ofLinearOrder ℚ).lt = (inferInstance : PartialOrder ℚ) :=
  PartialOrder.ext fun x y => by
    change x = y ∨ (OrderedField.ofLinearOrder ℚ).lt x y ↔ x ≤ y
    rw [OrderedField.ofLinearOrder_lt_iff, le_iff_eq_or_lt]

-- An ordered field structure is the ordered field of its own linear order.
example {F : Type*} [Field F] (O : OrderedField F) :
    letI := Classical.decRel O.lt
    letI := linearOrderOfSTO O.lt
    haveI : IsStrictOrderedRing F := O.isStrictOrderedRing
    OrderedField.ofLinearOrder F = O := by
  let := Classical.decRel O.lt
  let := linearOrderOfSTO O.lt
  have : IsStrictOrderedRing F := O.isStrictOrderedRing
  ext x y
  exact OrderedField.ofLinearOrder_lt_iff x y

/-- For an ordered field structure $<$ on a field $F$ and a nonzero $x \in F$, $0 < x x$. -/
theorem zero_lt_mul_self {F : Type*} [Field F] (O : OrderedField F) {x : F} (hx : x ≠ 0) :
    O.lt 0 (x * x) := by
  let := Classical.decRel O.lt
  let := linearOrderOfSTO O.lt
  have : IsStrictOrderedRing F := O.isStrictOrderedRing
  exact mul_self_pos.2 hx

/-- Every ordered field structure on $\mathbb{R}$ is the one given by its usual order. -/
theorem eq_ofLinearOrder_real (O : OrderedField ℝ) : O = OrderedField.ofLinearOrder ℝ := by
  have pos (x : ℝ) (hx : 0 < x) : O.lt 0 x := by
    simpa [Real.mul_self_sqrt hx.le] using zero_lt_mul_self O (Real.sqrt_ne_zero'.2 hx)
  have lt_of_lt (x y : ℝ) (h : x < y) : O.lt x y := by
    simpa using O.add_lt_add_left (pos (y - x) (sub_pos.2 h)) x
  ext x y
  rw [OrderedField.ofLinearOrder_lt_iff]
  refine ⟨fun h => ?_, lt_of_lt x y⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hxy
  · exact (O.irrefl x h).elim
  · exact (O.irrefl x (O.trans h (lt_of_lt y x hyx))).elim

example : Subsingleton (OrderedField ℝ) :=
  ⟨fun O O' => (eq_ofLinearOrder_real O).trans (eq_ofLinearOrder_real O').symm⟩

-- `ℂ` carries no ordered field structure: `i * i = -1` would be positive, and so would `1 * 1`.
example : IsEmpty (OrderedField ℂ) := ⟨fun O => by
  have hneg : O.lt 0 (-1) := by simpa using zero_lt_mul_self O Complex.I_ne_zero
  have hone : O.lt 0 1 := by simpa using zero_lt_mul_self O (one_ne_zero (α := ℂ))
  have hrev : O.lt 1 0 := by simpa using O.add_lt_add_left hneg 1
  exact O.irrefl 0 (O.trans hone hrev)⟩

end MathlibExtTest.Algebra.Order.Field.OrderedField
