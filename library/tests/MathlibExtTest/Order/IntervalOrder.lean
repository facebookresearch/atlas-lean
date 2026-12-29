/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.IntervalOrder
import Mathlib.Basic.Finite.Sum

/-!
# Tests for interval orders

The empty poset, two points with a third interval touching both, and the forbidden subposet.
-/

open MathlibExt.Order Set

example : IsIntervalOrder (Fin 0) := by
  apply (isIntervalOrder_iff_twoPlusTwo_free _).mpr
  exact ⟨fun e => Fin.elim0 (e (.inl false))⟩

-- The points 0 and 1 are ordered, but the interval [0, 1] meets both at an endpoint.
example : IsIntervalOrder (Bool ⊕ Unit) := by
  let l : Bool ⊕ Unit → ℝ := Sum.elim (fun i => if i then 1 else 0) (fun _ => 0)
  let r : Bool ⊕ Unit → ℝ := Sum.elim (fun i => if i then 1 else 0) (fun _ => 1)
  refine ⟨l, r, ?_, ?_⟩
  · rintro (i | u) <;> simp [l, r]
  · rintro (i | i) (j | j) <;> cases i <;> cases j <;> simp [l, r, Bool.lt_iff]

example : ¬ IsIntervalOrder (Bool ⊕ Bool) := by
  intro h
  exact ((isIntervalOrder_iff_twoPlusTwo_free _).mp h).false (OrderEmbedding.id _)

example : ¬ IsChain (· ⊆ ·) (range (Iio : Bool ⊕ Bool → Set (Bool ⊕ Bool))) := by
  intro h
  exact ((twoPlusTwo_free_iff_isChain _).1.mpr h).false (OrderEmbedding.id _)

example : ¬ IsChain (· ⊆ ·) (range (Ioi : Bool ⊕ Bool → Set (Bool ⊕ Bool))) := by
  intro h
  exact ((twoPlusTwo_free_iff_isChain _).2.mpr h).false (OrderEmbedding.id _)
