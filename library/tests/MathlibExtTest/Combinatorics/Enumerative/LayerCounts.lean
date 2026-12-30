/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LayerCounts
import Mathlib.Basic.Countable.Basic

/-! # An infinite combinatorial class with two objects of every even size -/

open MetaMathlibExt

namespace LayerCounts

private def colored : CombinatorialClass where
  Obj := ℕ × Bool
  countable_obj := inferInstance
  size x := 2 * x.1
  finite_layer j := by
    refine Finite.of_injective (fun x : {p : ℕ × Bool // 2 * p.1 = j} ↦ x.val.2) ?_
    intro x y h
    exact Subtype.ext (Prod.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (x.property.trans y.property.symm)) h)

-- This includes two different objects at size zero.
example (n : ℕ) : counts colored (2 * n) = 2 := by
  let S : Finset (ℕ × Bool) := {(n, false), (n, true)}
  have hc : S.card = 2 := Finset.card_pair fun h ↦ Bool.false_ne_true (congrArg Prod.snd h)
  refine ((rules colored).2.2.2.1 _ S ?_).trans hc
  rintro ⟨k, b⟩
  change (k, b) ∈ S ↔ 2 * k = 2 * n
  cases b <;> simp [S]

-- Every odd layer is empty, even though the class has infinitely many objects.
example (n : ℕ) : counts colored (2 * n + 1) = 0 := by
  apply ((rules colored).2.2.1 _).mpr
  rintro ⟨k, b⟩
  change 2 * k ≠ 2 * n + 1
  omega

end LayerCounts
