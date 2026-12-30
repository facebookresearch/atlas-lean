/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness

/-! # The SAT reduction and the boundary between two flip allowances -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation Hardness

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    flipDistancePointSetTriangulationDec := satDec_polyManyOneRed_flipDistancePointSetTriangulation

example : flipDistancePointSetTriangulationDec [] = false := empty_no
example : flipDistancePointSetTriangulationDec (bitEncode triangle) = true := triangle_yes

-- With two hubs and one active pair, the zero-cover allowance is too small.
example {t : Coeff 2} (ht : Clean t) :
    flipDistancePointSetTriangulationDec (bitEncode (instanceOf t 0 (fun _ => true))) = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,instance_iff ht (by decide) (by decide)]
  rintro ⟨S,hS,h⟩
  have he := h ⟨0,by decide⟩ rfl
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)] at he
  simp at he

-- The same drawings can be joined after paying for one hub.
example {t : Coeff 2} (ht : Clean t) :
    flipDistancePointSetTriangulationDec (bitEncode (instanceOf t 1 (fun _ => true))) = true := by
  rw [instance_iff ht (by decide) (by decide)]
  let i : Slot 2 := ⟨0,by decide⟩
  refine ⟨{i.lo},by simp,?_⟩
  intro e _
  have he : e = i := by
    apply Fin.ext
    have h : e.val < 1 := e.isLt
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  simp [he]
