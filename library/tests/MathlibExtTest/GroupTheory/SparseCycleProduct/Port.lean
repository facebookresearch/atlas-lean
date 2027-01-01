/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseCycleProduct.Port

namespace MathlibExt.GroupTheory.SparseCycleProduct

private def pair : Equiv.Perm (Fin 2) := [0, 1].formPerm

private theorem pair_mark : Marked pair 0 (2, 0) :=
  ⟨[0, 1], 1, by decide, by decide, rfl, (mul_one _).symm, fun _ _ => rfl, by simp⟩

private theorem pair_piece : Piece pair (pair 1) 1 1 .grow :=
  ⟨[1], [], by decide, by decide, by unfold Step.fits; decide⟩

example : Marked (splice 0 1 pair pair) (fresh 0 1) (3, 0) :=
  pair_mark.splice pair_piece

example : Marked (splice (0 : Fin 1) 1 1 pair) (fresh 0 1) (2, 0) := by
  have h : Marked (1 : Equiv.Perm (Fin 1)) 0 (1, 0) :=
    ⟨[0], 1, by decide, by decide, rfl, by simp, fun _ _ => rfl, by simp⟩
  exact h.splice pair_piece

example : paste 0 1 pair pair (.inl 1) = .inr 0 ∧
    paste 0 1 pair pair (.inr 1) = .inl 1 := by decide

example : Marked (splice 0 (0 : Fin 2) pair 1) (fresh 0 1) (1, {2}) := by
  have t : Piece (1 : Equiv.Perm (Fin 2)) 0 1 1 (.turn 0) :=
    ⟨[], [1], by decide, by simp, by unfold Step.fits; decide⟩
  exact pair_mark.splice (v := 0) t

end MathlibExt.GroupTheory.SparseCycleProduct
