/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NielsenLengths.Stars

/-!
# Star estimates for normalized cocycles

The rank-four tests use opposite edges with mixed signs. The rank-one
test checks the estimate on the star consisting only of its center.
-/

namespace MathlibExt.NielsenLengths.Normalized

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : Displacement (MulAut (FreeGroup (Fin 4))) E}

example : Commute (move ((0 : Fin 4),true) (1,false)) (move (3,false) (2,true)) :=
  commute_moves _ _ _ _ (by unfold Four; decide)

example (h : Normalized d) :
    0 ≤ inner ℝ (d.vec (move (0,true) (1,false))) (d.vec (move (3,false) (2,true))) := by
  have eq := h.disjoint_defect (0,true) (1,false) (3,false) (2,true) (by unfold Four; decide)
  exact nonneg_of_mul_nonneg_right (eq ▸ sq_nonneg _) (by norm_num : (0 : ℝ) < 4)

example (h : Normalized d) :
    inner ℝ (d.vec (move (0,true) (1,false))) (edge d 3 2) =
      8 * inner ℝ (d.vec (move (0,true) (1,false))) (d.vec (move (3,false) (2,true))) :=
  h.disjoint_edge (0,true) (1,false) (3,false) (2,true) (by unfold Four; decide)

private noncomputable def trivial : Displacement (MulAut (FreeGroup (Fin 1))) ℝ where
  act := 1
  vec _ := 0
  mul _ _ := by simp

example : ‖edge trivial 0 0‖ ^ 2 ≤ 64 := by
  have h : Normalized trivial :=
    ⟨fun _ _ => rfl, fun _ _ ne => False.elim (ne (Subsingleton.elim _ _)), by simp [trivial]⟩
  simpa using h.star 0 {0}

end MathlibExt.NielsenLengths.Normalized
