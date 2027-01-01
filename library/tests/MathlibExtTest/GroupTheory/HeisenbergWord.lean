/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HeisenbergWord

/-!
# Tests of the Heisenberg word criterion

The middle letter on its own and a pair of matching blocks work. Reversing the order of the
outer letters fails even though the counts are unchanged.
-/

namespace Matrix

private def ac : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, -1; 0, 1, 0; 0, 0, 1]
private def b : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 1; 0, 0, 1]
private def ai : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, 0; 0, 1, 0; 0, 0, 1]

example : [b].prod = b :=
  (heisenberg_prod_eq_b_iff [b] (by simp [b])).mpr ⟨0, rfl⟩

example : [ac, ac, b, ai, ai].prod = b := by
  refine (heisenberg_prod_eq_b_iff _ ?_).mpr ⟨2, rfl⟩
  simp [ac, b, ai]

example : [ai, b, ac].prod ≠ b := by
  intro h
  obtain ⟨m, hm⟩ := (heisenberg_prod_eq_b_iff [ai, b, ac] (by simp [ac, b, ai])).mp h
  cases m with
  | zero => simp at hm
  | succ m =>
    rw [List.replicate_succ, List.cons_append, List.cons_append] at hm
    have hbad : (-1 : ℤ) = 1 := congrArg (fun M => M 0 1) (List.cons.inj hm).1
    omega

end Matrix
