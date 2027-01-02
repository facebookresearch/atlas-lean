/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Triangles
import Mathlib.Data.ZMod.Basic

namespace MathlibExt.GroupTheory.WordCompression

example : ∃ a b : Word ℕ, [(2, true), (1, false)] = a ++ b ∧
    [(1, true), (2, false)] = FreeGroup.invRev b ++ FreeGroup.invRev a := by
  exact ⟨[], [(2, true), (1, false)], rfl, rfl⟩

example (u : Word ℕ) (h : FreeGroup.IsReduced u) :
    ∃ a b c : Word ℕ, u = a ++ b ∧ [] = FreeGroup.invRev b ++ c ∧
      FreeGroup.IsReduced (a ++ c) :=
  split_product h (by simp [FreeGroup.IsReduced])

example (g : FreeGroup (ZMod 2)) :
    ∃ y : ℕ → Word (ZMod 2), FreeGroup.mk (y 0) = FreeGroup.mk (y 1) ∧
      (∀ i, (y i).length ≤ equationLimit 2 (Fintype.card (ZMod 2))) ∧
      weight id (y 1) = weight id g.toWord := by
  have two (a : ZMod 2) : 2 • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨y, hy, hl, hw⟩ := shorten_equation two [(0, true), (1, false)] (fun _ => g)
    (by simp [FreeGroup.lift_mk])
  exact ⟨y, by
    rw [FreeGroup.lift_mk] at hy
    exact mul_inv_eq_one.mp (by simpa only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Bool.cond_true, Bool.cond_false] using hy), hl, hw 1 false (by simp)⟩

end MathlibExt.GroupTheory.WordCompression
