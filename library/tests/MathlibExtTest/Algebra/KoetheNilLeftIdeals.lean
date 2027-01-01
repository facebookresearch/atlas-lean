/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.KoetheNilLeftIdeals

/-!
# A nonnilpotent sum with nil principal left ideals
-/

namespace MathlibExtTest.Algebra.KoetheNilLeftIdeals

open MathlibExt.Algebra.KoetheNilLeftIdealsWanted

universe u

example : ∃ (R : Type u) (_ : Ring R) (a b : R),
    (∀ r : R, IsNilpotent (r * a)) ∧ (∀ r : R, IsNilpotent (r * b)) ∧
      ¬ IsNilpotent (a + b) := by
  by_contra h
  apply conjecture_refuted.{u}
  intro R inst I J hI hJ x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  by_contra hn
  exact h ⟨R, inst, a, b, fun r ↦ hI _ (I.mul_mem_left r ha),
    fun r ↦ hJ _ (J.mul_mem_left r hb), hn⟩

end MathlibExtTest.Algebra.KoetheNilLeftIdeals
