/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coxeter.Length

/-!
# Left multiplication by a left descent preserves non-right-descents

In a Coxeter system, if `s_i` is a left descent of `w` and `k` is not a right descent of `w`, then `k` is
not a right descent of `s_i w`.

## Main declarations

* `CoxeterSystem.not_isRightDescent_simple_mul_of_isLeftDescent`
-/

@[expose] public section

namespace CoxeterSystem

/-- If `i` is a left descent of `w`, every `k ∈ K` that is not a right descent of `w` is not a right
descent of `s_i * w`. -/
theorem not_isRightDescent_simple_mul_of_isLeftDescent {B : Type*} {W : Type*} [Group W]
    {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (K : Set B)
    (hK : ∀ k ∈ K, ¬cs.IsRightDescent w k)
    (hi : cs.IsLeftDescent w i) :
    ∀ k ∈ K, ¬cs.IsRightDescent (cs.simple i * w) k := by
  intro k hk habs
  have h1 : cs.length (cs.simple i * w) + 1 = cs.length w :=
    cs.isLeftDescent_iff.mp hi
  have h2 : cs.length (w * cs.simple k) = cs.length w + 1 :=
    cs.not_isRightDescent_iff.mp (hK k hk)
  have h3 : cs.length (cs.simple i * w * cs.simple k) + 1 = cs.length (cs.simple i * w) :=
    cs.isRightDescent_iff.mp habs
  have h4 : cs.simple i * w * cs.simple k = cs.simple i * (w * cs.simple k) :=
    mul_assoc _ _ _
  rw [h4] at h3
  rcases cs.length_simple_mul (w * cs.simple k) i with h | h
  · omega
  · omega

end CoxeterSystem
