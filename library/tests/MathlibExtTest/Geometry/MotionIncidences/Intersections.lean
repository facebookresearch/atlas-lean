/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.Intersections

/-! # A line against itself and a pair of complementary lines -/

namespace MathlibExt.Geometry.MotionIncidences

example (L : Line) : ∃ P : MvPolynomial (Fin 4) ℝ, P ≠ 0 ∧ Contains P L := by
  have h : ¬Disjoint L.val L.val := by
    rw [disjoint_self]
    exact Submodule.one_le_finrank_iff.mp (by rw [L.property]; decide)
  obtain ⟨P, _, hn, hp⟩ := plane_equation h
  exact ⟨P, hn, hp _ le_sup_left⟩

example (A B : Line) (h : Disjoint A.val B.val) : A.val ⊔ B.val = ⊤ :=
  (complementary h).sup_eq_top

end MathlibExt.Geometry.MotionIncidences
