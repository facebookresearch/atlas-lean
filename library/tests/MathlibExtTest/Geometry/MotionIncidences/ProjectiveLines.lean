/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.ProjectiveLines

/-! # A singleton family and restriction of a square -/

namespace MathlibExt.Geometry.MotionIncidences

example (L : Line) : ∃ P : MvPolynomial (Fin 4) ℝ, P.IsHomogeneous 0 ∧ ¬Contains P L := by
  classical
  obtain ⟨P, hP, hn, _⟩ := separate_family {L} ⟨L, by simp⟩
  exact ⟨P, by simpa using hP, hn⟩

example (L : Line) (F : MvPolynomial (Fin 4) ℝ) : Contains (F ^ 2) L ↔ Contains F L := by
  rw [sq, contains_mul, or_self]

end MathlibExt.Geometry.MotionIncidences
