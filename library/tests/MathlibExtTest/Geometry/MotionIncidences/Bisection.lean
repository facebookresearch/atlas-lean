/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.Bisection

/-! # Bisection at a repeated location forces a zero -/

namespace MathlibExt.Geometry.MotionIncidences

example (v : Fin 4 → ℝ) :
    ∃ F : MvPolynomial (Fin 4) ℝ, F.IsHomogeneous 1 ∧ F ≠ 0 ∧ MvPolynomial.eval v F = 0 := by
  have h : Fintype.card Unit < Module.finrank ℝ (Forms 4 1) := by
    rw [finrank_forms 3 1, Fintype.card_unit]
    decide
  obtain ⟨F, hF, hf, hs⟩ := bisect (fun _ : Unit => Finset.univ)
    (fun _ : Bool => v) 1 h
  refine ⟨F, hF, hf, ?_⟩
  by_contra he
  have hc := hs () Finset.univ (Finset.Subset.refl _) ((lt_or_gt_of_ne he).symm.imp
    (fun h _ _ => h) (fun h _ _ => h))
  simp at hc

end MathlibExt.Geometry.MotionIncidences
