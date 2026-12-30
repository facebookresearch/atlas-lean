/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.MovingNormal

/-! # A rotating normal on a bounded open interval -/

open MovingNormal MathlibExt.Geometry.SphereGreatCircles
open scoped RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The normal rotates at unit speed in the first two coordinate directions. -/
private noncomputable def equator : Motion := by
  let e (i : Fin 3) : V := EuclideanSpace.single i 1
  have hu : ∀ i, ‖e i‖ = 1 := by simp [e]
  have ho : ⟪e 0, e 1⟫ = 0 := by simp [e, EuclideanSpace.inner_single_left]
  refine ⟨Set.Ioo (-1) 1, isOpen_Ioo, Set.ordConnected_Ioo, ⟨0, by simp⟩,
    greatCircleCurve (e 0) (e 1) 1, (contDiff_greatCircleCurve _ _ _).contDiffOn, ?_, ?_⟩
  · intro t _
    simpa using greatCircleCurve_mem_sphere one_pos (hu 0) (hu 1) ho 1 t
  · intro t _
    apply norm_ne_zero_iff.mp
    rw [greatCircleCurve_speed one_pos (hu 0) (hu 1) ho 1 t]
    simp

/-- At time zero the common subspace is the third coordinate axis. -/
example (v : V) :
    let t : equator.J := ⟨0, by change (0 : ℝ) ∈ Set.Ioo (-1) 1; simp⟩
    v ∈ common equator t ↔ v 0 = 0 ∧ v 1 = 0 := by
  intro t
  obtain ⟨hp, hc, _⟩ := tests equator t
  rw [hc, hp]
  simp only [equator, t, deriv_greatCircleCurve]
  simp [greatCircleCurve, EuclideanSpace.inner_single_right]

/-- The existing sphere tangent subspace is the normal's inner-product kernel. -/
example (n : Motion) (t : n.J) :
    plane n t = LinearMap.ker (innerSL ℝ (n.normal t)).toLinearMap := by
  ext v
  exact ((tests n t).1 v).trans inner_eq_zero_symm

/-- Values chosen for the extension outside the interval do not affect the second kernel. -/
example (n : Motion) (t : n.J) (g : ℝ → V) (h : n.J.EqOn n.normal g) :
    common n t = plane n t ⊓ LinearMap.ker (innerSL ℝ (deriv g t)).toLinearMap := by
  rw [common, h.deriv n.openJ t.2]
