/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.LarmorTheorem
import MathlibExt.Analysis.InnerProductSpace.EuclideanCross
import Mathlib.Tactic.NormNum

/-!
# Tests for Larmor's theorem

Take the unit field `B = e₂` along the third axis, charge `q = 2` and mass `m = 1`, no other
force, and the rotating trajectory at rest at `B`. The theorem applies on the whole space, the
correction vanishes on the field axis, and so the laboratory Lorentz equation holds along
`r(t) = exp(t[ωL]×) B`. The Larmor frequency is `|q| ‖B‖ / (2m) = 1`, and at the point `e₀` off
the axis the correction is `-e₀`: a pull toward the axis of magnitude `q² ‖B‖² / (4m) = 1`.
For a charge `q = -2` the angular velocity is `B` itself. The general form also applies where the
domain is not open: at zero field every set is invariant, for example the singleton `{0}`.
-/

namespace MathlibExtTest.Physics.LarmorTheorem

open Set WantedExt.Physics MathlibExt.Physics

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem larmorRotation_zero_right (ω : E3) (θ : ℝ) : larmorRotation ω θ 0 = 0 := by
  simp [larmorRotation]

private theorem larmorRotation_zero_left (θ : ℝ) (x : E3) : larmorRotation 0 θ x = x := by
  simp [larmorRotation]

/-- For `B = e₂`, `q = 2`, `m = 1` and no other force: a charge at rest on the axis in the rotating
frame satisfies the laboratory Lorentz equation along `r(t) = exp(t[ωL]×) e₂`, the Larmor
frequency is `1`, and the correction at `e₀` is `-e₀`. -/
private theorem unit_field_on_and_off_axis (t : ℝ) :
    let B : E3 := EuclideanSpace.single 2 1
    let ωL : E3 := (-(2 / (2 * 1)) : ℝ) • B
    let r : ℝ → E3 := fun s => larmorRotation ωL s B
    (1 : ℝ) • deriv (deriv r) t = (0 : E3) + (2 : ℝ) • EuclideanSpace.cross (deriv r t) B ∧
      ‖ωL‖ = 1 ∧
      (1 : ℝ) • EuclideanSpace.cross ωL (EuclideanSpace.cross ωL (EuclideanSpace.single 0 1)) =
        -EuclideanSpace.single 0 1 := by
  intro B ωL r
  obtain ⟨-, -, -, hlab, halg, -, -, hfreq, -⟩ :=
    larmor_theorem (q := 2) (m := 1) two_ne_zero one_pos B univ isOpen_univ
      (fun _ _ _ => mem_univ _) (fun _ => 0) continuousOn_const
      (fun θ _ _ => (larmorRotation_zero_right _ θ).symm) univ isOpen_univ (fun _ => B)
      (mapsTo_univ _ _) (differentiableOn_const _)
      (by simp only [deriv_const']; exact differentiableOn_const _)
  have hfreq1 : ‖ωL‖ = 1 := by
    rw [hfreq]
    simp [B]
  refine ⟨?_, hfreq1, ?_⟩
  · have h0 := ((halg B).2.2.2.1).mpr (Or.inr (Submodule.mem_span_singleton_self B))
    refine (hlab t (mem_univ t)).mpr ?_
    simp only [deriv_const', smul_zero, zero_add]
    exact h0.symm
  · have hproj : ((Submodule.span ℝ {B}).orthogonalProjectionOnto
        (EuclideanSpace.single 0 1) : E3) = 0 := by
      change (Submodule.span ℝ {B}).starProjection (EuclideanSpace.single 0 1) = 0
      rw [Submodule.starProjection_singleton]
      simp [B, EuclideanSpace.inner_single_left]
    have h := (halg (EuclideanSpace.single 0 1)).1
    refine h.trans ?_
    beta_reduce
    rw [hproj, show ‖(-(2 / (2 * 1)) : ℝ) • B‖ = 1 from hfreq1]
    simp

/-- For a charge `q = -2`, the angular velocity `(qe / (2m)) • B` with `qe = 2` is `B`. -/
private theorem negative_charge_angular_velocity :
    (-((-2 : ℝ) / (2 * 1))) • (EuclideanSpace.single 2 1 : E3) = EuclideanSpace.single 2 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, helectron⟩ :=
    larmor_theorem (q := -2) (m := 1) (by norm_num) one_pos (EuclideanSpace.single 2 1) univ
      isOpen_univ (fun _ _ _ => mem_univ _) (fun _ => 0) continuousOn_const
      (fun θ _ _ => (larmorRotation_zero_right _ θ).symm) univ isOpen_univ
      (fun _ => EuclideanSpace.single 2 1) (mapsTo_univ _ _) (differentiableOn_const _)
      (by simp only [deriv_const']; exact differentiableOn_const _)
  rw [helectron 2 two_pos rfl]
  norm_num

/-- At zero field the general form applies on the non-open set `{0}`, with a force that is not
the zero map: every set is invariant under the identity rotations, and the trajectory stays at
the origin. -/
private theorem zero_field_on_singleton :
    ¬IsOpen ({0} : Set E3) ∧
      MapsTo (fun t : ℝ => larmorRotation ((-(1 / (2 * 1)) : ℝ) • (0 : E3)) t 0) univ {0} := by
  refine ⟨not_isOpen_singleton 0, ?_⟩
  exact (larmor_theorem_of_equivariant (q := 1) (m := 1) one_ne_zero one_pos 0 {0}
    (fun θ x hx => by rw [larmorRotation_zero_left]; exact hx)
    (fun x => if x = 0 then EuclideanSpace.single 0 1 else 0)
    (fun θ x _ => by rw [larmorRotation_zero_left, larmorRotation_zero_left])
    univ isOpen_univ (fun _ => 0) (fun _ _ => rfl) (differentiableOn_const _)
    (by simp only [deriv_const']; exact differentiableOn_const _)).1

end MathlibExtTest.Physics.LarmorTheorem
