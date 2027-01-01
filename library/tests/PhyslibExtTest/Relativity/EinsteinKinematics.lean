/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Relativity.EinsteinKinematics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests of Einstein kinematics

Concrete nonzero boosts, signed light rays, spacelike event differences and moving rods.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace EinsteinKinematicsTest

open EinsteinKinematics LorentzGroup Matrix

/-- The zero boost fixes every time and position. -/
lemma zero_boost (t x : ℝ) :
    boostTime 1 0 t x = t ∧ boostPosition 1 0 t x = x := by
  simp [boostTime, boostPosition]

/-- A nonzero boost of a spacelike separation changes simultaneity and keeps its interval. -/
lemma spacelike_boost :
    boostTime 1 (3 / 5) 0 1 = -(3 / 4) ∧
      boostPosition 1 (3 / 5) 0 1 = 5 / 4 ∧
      boostTime 1 (3 / 5) 0 1 ^ 2 - boostPosition 1 (3 / 5) 0 1 ^ 2 = -1 := by
  norm_num [boostTime, boostPosition, γ]

/-- Reversing a negative boost restores a nonzero event. -/
lemma inverse_negative_boost :
    boostTime 1 (3 / 5) (boostTime 1 (-(3 / 5)) 2 3)
      (boostPosition 1 (-(3 / 5)) 2 3) = 2 ∧
    boostPosition 1 (3 / 5) (boostTime 1 (-(3 / 5)) 2 3)
      (boostPosition 1 (-(3 / 5)) 2 3) = 3 := by
  norm_num [boostTime, boostPosition, γ]

/-- Both light directions survive a nonzero boost with their signs. -/
lemma light_endpoints :
    velocity 1 (3 / 5) 1 = 1 ∧ velocity 1 (3 / 5) (-1) = -1 ∧
      0 < 1 - (1 : ℝ) * (3 / 5) ∧ 0 < 1 - (-1 : ℝ) * (3 / 5) := by
  refine ⟨by norm_num [velocity], by norm_num [velocity], ?_, ?_⟩
  · simpa using velocity_denominator_pos 1 (3 / 5) 1 (by norm_num) (by norm_num)
  · simpa using velocity_denominator_pos 1 (3 / 5) (-1) (by norm_num) (by norm_num)

/-- A backward light ray has the expected transformed worldline under a negative boost. -/
lemma backward_light_worldline :
    boostPosition 1 (-(3 / 5)) 2 (-2) = -boostTime 1 (-(3 / 5)) 2 (-2) := by
  norm_num [boostPosition, boostTime, γ]

/-- On the one-dimensional moving-clock worldline, with zero transverse displacement,
a negative coordinate time difference still has the absolute dilation factor. -/
lemma clock_negative_time :
    boostPosition 1 (3 / 5) (-5) (-3) = 0 ∧
      boostTime 1 (3 / 5) (-5) (-3) = -4 ∧
      |boostTime 1 (3 / 5) (-5) (-3)| < |(-5 : ℝ)| := by
  norm_num [boostPosition, boostTime, γ]

/-- Zero moving-frame coordinate time difference attains equality at a nonzero boost. -/
lemma coordinate_time_equality_zero :
    boostPosition 1 (3 / 5) 0 0 = 0 ∧ |boostTime 1 (3 / 5) 0 0| = |(0 : ℝ)| := by
  norm_num [boostTime, boostPosition, γ]

/-- Both fixed primed rod endpoints are recovered at two unprimed measurement times. -/
lemma rod_endpoints :
    boostPosition 1 (3 / 5) 0 0 = 0 ∧ boostPosition 1 (3 / 5) 0 (8 / 5) = 2 ∧
      boostPosition 1 (3 / 5) 5 3 = 0 ∧ boostPosition 1 (3 / 5) 5 (23 / 5) = 2 ∧
      |(23 / 5 : ℝ) - 3| = |(2 : ℝ) - 0| / γ (3 / 5) := by
  have hx₁ : boostPosition 1 (3 / 5) 5 3 = 0 := by norm_num [boostPosition, γ]
  have hx₂ : boostPosition 1 (3 / 5) 5 (23 / 5) = 2 := by norm_num [boostPosition, γ]
  refine ⟨by norm_num [boostPosition], by norm_num [boostPosition, γ], hx₁, hx₂, ?_⟩
  simpa using rest_rod_length 1 (3 / 5) 5 3 (23 / 5) 0 2 (by norm_num) hx₁ hx₂

/-- An affine worldline with nonzero intercept has the claimed primed slope and intercept. -/
lemma affine_worldline :
    velocity 1 (3 / 5) (1 / 5) = -(5 / 11) ∧
      boostPosition 1 (3 / 5) 2 (7 / 5) =
        (-(5 / 11)) * boostTime 1 (3 / 5) 2 (7 / 5) + 10 / 11 := by
  norm_num [velocity, boostTime, boostPosition, γ]

/-- Changing the unit-system value of the speed of light changes the dimensionless ratio. -/
lemma nonunit_light_speed :
    velocity (⟨2, by norm_num⟩ : SpeedOfLight) 1 2 = 2 ∧
      velocity (⟨2, by norm_num⟩ : SpeedOfLight) (-1) (-2) = -2 ∧
      velocity (⟨2, by norm_num⟩ : SpeedOfLight) 1 0 = -1 := by
  norm_num [velocity]

/-- A nonunit light speed gives nonzero transformed time and position with the correct units. -/
lemma nonunit_boost_coordinates :
    boostTime (⟨2, by norm_num⟩ : SpeedOfLight) (6 / 5) 2 3 = 11 / 8 ∧
      boostPosition (⟨2, by norm_num⟩ : SpeedOfLight) (6 / 5) 2 3 = 3 / 4 ∧
      4 * boostTime (⟨2, by norm_num⟩ : SpeedOfLight) (6 / 5) 2 3 ^ 2 -
        boostPosition (⟨2, by norm_num⟩ : SpeedOfLight) (6 / 5) 2 3 ^ 2 = 7 := by
  refine ⟨by norm_num [boostTime, γ], by norm_num [boostPosition, γ], ?_⟩
  have h := invariant_interval (⟨2, by norm_num⟩ : SpeedOfLight) (6 / 5) 2 3 (by norm_num)
  norm_num at h
  exact h

/-- A spacelike transverse separation satisfies the longitudinal-rest coordinate identity.
Its interval is negative, so it cannot be a single-clock elapsed-time example. -/
lemma transverse_spacelike_coordinates :
    let p : (Fin 1 ⊕ Fin 3) → ℝ := Sum.elim (fun _ => (5 : ℝ)) ![3, 7, -2]
    ((boost (0 : Fin 3) (3 / 5) (by norm_num)).1 *ᵥ p =
      Sum.elim (fun _ => (4 : ℝ)) ![0, 7, -2]) ∧
      (5 ^ 2 - 3 ^ 2 - 7 ^ 2 - (-2) ^ 2 : ℝ) = -37 ∧
      (4 ^ 2 - 0 ^ 2 - 7 ^ 2 - (-2) ^ 2 : ℝ) = -37 := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num⟩
  have h := boost_coordinates_three 1 (3 / 5) 5 3 7 (-2) (by norm_num)
  norm_num [boostTime, boostPosition, γ] at h
  exact h

/-- Simultaneity fails for a spacelike separation, but survives zero boost or zero axis separation. -/
lemma simultaneity_cases :
    boostTime 1 (3 / 5) 0 1 ≠ 0 ∧ boostTime 1 0 0 1 = 0 ∧
      boostTime 1 (3 / 5) 0 0 = 0 := by
  norm_num [boostTime, γ]

/-- Two nonzero frame changes agree with the composite frame velocity. -/
lemma velocity_composition_example :
    velocity 1 (1 / 2) (velocity 1 (1 / 3) (1 / 4)) =
      velocity 1 (5 / 7) (1 / 4) := by
  norm_num [velocity]

/-- Two nonzero coordinate boosts agree with the independently computed composed speed. -/
lemma coordinate_boost_composition :
    boostTime 1 (1 / 2) (boostTime 1 (1 / 3) 2 3) (boostPosition 1 (1 / 3) 2 3) =
      boostTime 1 (5 / 7) 2 3 ∧
    boostPosition 1 (1 / 2) (boostTime 1 (1 / 3) 2 3) (boostPosition 1 (1 / 3) 2 3) =
      boostPosition 1 (5 / 7) 2 3 := by
  constructor
  · have h := boostTime_composition 1 (1 / 3) (1 / 2) 2 3 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · have h := boostPosition_composition 1 (1 / 3) (1 / 2) 2 3 (by norm_num) (by norm_num)
    norm_num at h
    exact h

/-- A causal purely transverse primed worldline uses the unchanged transverse coordinate. -/
lemma purely_transverse_worldline :
    boostPosition 1 (3 / 5) 5 3 = 0 ∧ (2 : ℝ) = (1 / 2) * boostTime 1 (3 / 5) 5 3 ∧
      (3 : ℝ) = (3 / 5) * 5 ∧ (2 : ℝ) = ((1 / 2) / γ (3 / 5)) * 5 := by
  have hx : boostPosition 1 (3 / 5) 5 3 = 0 := by norm_num [boostPosition]
  have hy : (2 : ℝ) = (1 / 2) * boostTime 1 (3 / 5) 5 3 := by norm_num [boostTime, γ]
  refine ⟨hx, hy, ?_⟩
  simpa using transverse_worldline 1 (3 / 5) (1 / 2) 5 3 2 (by norm_num) hx hy

/-- At `c = 1` and `v = 3/5`, the clock clause of `lorentzBoost_kinematics` applies to the
events `(t, x) = (0, 0)` and `(5, 3)`, which share a primed longitudinal coordinate. -/
lemma lorentzBoost_kinematics_clock : ∃ Δt' : ℝ, |Δt'| ≤ |(5 : ℝ) - 0| := by
  have h := lorentzBoost_kinematics 1 (3 / 5) one_pos (by norm_num) 0 0 0 0 3 5 0 0
  simp only at h
  obtain ⟨-, h1, -, -, -⟩ := h
  exact ⟨_, (h1 (by norm_num)).2.1⟩

/-- At `c = 1` and `v = 3/5`, the light-speed clause of `relativistic_composition_of_velocities`
applies to a light ray, and its transverse clause to the event `(t, x) = (5, 3)`. -/
lemma relativistic_composition_of_velocities_light : ∃ u' : ℝ, |u'| = 1 ∧
    ((3 : ℝ), (4 : ℝ), (0 : ℝ)) = (3 / 5 * 5, 1 / γ (3 / 5) * 5, 0) := by
  have h := relativistic_composition_of_velocities 1 (3 / 5) one_pos (by norm_num)
  refine ⟨_, (h.1 1 (by norm_num)).2.2.2.2.2.1.2 (by norm_num), ?_⟩
  have h2 := h.2 1 5 3 4 0 (by norm_num [boostPosition]) (by norm_num [boostTime, γ]) rfl
  simpa using h2

end EinsteinKinematicsTest
