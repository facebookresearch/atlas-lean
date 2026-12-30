/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.HardSphereDynamics

/-!
# Tests for hard-sphere dynamics

* In the plane, the collision law keeps the sum of the two velocities, and for a unit vector `ν`
  it keeps the sum of the squared speeds and reverses `ν · (v_i - v_j)`.
* Two spheres of diameter `1` in the plane, at `-e` and `e` with velocities `e` and `-e`, where `e`
  is the unit vector along the first axis, start in the phase space. Their motion has the
  collision event `1` at time `1/2`, with the velocities exchanged, and no event `2`; it is not
  pathological, and it is at the configuration with positions `-e` and `e` and velocities `-e`
  and `e` at time `1`.
* Three spheres of diameter `1` in the plane, at `-2e`, `0` and `2e` with velocities `e`, `0` and
  `-e`, have a pathological motion.
-/

namespace MathlibExtTest.HardSphereDynamics

open MathlibExt.Dynamics.HardSphereDynamics
open scoped RealInnerProductSpace

/-! ### The collision law -/

/-- In the plane, the collision law keeps the sum of the two velocities. -/
example (ν vi vj : EuclideanSpace ℝ (Fin 2)) :
    (collisionVelocities ν vi vj).1 + (collisionVelocities ν vi vj).2 = vi + vj := by
  rw [collisionVelocities_def]
  module

/-- In the plane, for a unit vector `ν`, the collision law keeps the sum of the squared speeds. -/
example (ν vi vj : EuclideanSpace ℝ (Fin 2)) (hν : ‖ν‖ = 1) :
    ‖(collisionVelocities ν vi vj).1‖ ^ 2 + ‖(collisionVelocities ν vi vj).2‖ ^ 2 =
      ‖vi‖ ^ 2 + ‖vj‖ ^ 2 := by
  rw [collisionVelocities_def]
  have ha : ⟪vi, ν⟫ - ⟪vj, ν⟫ = ⟪ν, vi - vj⟫ := by rw [← inner_sub_left, real_inner_comm]
  simp only [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, hν, mul_one, sq_abs]
  linear_combination (-2 * ⟪ν, vi - vj⟫) * ha

/-- In the plane, for a unit vector `ν`, the collision law reverses `ν · (v_i - v_j)`. -/
example (ν vi vj : EuclideanSpace ℝ (Fin 2)) (hν : ‖ν‖ = 1) :
    ⟪ν, (collisionVelocities ν vi vj).1 - (collisionVelocities ν vi vj).2⟫ = -⟪ν, vi - vj⟫ := by
  rw [collisionVelocities_def]
  have h : vi - ⟪ν, vi - vj⟫ • ν - (vj + ⟪ν, vi - vj⟫ • ν) =
      (vi - vj) - (2 * ⟪ν, vi - vj⟫) • ν := by
    module
  simp only
  rw [h, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]
  ring

/-! ### Spheres on a line -/

/-- The unit vector along the first axis of the plane. -/
private noncomputable def e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The vector `e` has norm `1`. -/
private theorem norm_e : ‖e‖ = 1 := by
  simp [e, PiLp.norm_single]

/-- The vector `e` has `e · e = 1`. -/
private theorem inner_e : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e, one_pow]

/-- The configuration of spheres at the positions `p i • e` with the velocities `w i • e`. -/
private noncomputable def lineConfig {N : ℕ} (p w : Fin N → ℝ) : Config 2 N :=
  (fun i => p i • e, fun i => w i • e)

/-- Free flight for time `t` from `lineConfig p w` gives `lineConfig (p + t w) w`. -/
private theorem freeFlight_lineConfig {N : ℕ} (p w : Fin N → ℝ) (t : ℝ) :
    freeFlight t (lineConfig p w) = lineConfig (fun i => p i + t * w i) w := by
  rw [freeFlight_def]
  exact Prod.ext (funext fun i => by simp [lineConfig, add_smul, smul_smul]) rfl

/-- In `lineConfig p w`, the spheres `i` and `j` of diameter `1` touch exactly when `i ≠ j` and
`|p i - p j| = 1`. -/
private theorem inContact_lineConfig {N : ℕ} (p w : Fin N → ℝ) (i j : Fin N) :
    InContact 1 (lineConfig p w) i j ↔ i ≠ j ∧ |p i - p j| = 1 := by
  rw [inContact_iff]
  simp only [lineConfig, ← sub_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs]

/-- In `lineConfig p w`, `ν_ij · (v_i - v_j) = (p i - p j) (w i - w j)` for diameter `1`. -/
private theorem inner_lineConfig {N : ℕ} (p w : Fin N → ℝ) (i j : Fin N) :
    ⟪(1 : ℝ)⁻¹ • ((lineConfig p w).1 i - (lineConfig p w).1 j),
        (lineConfig p w).2 i - (lineConfig p w).2 j⟫ = (p i - p j) * (w i - w j) := by
  simp only [lineConfig, inv_one, one_smul, ← sub_smul, real_inner_smul_left,
    real_inner_smul_right, inner_e, mul_one]
  ring

/-! ### Two spheres colliding head-on -/

/-- Two spheres at `-e` and `e` with velocities `e` and `-e`. -/
private noncomputable def headOn : Config 2 2 := lineConfig ![-1, 1] ![1, -1]

/-- The two spheres at `-e / 2` and `e / 2` with the velocities `-e` and `e`. -/
private noncomputable def afterCollision : Config 2 2 := lineConfig ![-1 / 2, 1 / 2] ![-1, 1]

/-- With diameter `1`, the two spheres start in the phase space. -/
example : headOn ∈ phaseSpace 2 2 1 := by
  rw [mem_phaseSpace_iff]
  intro i j hij
  have h := (inContact_lineConfig ![-1, 1] ![1, -1] i j).not
  simp only [headOn, lineConfig, ← sub_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs]
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num [abs_of_neg, abs_of_pos]

/-- With diameter `1`, the next contact time of the two spheres is `1/2`. -/
private theorem nextContactTime_headOn : nextContactTime 1 headOn = some (1 / 2) := by
  have hmem : ∀ t : ℝ, (0 < t ∧ ∃ i j, InContact 1 (freeFlight t headOn) i j) ↔
      0 < t ∧ (|2 * t - 2| = 1) := by
    intro t
    simp only [headOn, freeFlight_lineConfig, inContact_lineConfig]
    constructor
    · rintro ⟨ht, i, j, hij, h⟩
      refine ⟨ht, ?_⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp at h
        convert h using 2
        ring
      · simp at h
        rw [← abs_neg]
        convert h using 2
        ring
      · exact absurd rfl hij
    · rintro ⟨ht, h⟩
      refine ⟨ht, 0, 1, by decide, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      convert h using 2
      ring
  rw [nextContactTime_eq_some_iff]
  have hS : {t : ℝ | 0 < t ∧ ∃ i j, InContact 1 (freeFlight t headOn) i j} =
      {t : ℝ | 0 < t ∧ |2 * t - 2| = 1} := Set.ext hmem
  rw [hS]
  have hleast : IsLeast {t : ℝ | 0 < t ∧ |2 * t - 2| = 1} (1 / 2) := by
    refine ⟨⟨by norm_num, by norm_num [abs_of_neg]⟩, fun t ⟨ht, h⟩ => ?_⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h <;> linarith
  exact ⟨hleast.nonempty, hleast.csInf_eq⟩

/-- Free flight for time `1/2` moves the two spheres to `-e / 2` and `e / 2` and keeps their
velocities `e` and `-e`. -/
private theorem freeFlight_headOn :
    freeFlight (1 / 2) headOn = lineConfig ![-1 / 2, 1 / 2] ![1, -1] := by
  rw [headOn, freeFlight_lineConfig]
  congr 1
  funext i
  fin_cases i <;> norm_num

/-- With diameter `1`, the two spheres at `-e / 2` and `e / 2` with velocities `e` and `-e` are not
a singular contact. -/
private theorem not_isSingularContact_headOn :
    ¬IsSingularContact 1 (lineConfig ![-1 / 2, 1 / 2] ![1, -1]) := by
  simp only [isSingularContact_iff, inner_lineConfig, inContact_lineConfig]
  rintro (⟨i, j, k, hjk, ⟨hij, -⟩, ⟨hik, -⟩⟩ | ⟨i, j, ⟨hij, -⟩, h⟩)
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at h

/-- With diameter `1`, the collisions of the two spheres at `-e / 2` and `e / 2` with velocities
`e` and `-e` exchange their velocities. -/
private theorem collide_headOn :
    collide 1 (lineConfig ![-1 / 2, 1 / 2] ![1, -1]) = afterCollision := by
  rw [collide_def, afterCollision]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Fin.sum_univ_two, inContact_lineConfig, inner_lineConfig]
  fin_cases i <;> norm_num [lineConfig, abs_of_neg] <;> module

/-- With diameter `1`, the two spheres at `-e / 2` and `e / 2` with velocities `-e` and `e` never
touch again. -/
private theorem nextContactTime_afterCollision : nextContactTime 1 afterCollision = none := by
  refine Option.eq_none_iff_forall_ne_some.mpr fun s hs => ?_
  obtain ⟨⟨t, ht, i, j, hij⟩, -⟩ := nextContactTime_eq_some_iff.mp hs
  rw [afterCollision, freeFlight_lineConfig, inContact_lineConfig] at hij
  obtain ⟨hne, h⟩ := hij
  fin_cases i <;> fin_cases j <;> simp at hne h <;>
    rcases (abs_eq zero_le_one).mp h with h | h <;> linarith

/-- With diameter `1`, the collision event `1` of the two spheres is at time `1/2`, with the
spheres at `-e / 2` and `e / 2` and velocities `-e` and `e`. -/
private theorem collisionEvent_headOn_one :
    collisionEvent 1 headOn 1 = some (1 / 2, afterCollision) := by
  rw [collisionEvent_succ, collisionEvent_zero, Option.bind_some, nextContactTime_headOn,
    Option.bind_some, freeFlight_headOn]
  simp only [not_isSingularContact_headOn, ↓reduceIte, collide_headOn, zero_add]

/-- With diameter `1`, the motion of the two spheres has no collision event `k + 2`. -/
private theorem collisionEvent_headOn_add_two (k : ℕ) : collisionEvent 1 headOn (k + 2) = none := by
  induction k with
  | zero =>
    rw [collisionEvent_succ, collisionEvent_headOn_one, Option.bind_some,
      nextContactTime_afterCollision, Option.bind_none]
  | succ k ih => rw [collisionEvent_succ, ih, Option.bind_none]

/-- With diameter `1`, the motion of the two spheres has the collision event `1` at time `1/2`,
with the velocities `-e` and `e`, and no collision event `2`. -/
example : collisionEvent 1 headOn 1 = some (1 / 2, lineConfig ![-1 / 2, 1 / 2] ![-1, 1]) ∧
    collisionEvent 1 headOn 2 = none :=
  ⟨collisionEvent_headOn_one, collisionEvent_headOn_add_two 0⟩

/-- With diameter `1`, the motion of the two spheres is not pathological. -/
example : ¬IsPathological 1 headOn := by
  rw [isPathological_iff]
  rintro (⟨k, tk, Zk, s, hk, hs, hsing⟩ | ⟨T, hT⟩)
  · rcases k with _ | _ | k
    · rw [collisionEvent_zero, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨-, rfl⟩ := hk
      rw [nextContactTime_headOn, Option.some.injEq] at hs
      subst hs
      rw [freeFlight_headOn] at hsing
      exact not_isSingularContact_headOn hsing
    · rw [collisionEvent_headOn_one, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨-, rfl⟩ := hk
      rw [nextContactTime_afterCollision] at hs
      cases hs
    · rw [collisionEvent_headOn_add_two] at hk
      cases hk
  · obtain ⟨tk, Zk, hk, -⟩ := hT 2
    rw [collisionEvent_headOn_add_two 0] at hk
    cases hk

/-- With diameter `1`, the motion of the two spheres is at time `1` at the configuration with
positions `-e` and `e` and velocities `-e` and `e`. -/
example : TrajectoryAt 1 headOn 1 (lineConfig ![-1, 1] ![-1, 1]) := by
  rw [trajectoryAt_iff]
  refine ⟨1, 1 / 2, afterCollision, collisionEvent_headOn_one, by norm_num, fun s hs => ?_, ?_⟩
  · rw [nextContactTime_afterCollision] at hs
    cases hs
  · rw [afterCollision, freeFlight_lineConfig]
    congr 1
    funext i
    fin_cases i <;> norm_num

/-! ### Three spheres meeting at once -/

/-- Three spheres at `-2e`, `0` and `2e` with velocities `e`, `0` and `-e`. -/
private noncomputable def tripleMeeting : Config 2 3 := lineConfig ![-2, 0, 2] ![1, 0, -1]

/-- With diameter `1`, the motion of the three spheres is pathological. -/
example : IsPathological 1 tripleMeeting := by
  have hleast :
      IsLeast {t : ℝ | 0 < t ∧ ∃ i j, InContact 1 (freeFlight t tripleMeeting) i j} 1 := by
    refine ⟨⟨one_pos, 0, 1, ?_⟩, fun t ⟨ht, i, j, hij⟩ => ?_⟩
    · rw [tripleMeeting, freeFlight_lineConfig, inContact_lineConfig]
      norm_num
    · rw [tripleMeeting, freeFlight_lineConfig, inContact_lineConfig] at hij
      obtain ⟨hne, h⟩ := hij
      fin_cases i <;> fin_cases j <;> simp at hne h <;>
        rcases (abs_eq zero_le_one).mp h with h | h <;> linarith
  have hnext : nextContactTime 1 tripleMeeting = some 1 :=
    nextContactTime_eq_some_iff.mpr ⟨hleast.nonempty, hleast.csInf_eq⟩
  rw [isPathological_iff]
  refine Or.inl ⟨0, 0, tripleMeeting, 1, collisionEvent_zero 1 tripleMeeting, hnext, ?_⟩
  -- At time `1` the middle sphere touches both others.
  rw [isSingularContact_iff]
  refine Or.inl ⟨1, 0, 2, by decide, ?_, ?_⟩ <;>
    rw [tripleMeeting, freeFlight_lineConfig, inContact_lineConfig] <;> norm_num

end MathlibExtTest.HardSphereDynamics
