/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.OneThirdPowerLaw
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for the one-third power law

Specializations to the strict interval `[0, 1]` and gain `2`: constant
equi-affine speed implies the one-third power law, which implies the two-thirds
power law, which gives `κv^3 = 8`, which gives back constant equi-affine
speed `2`; and a unit-determinant shear with nonzero translation preserves
equi-affine speeds and lengths. On the same interval, the concrete parabola
`t ↦ (t, t^2/2)` has velocity `(1, t)`, acceleration `(0, 1)` and determinant
`1`, hence constant equi-affine speed `1` with positive speed and curvature;
it satisfies the one-third power law, the two-thirds power law and `κv^3 = 1`
with gain `1`, and its shear image has equi-affine speed `1`. The concrete
trajectory `t ↦ (2t, 2t^2)` has velocity `(2, 4t)`, acceleration `(0, 4)` and
determinant `8`, hence constant equi-affine speed `2` with positive speed and
curvature; it satisfies the one-third power law, the two-thirds power law and
`κv^3 = 8` with gain `2`.

Source: T. Flash and A. A. Handzel, "Affine differential geometry analysis of
human arm movements", Biological Cybernetics 96(6) (2007), 577-601,
https://doi.org/10.1007/s00422-007-0145-5; F. Lacquaniti, C. Terzuolo and
P. Viviani, "The law relating the kinematic and figural aspects of drawing
movements", Acta Psychologica 54 (1983), 115-130.
-/

namespace DomainsTest.Biology.OneThirdPowerLaw

open WantedExt.Biology.OneThirdPowerLawWanted
open scoped Matrix

-- Constant equi-affine speed 2 on the strict interval [0, 1] gives the
-- one-third power law with gain 2.
private theorem const_speed_implies_power_law (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (hx : ContDiffOn ℝ 2 x (Set.Icc 0 1))
    (hv : ∀ t ∈ Set.Icc 0 1, 0 < speed x 0 1 t)
    (hκ : ∀ t ∈ Set.Icc 0 1, 0 < curvature x 0 1 t)
    (h : ∀ t ∈ Set.Icc 0 1, equiAffineSpeed x 0 1 t = 2) :
    ∀ t ∈ Set.Icc 0 1,
      speed x 0 1 t = 2 * (curvature x 0 1 t) ^ (-1 / 3 : ℝ) ∧
      speed x 0 1 t = 2 * (radius x 0 1 t) ^ (1 / 3 : ℝ) :=
  (oneThirdPowerLaw_equiv x 0 1 2 (by norm_num) hx hv hκ (by norm_num)).1.mp h

-- The one-third power law with gain 2 gives the two-thirds power law.
private theorem power_law_implies_angular_law (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (hx : ContDiffOn ℝ 2 x (Set.Icc 0 1))
    (hv : ∀ t ∈ Set.Icc 0 1, 0 < speed x 0 1 t)
    (hκ : ∀ t ∈ Set.Icc 0 1, 0 < curvature x 0 1 t)
    (h : ∀ t ∈ Set.Icc 0 1,
      speed x 0 1 t = 2 * (curvature x 0 1 t) ^ (-1 / 3 : ℝ) ∧
      speed x 0 1 t = 2 * (radius x 0 1 t) ^ (1 / 3 : ℝ)) :
    ∀ t ∈ Set.Icc 0 1,
      angularVelocity x 0 1 t = curvature x 0 1 t * speed x 0 1 t ∧
      angularVelocity x 0 1 t = 2 * (curvature x 0 1 t) ^ (2 / 3 : ℝ) :=
  (oneThirdPowerLaw_equiv x 0 1 2 (by norm_num) hx hv hκ (by norm_num)).2.1.mp h

-- The two-thirds power law with gain 2 gives the cube law κv^3 = 8.
private theorem angular_law_implies_cube_law (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (hx : ContDiffOn ℝ 2 x (Set.Icc 0 1))
    (hv : ∀ t ∈ Set.Icc 0 1, 0 < speed x 0 1 t)
    (hκ : ∀ t ∈ Set.Icc 0 1, 0 < curvature x 0 1 t)
    (h : ∀ t ∈ Set.Icc 0 1,
      angularVelocity x 0 1 t = curvature x 0 1 t * speed x 0 1 t ∧
      angularVelocity x 0 1 t = 2 * (curvature x 0 1 t) ^ (2 / 3 : ℝ)) :
    ∀ t ∈ Set.Icc 0 1, curvature x 0 1 t * (speed x 0 1 t) ^ 3 = 8 := by
  intro t ht
  have h4 := (oneThirdPowerLaw_equiv x 0 1 2 (by norm_num) hx hv hκ
    (by norm_num)).2.2.1.mp h t ht
  have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
  rw [h8] at h4
  exact h4

-- The cube law κv^3 = 8 gives back constant equi-affine speed 2.
private theorem cube_law_implies_const_speed (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (hx : ContDiffOn ℝ 2 x (Set.Icc 0 1))
    (hv : ∀ t ∈ Set.Icc 0 1, 0 < speed x 0 1 t)
    (hκ : ∀ t ∈ Set.Icc 0 1, 0 < curvature x 0 1 t)
    (h : ∀ t ∈ Set.Icc 0 1, curvature x 0 1 t * (speed x 0 1 t) ^ 3 = 8) :
    ∀ t ∈ Set.Icc 0 1, equiAffineSpeed x 0 1 t = 2 := by
  have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
  have h4 : ∀ t ∈ Set.Icc 0 1,
      curvature x 0 1 t * (speed x 0 1 t) ^ 3 = 2 ^ 3 := by
    intro t ht
    rw [h8]
    exact h t ht
  have main := oneThirdPowerLaw_equiv x 0 1 2 (by norm_num) hx hv hκ (by norm_num)
  exact main.1.mpr (main.2.1.mpr (main.2.2.1.mpr h4))

-- A non-identity unit-determinant shear.
private def shear : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

-- A nonzero translation vector.
private def shift : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]

private theorem shear_det : shear.det = 1 := by
  norm_num [shear, Matrix.det_fin_two_of]

-- The shear with nonzero translation preserves equi-affine speeds and lengths.
private theorem shear_preserves_equiAffine (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (hx : ContDiffOn ℝ 2 x (Set.Icc 0 1))
    (hv : ∀ t ∈ Set.Icc 0 1, 0 < speed x 0 1 t)
    (hκ : ∀ t ∈ Set.Icc 0 1, 0 < curvature x 0 1 t) :
    (∀ t ∈ Set.Icc 0 1, equiAffineSpeed (affineImage shear shift x) 0 1 t
      = equiAffineSpeed x 0 1 t)
    ∧ (∀ t ∈ Set.Icc 0 1, equiAffineLength (affineImage shear shift x) 0 1 t
      = equiAffineLength x 0 1 t) :=
  (oneThirdPowerLaw_equiv x 0 1 2 (by norm_num) hx hv hκ
    (by norm_num)).2.2.2 shear shift shear_det

-- Basis vectors for the parabola below.
private noncomputable def e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

-- The parabola `t ↦ (t, t^2/2)` on `[0, 1]`.
private noncomputable def parab : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t => t • e0 + (t ^ 2 / 2) • e1

-- Its velocity `t ↦ (1, t)`.
private noncomputable def parabDot : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t => e0 + t • e1

-- Its acceleration `t ↦ (0, 1)`.
private noncomputable def parabDDot : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun _ => e1

-- Coordinates of the velocity.
private theorem parabDot_coord0 (t : ℝ) : parabDot t 0 = 1 := by
  simp only [parabDot, e0, e1, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul]
  ring

private theorem parabDot_coord1 (t : ℝ) : parabDot t 1 = t := by
  simp only [parabDot, e0, e1, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
  ring

-- Coordinates of the acceleration.
private theorem parabDDot_coord0 (t : ℝ) : parabDDot t 0 = 0 := by
  simp only [parabDDot, e1, Matrix.cons_val_zero]

private theorem parabDDot_coord1 (t : ℝ) : parabDDot t 1 = 1 := by
  simp only [parabDDot, e1, Matrix.cons_val_one, Matrix.cons_val_zero]

-- The velocity is the derivative of the parabola.
private theorem parab_hasDerivAt (t : ℝ) : HasDerivAt parab (parabDot t) t := by
  have h1 : HasDerivAt (fun s : ℝ => s • e0) ((1:ℝ) • e0) t :=
    (hasDerivAt_id' t).smul_const e0
  have hsq : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
    (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  have hdiv : HasDerivAt (fun s : ℝ => s * s / 2) ((1 * t + t * 1) / 2) t :=
    hsq.div_const 2
  have heq : (fun s : ℝ => s ^ 2 / 2) = fun s => s * s / 2 := by
    funext s
    rw [pow_two]
  have hbase : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((1 * t + t * 1) / 2) t := by
    rw [heq]
    exact hdiv
  have hscalar : ((1:ℝ) * t + t * 1) / 2 = t := by ring
  have h2 : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) • e1) (t • e1) t := by
    have h := hbase.smul_const e1
    rw [hscalar] at h
    exact h
  have h := h1.add h2
  have hval : (1:ℝ) • e0 + t • e1 = parabDot t := by
    simp only [parabDot, one_smul]
  have h' : HasDerivAt parab ((1:ℝ) • e0 + t • e1) t := h
  rw [hval] at h'
  exact h'

-- The acceleration is the derivative of the velocity.
private theorem parabDot_hasDerivAt (t : ℝ) :
    HasDerivAt parabDot (parabDDot t) t := by
  have h1 : HasDerivAt (fun _ : ℝ => e0) 0 t := hasDerivAt_const t e0
  have h2 : HasDerivAt (fun s : ℝ => s • e1) (e1) t := by
    simpa using (hasDerivAt_id' t).smul_const e1
  have h := h1.add h2
  have hval : (0:EuclideanSpace ℝ (Fin 2)) + e1 = parabDDot t := by
    simp only [parabDDot, zero_add]
  have h' : HasDerivAt parabDot (0 + e1) t := h
  rw [hval] at h'
  exact h'

-- First derivative of the parabola within `[0, 1]`.
private theorem parab_derivWithin (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    derivWithin parab (Set.Icc 0 1) t = parabDot t :=
  (parab_hasDerivAt t).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)).uniqueDiffWithinAt ht)

-- Second derivative of the parabola within `[0, 1]`.
private theorem parab_accel (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    accel parab 0 1 t = parabDDot t := by
  have hcongr : Set.EqOn (fun s => derivWithin parab (Set.Icc 0 1) s)
      parabDot (Set.Icc 0 1) := fun s hs => parab_derivWithin s hs
  have h1 : derivWithin (fun s => derivWithin parab (Set.Icc 0 1) s)
      (Set.Icc 0 1) t = derivWithin parabDot (Set.Icc 0 1) t :=
    derivWithin_congr hcongr (hcongr ht)
  have h2 : derivWithin parabDot (Set.Icc 0 1) t = parabDDot t :=
    (parabDot_hasDerivAt t).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)).uniqueDiffWithinAt ht)
  simp only [accel, h1, h2]

-- The determinant of velocity and acceleration is constantly `1`.
private theorem parab_det (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    planarDet (derivWithin parab (Set.Icc 0 1) t) (accel parab 0 1 t) = 1 := by
  rw [parab_derivWithin t ht, parab_accel t ht]
  have hdet : planarDet (parabDot t) (parabDDot t)
      = (parabDot t) 0 * (parabDDot t) 1 - (parabDot t) 1 * (parabDDot t) 0 :=
    Matrix.det_fin_two_of _ _ _ _
  rw [hdet, parabDot_coord0, parabDot_coord1, parabDDot_coord0, parabDDot_coord1]
  ring

-- The parabola is `C^2` on `[0, 1]`.
private theorem parab_contDiff : ContDiffOn ℝ 2 parab (Set.Icc 0 1) := by
  have h1 : ContDiffOn ℝ 2 (fun t : ℝ => t • e0) (Set.Icc 0 1) :=
    contDiffOn_id.smul_const e0
  have h2 : ContDiffOn ℝ 2 (fun t : ℝ => (t ^ 2 / 2) • e1) (Set.Icc 0 1) :=
    ((contDiffOn_id.pow 2).div_const 2).smul_const e1
  exact h1.add h2

-- The parabola's equi-affine speed is constantly `1` on `[0, 1]`.
private theorem parab_equiAffineSpeed :
    ∀ t ∈ Set.Icc 0 1, equiAffineSpeed parab 0 1 t = 1 := by
  intro t ht
  have hdet := parab_det t ht
  simp only [equiAffineSpeed, hdet, abs_one, Real.one_rpow]

-- The parabola has positive speed on `[0, 1]`.
private theorem parab_speed_pos :
    ∀ t ∈ Set.Icc 0 1, 0 < speed parab 0 1 t := by
  intro t ht
  have hderiv := parab_derivWithin t ht
  have h1 : parabDot t 0 = 1 := parabDot_coord0 t
  have hne : parabDot t ≠ 0 := by
    intro h0
    rw [h0, PiLp.zero_apply] at h1
    exact zero_ne_one h1
  simp only [speed, hderiv]
  exact norm_pos_iff.mpr hne

-- The parabola has positive curvature on `[0, 1]`.
private theorem parab_curvature_pos :
    ∀ t ∈ Set.Icc 0 1, 0 < curvature parab 0 1 t := by
  intro t ht
  have hdet : |planarDet (derivWithin parab (Set.Icc 0 1) t)
      (accel parab 0 1 t)| = 1 := by
    rw [parab_det t ht, abs_one]
  have hpos := parab_speed_pos t ht
  simp only [curvature, hdet]
  exact div_pos one_pos (pow_pos hpos 3)

-- The parabola satisfies the one-third power law with gain `1`.
private theorem parab_power_law :
    ∀ t ∈ Set.Icc 0 1,
      speed parab 0 1 t = 1 * (curvature parab 0 1 t) ^ (-1 / 3 : ℝ) ∧
      speed parab 0 1 t = 1 * (radius parab 0 1 t) ^ (1 / 3 : ℝ) := by
  have main := oneThirdPowerLaw_equiv parab 0 1 1 (by norm_num) parab_contDiff
    parab_speed_pos parab_curvature_pos (by norm_num)
  exact main.1.mp parab_equiAffineSpeed

-- The parabola satisfies the two-thirds power law with gain `1`.
private theorem parab_angular_law :
    ∀ t ∈ Set.Icc 0 1,
      angularVelocity parab 0 1 t
        = curvature parab 0 1 t * speed parab 0 1 t ∧
      angularVelocity parab 0 1 t
        = 1 * (curvature parab 0 1 t) ^ (2 / 3 : ℝ) := by
  have main := oneThirdPowerLaw_equiv parab 0 1 1 (by norm_num) parab_contDiff
    parab_speed_pos parab_curvature_pos (by norm_num)
  exact main.2.1.mp parab_power_law

-- The parabola satisfies `κv^3 = 1`.
private theorem parab_cube_law :
    ∀ t ∈ Set.Icc 0 1,
      curvature parab 0 1 t * (speed parab 0 1 t) ^ 3 = 1 := by
  have main := oneThirdPowerLaw_equiv parab 0 1 1 (by norm_num) parab_contDiff
    parab_speed_pos parab_curvature_pos (by norm_num)
  have h := main.2.2.1.mp parab_angular_law
  intro t ht
  have ht' := h t ht
  simpa using ht'

-- The shear image of the parabola has equi-affine speed `1`.
private theorem parab_shear_equiAffineSpeed :
    ∀ t ∈ Set.Icc 0 1,
      equiAffineSpeed (affineImage shear shift parab) 0 1 t = 1 := by
  have main := oneThirdPowerLaw_equiv parab 0 1 1 (by norm_num) parab_contDiff
    parab_speed_pos parab_curvature_pos (by norm_num)
  intro t ht
  have hinv := (main.2.2.2 shear shift shear_det).1 t ht
  rw [hinv]
  exact parab_equiAffineSpeed t ht

-- The trajectory `t ↦ (2t, 2t^2)` on `[0, 1]`.
private noncomputable def traj2 : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t => (2 * t) • e0 + (2 * t ^ 2) • e1

-- Its velocity `t ↦ (2, 4t)`.
private noncomputable def traj2Dot : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t => (2 : ℝ) • e0 + (4 * t) • e1

-- Its acceleration `t ↦ (0, 4)`.
private noncomputable def traj2DDot : ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun _ => (4 : ℝ) • e1

-- Coordinates of the velocity.
private theorem traj2Dot_coord0 (t : ℝ) : traj2Dot t 0 = 2 := by
  simp only [traj2Dot, e0, e1, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul]
  ring

private theorem traj2Dot_coord1 (t : ℝ) : traj2Dot t 1 = 4 * t := by
  simp only [traj2Dot, e0, e1, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
  ring

-- Coordinates of the acceleration.
private theorem traj2DDot_coord0 (t : ℝ) : traj2DDot t 0 = 0 := by
  simp only [traj2DDot, e1, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
    mul_zero]

private theorem traj2DDot_coord1 (t : ℝ) : traj2DDot t 1 = 4 := by
  simp only [traj2DDot, e1, PiLp.smul_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_eq_mul, mul_one]

-- The velocity is the derivative of the trajectory.
private theorem traj2_hasDerivAt (t : ℝ) : HasDerivAt traj2 (traj2Dot t) t := by
  have hbase1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have h1 : HasDerivAt (fun s : ℝ => (2 * s) • e0) ((2 : ℝ) • e0) t :=
    hbase1.smul_const e0
  have hsq : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
    (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  have hmul : HasDerivAt (fun s : ℝ => 2 * (s * s)) (2 * (1 * t + t * 1)) t :=
    hsq.const_mul 2
  have heq : (fun s : ℝ => 2 * s ^ 2) = fun s => 2 * (s * s) := by
    funext s
    rw [pow_two]
  have hbase : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (2 * (1 * t + t * 1)) t := by
    rw [heq]
    exact hmul
  have hscalar : 2 * (1 * t + t * 1) = 4 * t := by ring
  have h2 : HasDerivAt (fun s : ℝ => (2 * s ^ 2) • e1) ((4 * t) • e1) t := by
    have h := hbase.smul_const e1
    rw [hscalar] at h
    exact h
  have h := h1.add h2
  have hval : (2 : ℝ) • e0 + (4 * t) • e1 = traj2Dot t := by
    simp only [traj2Dot]
  have h' : HasDerivAt traj2 ((2 : ℝ) • e0 + (4 * t) • e1) t := h
  rw [hval] at h'
  exact h'

-- The acceleration is the derivative of the velocity.
private theorem traj2Dot_hasDerivAt (t : ℝ) :
    HasDerivAt traj2Dot (traj2DDot t) t := by
  have h1 : HasDerivAt (fun _ : ℝ => (2 : ℝ) • e0) 0 t :=
    hasDerivAt_const t ((2 : ℝ) • e0)
  have hbase : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    simpa using (hasDerivAt_id' t).const_mul 4
  have h2 : HasDerivAt (fun s : ℝ => (4 * s) • e1) ((4 : ℝ) • e1) t :=
    hbase.smul_const e1
  have h := h1.add h2
  have hval : (0 : EuclideanSpace ℝ (Fin 2)) + (4 : ℝ) • e1 = traj2DDot t := by
    simp only [traj2DDot, zero_add]
  have h' : HasDerivAt traj2Dot (0 + (4 : ℝ) • e1) t := h
  rw [hval] at h'
  exact h'

-- First derivative of the trajectory within `[0, 1]`.
private theorem traj2_derivWithin (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    derivWithin traj2 (Set.Icc 0 1) t = traj2Dot t :=
  (traj2_hasDerivAt t).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)).uniqueDiffWithinAt ht)

-- Second derivative of the trajectory within `[0, 1]`.
private theorem traj2_accel (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    accel traj2 0 1 t = traj2DDot t := by
  have hcongr : Set.EqOn (fun s => derivWithin traj2 (Set.Icc 0 1) s)
      traj2Dot (Set.Icc 0 1) := fun s hs => traj2_derivWithin s hs
  have h1 : derivWithin (fun s => derivWithin traj2 (Set.Icc 0 1) s)
      (Set.Icc 0 1) t = derivWithin traj2Dot (Set.Icc 0 1) t :=
    derivWithin_congr hcongr (hcongr ht)
  have h2 : derivWithin traj2Dot (Set.Icc 0 1) t = traj2DDot t :=
    (traj2Dot_hasDerivAt t).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)).uniqueDiffWithinAt ht)
  simp only [accel, h1, h2]

-- The determinant of velocity and acceleration is constantly `8`.
private theorem traj2_det (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    planarDet (derivWithin traj2 (Set.Icc 0 1) t) (accel traj2 0 1 t) = 8 := by
  rw [traj2_derivWithin t ht, traj2_accel t ht]
  have hdet : planarDet (traj2Dot t) (traj2DDot t)
      = (traj2Dot t) 0 * (traj2DDot t) 1 - (traj2Dot t) 1 * (traj2DDot t) 0 :=
    Matrix.det_fin_two_of _ _ _ _
  rw [hdet, traj2Dot_coord0, traj2Dot_coord1, traj2DDot_coord0, traj2DDot_coord1]
  ring

-- The trajectory is `C^2` on `[0, 1]`.
private theorem traj2_contDiff : ContDiffOn ℝ 2 traj2 (Set.Icc 0 1) := by
  have h1 : ContDiffOn ℝ 2 (fun t : ℝ => (2 * t) • e0) (Set.Icc 0 1) :=
    (contDiffOn_const.mul contDiffOn_id).smul_const e0
  have h2 : ContDiffOn ℝ 2 (fun t : ℝ => (2 * t ^ 2) • e1) (Set.Icc 0 1) :=
    (contDiffOn_const.mul (contDiffOn_id.pow 2)).smul_const e1
  exact h1.add h2

-- The trajectory's equi-affine speed is constantly `2` on `[0, 1]`.
private theorem traj2_equiAffineSpeed :
    ∀ t ∈ Set.Icc 0 1, equiAffineSpeed traj2 0 1 t = 2 := by
  intro t ht
  have hdet := traj2_det t ht
  have hrpow : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    have h13 : (1 / 3 : ℝ) = ((((3 : ℕ)) : ℝ))⁻¹ := by rw [one_div]; norm_num
    rw [h8, h13]
    exact Real.pow_rpow_inv_natCast (n := 3) (by norm_num) (by norm_num)
  simp only [equiAffineSpeed, hdet, abs_of_pos (by norm_num : (0:ℝ) < 8), hrpow]

-- The trajectory has positive speed on `[0, 1]`.
private theorem traj2_speed_pos :
    ∀ t ∈ Set.Icc 0 1, 0 < speed traj2 0 1 t := by
  intro t ht
  have hderiv := traj2_derivWithin t ht
  have h1 : traj2Dot t 0 = 2 := traj2Dot_coord0 t
  have hne : traj2Dot t ≠ 0 := by
    intro h0
    rw [h0, PiLp.zero_apply] at h1
    exact (by norm_num : (0:ℝ) ≠ 2) h1
  simp only [speed, hderiv]
  exact norm_pos_iff.mpr hne

-- The trajectory has positive curvature on `[0, 1]`.
private theorem traj2_curvature_pos :
    ∀ t ∈ Set.Icc 0 1, 0 < curvature traj2 0 1 t := by
  intro t ht
  have hdet : |planarDet (derivWithin traj2 (Set.Icc 0 1) t)
      (accel traj2 0 1 t)| = 8 := by
    rw [traj2_det t ht, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have hpos := traj2_speed_pos t ht
  simp only [curvature, hdet]
  exact div_pos (by norm_num) (pow_pos hpos 3)

-- The trajectory satisfies the one-third power law with gain `2`.
private theorem traj2_power_law :
    ∀ t ∈ Set.Icc 0 1,
      speed traj2 0 1 t = 2 * (curvature traj2 0 1 t) ^ (-1 / 3 : ℝ) ∧
      speed traj2 0 1 t = 2 * (radius traj2 0 1 t) ^ (1 / 3 : ℝ) := by
  have main := oneThirdPowerLaw_equiv traj2 0 1 2 (by norm_num) traj2_contDiff
    traj2_speed_pos traj2_curvature_pos (by norm_num)
  exact main.1.mp traj2_equiAffineSpeed

-- The trajectory satisfies the two-thirds power law with gain `2`.
private theorem traj2_angular_law :
    ∀ t ∈ Set.Icc 0 1,
      angularVelocity traj2 0 1 t
        = curvature traj2 0 1 t * speed traj2 0 1 t ∧
      angularVelocity traj2 0 1 t
        = 2 * (curvature traj2 0 1 t) ^ (2 / 3 : ℝ) := by
  have main := oneThirdPowerLaw_equiv traj2 0 1 2 (by norm_num) traj2_contDiff
    traj2_speed_pos traj2_curvature_pos (by norm_num)
  exact main.2.1.mp traj2_power_law

-- The trajectory satisfies `κv^3 = 8`.
private theorem traj2_cube_law :
    ∀ t ∈ Set.Icc 0 1,
      curvature traj2 0 1 t * (speed traj2 0 1 t) ^ 3 = 8 := by
  have main := oneThirdPowerLaw_equiv traj2 0 1 2 (by norm_num) traj2_contDiff
    traj2_speed_pos traj2_curvature_pos (by norm_num)
  have h := main.2.2.1.mp traj2_angular_law
  have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
  intro t ht
  have ht' := h t ht
  rwa [h8] at ht'

end DomainsTest.Biology.OneThirdPowerLaw
