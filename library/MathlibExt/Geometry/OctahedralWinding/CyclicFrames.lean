/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OctahedralWinding.RayCrossing
public import MathlibExt.Geometry.OctahedralWinding.BoxWinding
public import MathlibExt.Analysis.QuaternionRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# A family of cyclic frames

A great circle in the unit quaternions gives a rotation path on which
a unit time shift permutes the three columns. Tilting the circle toward a
perpendicular unit quaternion contracts the full three-sector loop.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace MathlibExt.Geometry.OctahedralWinding
open Real Quaternion QuaternionRotation

/-- Three pairwise orthogonal unit vectors in real coordinates. -/
@[expose] public def IsFrame (e : Fin 3 → Coord 3) : Prop :=
  ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0

/-- The quaternion on the contraction of the great circle rotating about
    the main diagonal. The contraction parameter runs from zero to one. -/
@[expose] public def spin (h s : ℝ) : Quaternion ℝ :=
  let a := cos (π * h / 2)
  let b := sin (π * h / 2) * √2 / 2
  let c := a * sin (2 * π * s / 3) * √3 / 3
  ⟨a * cos (2 * π * s / 3), c + b, c - b, c⟩

private lemma spin_unit (h s : ℝ) : normSq (spin h s) = 1 := by
  simp only [spin, normSq_def']
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linear_combination sin_sq_add_cos_sq (π * h * (1 / 2)) +
    cos (π * h * (1 / 2)) ^ 2 * sin_sq_add_cos_sq (π * s * (2 / 3))

private lemma angle_one : cos (2 * π / 3) = -(1/2) ∧ sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_three,
    sin_pi_div_three]
  exact ⟨rfl, rfl⟩

private def cycle : Quaternion ℝ := ⟨-(1/2), 1/2, 1/2, 1/2⟩

private lemma spin_shift (s : ℝ) : spin 0 (s + 1) = spin 0 s * cycle := by
  have h : 2 * π * (s + 1) / 3 = 2 * π * s / 3 + 2 * π / 3 := by ring
  ext <;> simp [spin, cycle, h, cos_add, sin_add, angle_one.1, angle_one.2] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> ring

private lemma cycle_matrix : rotMatrix cycle = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotMatrix, imCoords, imBasis, cycle]

/-- Frame at contraction time `h` and loop parameter `s`, using the columns
of the quaternion rotation matrix. -/
@[expose] public def frame (h s : ℝ) (i : Fin 3) : Coord 3 :=
  fun j => rotMatrix (spin h s) j i

/-- The vectors at every parameter pair are orthonormal, by
`QuaternionRotation.rotMatrix_transpose_mul_self`. -/
public theorem frame_orthogonal (h s : ℝ) : IsFrame (frame h s) := by
  have H := rotMatrix_transpose_mul_self (spin h s)
  rw [spin_unit, one_pow, one_smul] at H
  intro i j
  exact (congrArg (fun A => A i j) H).trans Matrix.one_apply

/-- Loop parameters zero and three give the same frame at every
contraction time. -/
public theorem frame_period (h : ℝ) : frame h 3 = frame h 0 := by
  have H : spin h 3 = spin h 0 := by
    simp [spin, show 2 * π * 3 / 3 = 2 * π by ring]
  funext i j
  simp [frame, H]

/-- At contraction time one the frame is independent of the loop parameter. -/
public theorem frame_end (s : ℝ) : frame 1 s = frame 1 0 := by
  have H : spin 1 s = spin 1 0 := by simp [spin]
  funext i j
  simp [frame, H]

/-- At time zero increasing the loop parameter by one sends the columns
to the old third, first, and second columns, by `QuaternionRotation.rotMatrix_mul`. -/
public theorem frame_shift (s : ℝ) (i : Fin 3) : frame 0 (s + 1) i = frame 0 s (i + 2) := by
  ext j
  unfold frame
  rw [spin_shift, rotMatrix_mul, cycle_matrix, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> norm_num

/-- Every moving frame vector depends smoothly on smooth real parameters
at the given point. -/
public theorem frame_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h s : E → ℝ} {x : E} (hh : ContDiffAt ℝ ∞ h x) (hs : ContDiffAt ℝ ∞ s x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => frame (h z) (s z) i) x := by
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j <;>
    simp only [frame, rotMatrix, imCoords, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, spin] <;> fun_prop

/-- The clockwise multiplier after one time unit has coordinates
`-1/2` and `-√3/2`. -/
public theorem turn_one : turn 1 = (-(1/2) : ℂ) - (√3 : ℝ) / 2 * Complex.I := by
  have h : turn 1 = Complex.exp (↑(-(2 * π / 3)) * Complex.I) := by
    unfold turn
    push_cast
    congr 1
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
    angle_one.1, angle_one.2]
  push_cast
  ring

/-- In an orthonormal frame, the vector formed from the values of a
linear functional along the frame has as coordinates its values on the
standard basis. -/
public theorem frame_reconstruct {e : Fin 3 → Coord 3} (he : IsFrame e)
    (L : Coord 3 →L[ℝ] ℝ) : ∑ i, L (e i) • e i = fun j => L (Pi.single j 1) := by
  let M := Matrix.of e
  have h : M * M.transpose = 1 := by
    ext i j
    exact (he i j).trans Matrix.one_apply.symm
  have ht : M.transpose * M = 1 := mul_eq_one_comm.mp h
  ext j
  have hh : ∑ i, e i j • e i = Pi.single j 1 := by
    ext k
    rw [Finset.sum_apply]
    change (M.transpose * M) j k = _
    rw [ht]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [Finset.sum_apply, ← hh, map_sum]
  simp [mul_comm]

end MathlibExt.Geometry.OctahedralWinding
