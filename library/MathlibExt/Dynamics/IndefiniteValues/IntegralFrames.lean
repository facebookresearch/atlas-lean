/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.TransverseProjection
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Integral changes of frame in dimension three

Work with real matrices throughout. Changes of frame on the right come
from integral matrices of determinant one. Two applications of the
two-dimensional Bézout construction extract a primitive first column.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- The real coordinate space of a ternary form. -/
abbrev V3 := Fin 3 → ℝ

/-- Integer columns in dimension three. -/
abbrev Z3 := Fin 3 → ℤ

/-- Real three-by-three matrices, without any invertibility condition. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- An integer column viewed over the reals. -/
def realCol (z : Z3) : V3 := fun i => (z i : ℝ)

/-- A real matrix coming from a determinant-one integral matrix. -/
def Change (g : M3) : Prop :=
  ∃ a : Matrix (Fin 3) (Fin 3) ℤ, a.det = 1 ∧ (Int.castRingHom ℝ).mapMatrix a = g

/-- The identity is an integral change of frame. -/
theorem change_one : Change 1 := ⟨1, Matrix.det_one, map_one _⟩

/-- The determinant of an integral change of frame is one, by `RingHom.map_det`. -/
theorem Change.det {g : M3} (h : Change g) : g.det = 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [← RingHom.map_det, ha, map_one]

/-- Compose two integral changes of frame. -/
theorem Change.mul {g f : M3} (hg : Change g) (hf : Change f) : Change (g * f) := by
  obtain ⟨a, ha, rfl⟩ := hg
  obtain ⟨b, hb, rfl⟩ := hf
  exact ⟨a * b, by rw [Matrix.det_mul, ha, hb, one_mul], map_mul _ _ _⟩

/-- The inverse of an integral change of frame is integral of determinant one.
Use `Matrix.nonsing_inv_mul` over the integers. -/
theorem Change.inv {g : M3} (hg : Change g) : Change g⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := hg
  have he := Matrix.nonsing_inv_mul a (by rw [ha]; exact isUnit_one)
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, ha, mul_one, Matrix.det_one] at hd
  exact ⟨a⁻¹, hd, (Matrix.inv_eq_left_inv (by rw [← map_mul, he, map_one])).symm⟩

/-- An integral change sends each integer column to an integer column, by
`RingHom.map_mulVec`. -/
theorem Change.column {g : M3} (hg : Change g) (z : Z3) :
    ∃ w : Z3, g.mulVec (realCol z) = realCol w := by
  obtain ⟨a, _, rfl⟩ := hg
  exact ⟨a.mulVec z, funext fun i => ((Int.castRingHom ℝ).map_mulVec a z i).symm⟩

/-- For a change of frame and a nonzero integer column the image is again
a nonzero integer column. -/
theorem Change.nonzero {g : M3} (hg : Change g) {z : Z3} (hz : z ≠ 0) :
    ∃ w : Z3, w ≠ 0 ∧ g.mulVec (realCol z) = realCol w := by
  obtain ⟨w, hw⟩ := hg.column z
  refine ⟨w, ?_, hw⟩
  rintro rfl
  have hh := congrArg g⁻¹.mulVec hw
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g (by rw [hg.det]; exact isUnit_one),
    Matrix.one_mulVec, show realCol 0 = 0 by ext; simp [realCol], Matrix.mulVec_zero] at hh
  exact hz (funext fun i => by simpa [realCol] using congrFun hh i)

/-- Every nonzero integer column is a nonzero integer multiple of the
first column of an integral determinant-one matrix. -/
theorem extend_column {z : Z3} (hz : z ≠ 0) :
    ∃ (d : ℤ) (g : M3), d ≠ 0 ∧ Change g ∧ realCol z = (d : ℝ) • g.col 0 := by
  obtain ⟨a, i, j, k, l, h1, h2, h3⟩ := factor_pair (z 1) (z 2)
  obtain ⟨d, u, v, w, x, h4, h5, h6⟩ := factor_pair (z 0) a
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![u,w,0; i*v,i*x,k; j*v,j*x,l]
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [A]
    linear_combination (u * x - v * w) * h3 + h6
  refine ⟨d, _, ?_, ⟨A, hdet, rfl⟩, ?_⟩
  · intro h
    apply hz
    funext r
    fin_cases r <;> simp [h1, h2, h4, h5, h]
  · funext r
    fin_cases r <;> simp [A, realCol, h1, h2, h4, h5] <;> ring

/-- An integral substitution in the last two columns, with arbitrary
integer multiples of the first added to them. -/
def liftPlane (i j k l r s : ℤ) : M3 :=
  !![1, r, s; 0, i, k; 0, j, l]

/-- If `il - jk = 1`, the lifted plane change belongs to the integral group
for all integer shifts `r,s`. -/
theorem change_liftPlane {i j k l : ℤ} (h : i * l - j * k = 1) (r s : ℤ) :
    Change (liftPlane i j k l r s) := by
  refine ⟨!![1, r, s; 0, i, k; 0, j, l], ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simpa [mul_comm] using h
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [liftPlane]

end MathlibExt.Dynamics.IndefiniteValues
