/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannTimeGrid
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Cell averages of space-time L² fields

The adjoint of the map placing a spatial value on a cell integrates over that cell.
After dividing by the step size we get the cell average. Pairing with a reconstructed
sequence gives the sum of the spatial pairings with these averages, weighted by the
step size. Reconstructing the averages does not increase the space-time norm.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann.Grid

noncomputable section

variable {n : ℕ} {U : Set (E n)} {T : ℝ} (G : Grid T)

private def place {i : ℕ} (hi : i < G.count) : ScalarL2 U →L[ℝ] SpaceTimeL2 U T :=
  LinearMap.mkContinuous
    { toFun := G.block i
      map_add' := fun v w => ext_inner_left ℝ fun z => by
        simp only [G.inner_block, inner_add_right]
        exact integral_add (pairing_integrable _ _).integrableOn
          (pairing_integrable _ _).integrableOn
      map_smul' := fun c v => ext_inner_left ℝ fun z => by
        simp only [G.inner_block, RingHom.id_apply, real_inner_smul_right, integral_const_mul] }
    (√G.h) (fun v => by
      change ‖G.block i v‖ ≤ _
      rw [← Real.sqrt_sq (norm_nonneg (G.block i v)), G.norm_block_sq hi,
        Real.sqrt_mul G.pos.le, Real.sqrt_sq (norm_nonneg v)])

/-- The L² average on a grid cell defined by the adjoint of block placement.
It is zero outside the range of cell indices. -/
public def average (i : ℕ) : SpaceTimeL2 U T →L[ℝ] ScalarL2 U :=
  if hi : i < G.count then G.h⁻¹ • ContinuousLinearMap.adjoint (G.place hi) else 0

/-- Pairing a cell average with a spatial test is the corresponding block pairing
divided by the step size, by `ContinuousLinearMap.adjoint_inner_left`. -/
public theorem average_inner {i : ℕ} (hi : i < G.count) (w : SpaceTimeL2 U T)
    (v : ScalarL2 U) : G.h * ⟪G.average i w, v⟫ = ⟪w, G.block i v⟫ := by
  rw [average, dite_eq_left hi, smul_apply, real_inner_smul_left,
    mul_inv_cancel_left₀ G.pos.ne', ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The squared norm of a single cell average times the step size is bounded by
the squared norm of the field, including the zero averages off the grid. -/
public theorem norm_average_sq (i : ℕ) (w : SpaceTimeL2 U T) :
    G.h * ‖G.average i w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  by_cases hi : i < G.count
  · have h := sq_nonneg ‖w - G.block i (G.average i w)‖
    rw [norm_sub_sq_real, G.norm_block_sq hi, ← G.average_inner hi, real_inner_self_eq_norm_sq]
      at h
    linarith
  · simp [average, hi]

/-- Testing against a reconstruction amounts to summing the spatial pairings with
the cell averages times the step, by `average_inner`. -/
public theorem inner_piece_eq (w : SpaceTimeL2 U T) (v : ℕ → ScalarL2 U) :
    ⟪w, G.piece v⟫ = G.h * ∑ i ∈ Finset.range G.count, ⟪G.average i w, v i⟫ := by
  rw [piece, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (G.average_inner (Finset.mem_range.mp hi) w _).symm

/-- The sum of squared cell averages weighted by the step is bounded by the squared
space-time norm. -/
public theorem sum_average_sq (w : SpaceTimeL2 U T) :
    G.h * ∑ i ∈ Finset.range G.count, ‖G.average i w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h := sq_nonneg ‖w - G.piece (fun i => G.average i w)‖
  rw [norm_sub_sq_real, G.norm_piece_sq, G.inner_piece_eq] at h
  simp only [real_inner_self_eq_norm_sq] at h
  linarith

/-- Sampling the cell averages after reconstruction recovers each spatial value
on the grid. This follows by testing against arbitrary data on one cell. -/
public theorem average_piece {i : ℕ} (hi : i < G.count) (v : ℕ → ScalarL2 U) :
    G.average i (G.piece v) = v i := by
  apply ext_inner_right ℝ
  intro w
  apply mul_left_cancel₀ G.pos.ne'
  rw [G.average_inner hi]
  exact G.inner_block_of_eq hi ((G.slice_piece v).mono fun _ h => h i hi) w

/-- Reconstruction preserves differences of spatial sequences. -/
public theorem piece_sub (x y : ℕ → ScalarL2 U) :
    G.piece x - G.piece y = G.piece (fun i => x i - y i) := by
  apply ext_inner_left ℝ
  intro z
  simp only [inner_sub_right, G.inner_piece_eq, Finset.sum_sub_distrib, mul_sub]

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann.Grid
