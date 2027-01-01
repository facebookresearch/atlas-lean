/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Laplacian
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic derivatives of determinants

Apply the multilinear derivative to the rows. When the derivative of a row is a linear
combination of rows, only the corresponding diagonal coefficient contributes to that
term in the determinant derivative.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I
local notation "lap" => Laplacian.laplacian

variable {z : ℂ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of the matrix specified by a finite family of complex rows,
as a continuous multilinear map. -/
def rowDet : ContinuousMultilinearMap ℂ (fun _ : ι => ι → ℂ) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det

/-- Row form of the determinant derivative. When a real differentiable matrix
has Wirtinger derivative given by multiplying on the left by `A`, the corresponding
determinant derivative is the trace of `A` times the determinant. -/
theorem wirtinger_det {f : ℂ → ι → ι → ℂ} (a : ℂ) (hf : DifferentiableAt ℝ f z)
    (A : Matrix ι ι ℂ) (h : ∀ i, wirtinger a f z i = ∑ j, A i j • f z j) :
    wirtinger a (fun t => rowDet (f t)) z = A.trace * rowDet (f z) := by
  rw [wirtinger_comp _ (rowDet.hasFDerivAt _) hf, ContinuousMultilinearMap.linearDeriv_apply,
    Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h]
  exact Matrix.det_updateRow_sum (Matrix.of (f z)) i (A i)

/-- Formula for the Laplacian of the logarithmic norm at any nonzero
value of a real C² complex-valued function. -/
theorem laplacian_log_norm_ne {f : ℂ → ℂ} (hf : ContDiffAt ℝ 2 f z) (hn : f z ≠ 0) :
    lap (fun t => Real.log ‖f t‖) z = 4 * (db (fun t => (f t)⁻¹ * dz f t) z).re := by
  let g := fun t => (f z)⁻¹ * f t
  have dg : ContDiffAt ℝ 2 g z := contDiffAt_const.mul hf
  have hs : g z ∈ Complex.slitPlane := by simp [g, hn]
  have hd := laplacian_log_norm dg hs
  have h : Filter.EventuallyEq (nhds z) (fun t => (g t)⁻¹ * dz g t)
      (fun t => (f t)⁻¹ * dz f t) := by
    filter_upwards [hf.eventually (by simp)] with t ht
    have he : dz g t = (f z)⁻¹ * dz f t :=
      wirtinger_smul _ _ (ht.differentiableAt (by decide))
    rw [he, show g t = (f z)⁻¹ * f t from rfl, mul_inv_rev, inv_inv, mul_assoc,
      ← mul_assoc (f z), mul_inv_cancel₀ hn, one_mul]
  have he : Filter.EventuallyEq (nhds z) (fun t => Real.log ‖g t‖)
      ((fun _ => Real.log ‖(f z)⁻¹‖) + fun t => Real.log ‖f t‖) := by
    filter_upwards [hf.continuousAt.eventually_ne hn] with t ht
    unfold g
    rw [norm_mul, Real.log_mul (by simp [hn]) (norm_ne_zero_iff.mpr ht)]
    rfl
  have df := (hf.norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have dc : ContDiffAt ℝ 2 (fun _ : ℂ => Real.log ‖(f z)⁻¹‖) z := contDiffAt_const
  rw [wirtinger_congr _ h, (InnerProductSpace.laplacian_congr_nhds he).self_of_nhds,
    dc.laplacian_add df, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add] at hd
  exact hd

/-- A component of a Wirtinger derivative of a real differentiable family
is the same derivative of that component. -/
theorem wirtinger_index {κ F : Type*} [Fintype κ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → κ → F} (a : ℂ) (hf : DifferentiableAt ℝ f z) (i : κ) :
    wirtinger a f z i = wirtinger a (fun t => f t i) z :=
  (wirtinger_linear a (ContinuousLinearMap.proj i) hf).symm

/-- A Wirtinger derivative of a finite sum of real differentiable complex-valued
functions is the sum of their Wirtinger derivatives. -/
theorem wirtinger_sum {κ : Type*} [Fintype κ] {f : κ → ℂ → ℂ}
    (a : ℂ) (h : ∀ i, DifferentiableAt ℝ (f i) z) :
    wirtinger a (fun t => ∑ i, f i t) z = ∑ i, wirtinger a (f i) z := by
  let L := (∑ i : κ, ContinuousLinearMap.proj i : (κ → ℂ) →L[ℂ] ℂ)
  have g : DifferentiableAt ℝ (fun t i => f i t) z := differentiableAt_pi.mpr h
  have he := wirtinger_linear a L g
  simp only [L, sum_apply, ContinuousLinearMap.proj_apply, wirtinger_index a g] at he
  exact he

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
