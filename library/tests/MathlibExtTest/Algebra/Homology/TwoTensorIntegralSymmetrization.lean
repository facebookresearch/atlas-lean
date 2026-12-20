/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorKernelNaturality
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-!
# Integral detection of the two-splitting normalization

A diagonal basis tensor is a nonzero element of the wedge kernel.
Symmetrization doubles it, so the unscaled symmetrizer is not a
retraction over the integers. Distinct off-diagonal basis tensors have
symmetrizer coordinate one; the tensor-square action of doubling makes
that coordinate four and exercises the noninvertible naturality square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uM uI

namespace MathlibExtTest.TwoTensorIntegralSymmetrization

open exteriorPower
open scoped TensorProduct

variable {M : Type uM} [AddCommGroup M] [Module ℤ M]
  {I : Type uI} (b : Module.Basis I ℤ M)

/-- A diagonal basis tensor gives a point in the wedge kernel.

\(d_i=b_i\otimes b_i\in\ker\mu_M\).

Source: derived here. -/
def diagonalKernelPoint (i : I) : LinearMap.ker (twoTensorWedge ℤ M) :=
  ⟨b i ⊗ₜ[ℤ] b i, twoTensorWedge_self ℤ M (b i)⟩

/-- The diagonal point has tensor coordinate one.

\(C_{ii}(d_i)=1\).

Source: derived here. -/
theorem diagonalKernelPoint_coordinate (i : I) :
    (b.tensorProduct b).repr (diagonalKernelPoint b i : M ⊗[ℤ] M) (i, i) = 1 := by
  classical
  simp [diagonalKernelPoint]

/-- The integral diagonal kernel point is nonzero.

\(d_i\ne0\).

Source: derived here. -/
theorem diagonalKernelPoint_ne_zero (i : I) : diagonalKernelPoint b i ≠ 0 := by
  intro h
  have hc := congrArg (fun d : LinearMap.ker (twoTensorWedge ℤ M) =>
    (b.tensorProduct b).repr (d : M ⊗[ℤ] M) (i, i)) h
  rw [diagonalKernelPoint_coordinate, map_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

/-- The integral symmetrizer has coordinate two on the diagonal point.

\(C_{ii}(\sigma_M i_M d_i)=2\).

Source: derived here. -/
theorem symmetrizer_diagonal_coordinate (i : I) :
    (b.tensorProduct b).repr
      (twoTensorKernelSymmetrization ℤ M (diagonalKernelPoint b i : M ⊗[ℤ] M) :
        M ⊗[ℤ] M) (i, i) = 2 := by
  rw [kernelSymmetrization_subtype]
  change (b.tensorProduct b).repr ((2 : ℤ) • (diagonalKernelPoint b i : M ⊗[ℤ] M))
    (i, i) = 2
  rw [map_smul, Finsupp.smul_apply, diagonalKernelPoint_coordinate]
  simp only [smul_eq_mul, mul_one]

/-- Unscaled symmetrization differs from a retraction on the integral diagonal point.

\(\sigma_M i_M(d_i)\ne d_i\).

Source: derived here. -/
theorem symmetrizer_diagonal_ne_identity (i : I) :
    twoTensorKernelSymmetrization ℤ M (diagonalKernelPoint b i : M ⊗[ℤ] M) ≠
      diagonalKernelPoint b i := by
  intro h
  have hc := congrArg (fun d : LinearMap.ker (twoTensorWedge ℤ M) =>
    (b.tensorProduct b).repr (d : M ⊗[ℤ] M) (i, i)) h
  rw [symmetrizer_diagonal_coordinate, diagonalKernelPoint_coordinate] at hc
  norm_num at hc

/-- The off-diagonal integral symmetrizer has ordered coordinate one.

\(C_{ij}(\sigma_M(b_i\otimes b_j))=1\quad(i\ne j)\).

Source: derived here. -/
theorem symmetrizer_offdiagonal_coordinate (i j : I) (hij : i ≠ j) :
    (b.tensorProduct b).repr
      (twoTensorKernelSymmetrization ℤ M (b i ⊗ₜ[ℤ] b j) : M ⊗[ℤ] M) (i, j) = 1 := by
  classical
  rw [kernelSymmetrization_coe, TensorProduct.comm_tmul, map_add, Finsupp.add_apply]
  simp [hij, hij.symm]

/-- Its tensor-square image under doubling has coordinate four.

\(C_{ij}(K(2\,1_M)\sigma_M(b_i\otimes b_j))=4\quad(i\ne j)\).

Source: derived here. -/
theorem doubled_kernelMap_coordinate (i j : I) (hij : i ≠ j) :
    (b.tensorProduct b).repr
      (twoTensorWedgeKernelMap ℤ ((2 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
        (twoTensorKernelSymmetrization ℤ M (b i ⊗ₜ[ℤ] b j)) : M ⊗[ℤ] M) (i, j) = 4 := by
  have h := LinearMap.congr_fun
    (twoTensorKernelSymmetrization_naturality ℤ
      ((2 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))) (b i ⊗ₜ[ℤ] b j)
  have ht : TensorProduct.map ((2 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
      ((2 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M)) (b i ⊗ₜ[ℤ] b j) =
        ((2 : ℤ) * 2) • (b i ⊗ₜ[ℤ] b j) := by
    simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.smul_tmul_smul]
  rw [h, ht, map_smul]
  change (b.tensorProduct b).repr
    ((2 : ℤ) * 2 • (twoTensorKernelSymmetrization ℤ M (b i ⊗ₜ[ℤ] b j) : M ⊗[ℤ] M))
      (i, j) = 4
  rw [map_smul, Finsupp.smul_apply, symmetrizer_offdiagonal_coordinate b i j hij]
  norm_num

include b in
/-- Doubling the integer module is not surjective when a basis index exists.

\(\neg\operatorname{Surjective}(2\,1_M)\).

Source: derived here. -/
theorem doubling_not_surjective (i : I) :
    ¬ Function.Surjective ((2 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M)) := by
  intro h
  obtain ⟨x, hx⟩ := h (b i)
  have hc := congrArg (fun y => b.repr y i) hx
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same] at hc
  omega

end MathlibExtTest.TwoTensorIntegralSymmetrization
