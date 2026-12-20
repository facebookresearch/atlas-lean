/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.TwoTensorKernelNaturality
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Tactic.NormNum

/-!
# Noninvertible polynomial maps and characteristic-two symmetrization

Over `F₂[X]`, the symmetrizer vanishes after the kernel inclusion but has
nonzero values on off-diagonal tensors. Its naturality under multiplication
by `X` has ordered coordinate `X²`. This module map is not surjective.
Evaluation at zero detects the failure of surjectivity using the
coefficient of the selected basis vector.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uM uI

namespace MathlibExtTest.TwoTensorPolynomialSymmetrization

open exteriorPower Polynomial
open scoped TensorProduct

local notation "P" => Polynomial (ZMod 2)

variable {M : Type uM} [AddCommGroup M] [Module P M]
  {I : Type uI} (b : Module.Basis I P M)

/-- A polynomial diagonal basis tensor is a point of the wedge kernel.

\(d_i=b_i\otimes b_i\in\ker\mu_M\).

Source: derived here. -/
def diagonalKernelPoint (i : I) : LinearMap.ker (twoTensorWedge P M) :=
  ⟨b i ⊗ₜ[P] b i, twoTensorWedge_self P M (b i)⟩

/-- The polynomial diagonal point is nonzero by its coordinate one.

\(d_i\ne0\).

Source: derived here. -/
theorem diagonalKernelPoint_ne_zero (i : I) : diagonalKernelPoint b i ≠ 0 := by
  classical
  intro h
  have hc := congrArg (fun d : LinearMap.ker (twoTensorWedge P M) =>
    (b.tensorProduct b).repr (d : M ⊗[P] M) (i, i)) h
  have hd : (b.tensorProduct b).repr (diagonalKernelPoint b i : M ⊗[P] M) (i, i) = 1 := by
    simp [diagonalKernelPoint]
  rw [hd, map_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

/-- The characteristic-two symmetrizer kills every included kernel point.

\(\sigma_M i_M(d)=0\quad(R=\mathbf F_2[X])\).

Source: derived here. -/
theorem symmetrizer_restriction_eq_zero (d : LinearMap.ker (twoTensorWedge P M)) :
    twoTensorKernelSymmetrization P M (d : M ⊗[P] M) = 0 := by
  rw [kernelSymmetrization_subtype,
    show (2 : P) = 0 from CharP.cast_eq_zero P 2, zero_smul]

/-- The symmetrizer does not retract the nonzero diagonal kernel point.

\(\sigma_M i_M(d_i)\ne d_i\).

Source: derived here. -/
theorem symmetrizer_diagonal_ne_identity (i : I) :
    twoTensorKernelSymmetrization P M (diagonalKernelPoint b i : M ⊗[P] M) ≠
      diagonalKernelPoint b i := by
  rw [symmetrizer_restriction_eq_zero]
  exact (diagonalKernelPoint_ne_zero b i).symm

/-- The off-diagonal polynomial symmetrizer has coordinate one.

\(C_{ij}(\sigma_M(b_i\otimes b_j))=1\quad(i\ne j)\).

Source: derived here. -/
theorem symmetrizer_offdiagonal_coordinate (i j : I) (hij : i ≠ j) :
    (b.tensorProduct b).repr
      (twoTensorKernelSymmetrization P M (b i ⊗ₜ[P] b j) : M ⊗[P] M) (i, j) = 1 := by
  classical
  rw [kernelSymmetrization_coe, TensorProduct.comm_tmul, map_add, Finsupp.add_apply]
  simp [hij, hij.symm]

/-- The polynomial symmetrizer has a nonzero off-diagonal value.

\(\sigma_M(b_i\otimes b_j)\ne0\quad(i\ne j)\).

Source: derived here. -/
theorem symmetrizer_offdiagonal_ne_zero (i j : I) (hij : i ≠ j) :
    twoTensorKernelSymmetrization P M (b i ⊗ₜ[P] b j) ≠ 0 := by
  intro h
  have hc := congrArg (fun d : LinearMap.ker (twoTensorWedge P M) =>
    (b.tensorProduct b).repr (d : M ⊗[P] M) (i, j)) h
  rw [symmetrizer_offdiagonal_coordinate b i j hij, map_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

/-- The tensor-square naturality of multiplication by `X` has coefficient `X²`.

\(C_{ij}(K(X\,1_M)\sigma_M(b_i\otimes b_j))=X^2\quad(i\ne j)\).

Source: derived here. -/
theorem polynomial_kernelMap_coordinate (i j : I) (hij : i ≠ j) :
    (b.tensorProduct b).repr
      (twoTensorWedgeKernelMap P ((X : P) • (LinearMap.id : M →ₗ[P] M))
        (twoTensorKernelSymmetrization P M (b i ⊗ₜ[P] b j)) : M ⊗[P] M) (i, j) = X ^ 2 := by
  have h := LinearMap.congr_fun
    (twoTensorKernelSymmetrization_naturality P ((X : P) • (LinearMap.id : M →ₗ[P] M)))
      (b i ⊗ₜ[P] b j)
  have ht : TensorProduct.map ((X : P) • (LinearMap.id : M →ₗ[P] M))
      ((X : P) • (LinearMap.id : M →ₗ[P] M)) (b i ⊗ₜ[P] b j) =
        ((X : P) * X) • (b i ⊗ₜ[P] b j) := by
    simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.smul_tmul_smul]
  rw [h, ht, map_smul]
  change (b.tensorProduct b).repr
    ((X : P) * X • (twoTensorKernelSymmetrization P M (b i ⊗ₜ[P] b j) : M ⊗[P] M))
      (i, j) = X ^ 2
  rw [map_smul, Finsupp.smul_apply, symmetrizer_offdiagonal_coordinate b i j hij]
  simp only [smul_eq_mul, mul_one, pow_two]

include b in
/-- Multiplication by `X` is not surjective on a polynomial module with a basis index.

\(\neg\operatorname{Surjective}(X\,1_M)\).

Source: derived here. -/
theorem polynomial_scalar_not_surjective (i : I) :
    ¬ Function.Surjective ((X : P) • (LinearMap.id : M →ₗ[P] M)) := by
  classical
  intro h
  obtain ⟨x, hx⟩ := h (b i)
  have hc := congrArg (fun y => b.repr y i) hx
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same] at hc
  have he := congrArg (Polynomial.eval (0 : ZMod 2)) hc
  simp at he

end MathlibExtTest.TwoTensorPolynomialSymmetrization
