/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.Analysis.Calculus.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The real Jacobian determinant of a holomorphic map

Let $p \in \mathbb{C}^n$, let $U \subseteq \mathbb{C}^n$ be a neighbourhood of $p$, and let
$f \colon U \to \mathbb{C}^n$ be holomorphic. The classical setting, $U$ open and $p \in U$, is the
special case. Let $A$ be the $n \times n$ complex Jacobian matrix of $f$ at $p$, with entries
$\partial f_j / \partial z_k (p)$, and let $B$ be the $2n \times 2n$ real Jacobian matrix of $f$
at $p$ in the coordinates $(x_1, y_1, \dots, x_n, y_n)$ of both spaces, where
$z_k = x_k + i y_k$. Then $\det B = |\det A|^2$.

## Main definitions

* `MathlibExt.SeveralComplexVariables.realCoords`: the real coordinates
  $(x_1, y_1, \dots, x_n, y_n)$ on $\mathbb{C}^n$.

## Main statements

* `MathlibExt.SeveralComplexVariables.realCoords_apply_two_mul` and
  `MathlibExt.SeveralComplexVariables.realCoords_apply_two_mul_add_one`: the coordinates with
  indices $2k$ and $2k + 1$ (indices counting from $0$) are the real and imaginary parts of the
  entry of $z$ with index $k$.
* `MathlibExt.SeveralComplexVariables.det_jacobianMatrix_realCoords_eq_norm_sq`: the identity
  $\det B = |\det A|^2$.

## Implementation notes

Points of $\mathbb{C}^n$ are those of `Fin n → ℂ` and points of $\mathbb{R}^{2n}$ those of
`Fin (n * 2) → ℝ`, with indices counting from $0$. The real coordinates are built from the real
basis $e_0, i e_0, \dots, e_{n-1}, i e_{n-1}$ of $\mathbb{C}^n$, reindexed by `finProdFinEquiv`,
which sends the pair $(k, 0)$ to $2k$ and $(k, 1)$ to $2k + 1$. The matrix $B$ is the Jacobian
matrix `MetaMathlibExt.jacobianMatrix` of $x \mapsto c(f(c^{-1}(x)))$ at $c(p)$, where $c$ is the
map to real coordinates, and $A$ has the entries $(f'(p) e_k)_j$, the complex derivative of $f_j$ at
$p$ along the coordinate vector $e_k$. The map $f$ is a function on all of $\mathbb{C}^n$; only its
values near $p$ enter the two matrices, and the hypothesis is complex differentiability at every
point of a neighbourhood $U$ of $p$.

The proof identifies $B$ with the matrix of the real-linear map underlying the complex derivative
$f'(p)$, conjugated by $c$ (Mathlib's `LinearMap.det_conj`). The determinant of a complex-linear map
viewed as a real-linear map is the field norm of its complex determinant
(`LinearMap.det_restrictScalars`), and the field norm from $\mathbb{C}$ to $\mathbb{R}$ is the
squared modulus (`Algebra.norm_complex_apply`).

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.3, Proposition 1.3.7, p. 31;
  pp. 30–31)][lebl2026scv] (not read; unverified)
-/

@[expose] public section

open Complex Topology

namespace MathlibExt.SeveralComplexVariables

/-- **Real coordinates on $\mathbb{C}^n$.** For a natural number $n$, the real-linear isomorphism
from $\mathbb{C}^n$ to $\mathbb{R}^{2n}$, continuous with continuous inverse, that sends
$z = (z_1, \dots, z_n)$ to $(x_1, y_1, \dots, x_n, y_n)$, where $z_k = x_k + i y_k$. With indices
counting from $0$, the coordinate with index $2k$ is the real part of the entry of $z$ with index
$k$, and the coordinate with index $2k + 1$ is its imaginary part. For $n = 0$ both spaces consist
of a single point.

Source: derived here. -/
noncomputable def realCoords (n : ℕ) : (Fin n → ℂ) ≃L[ℝ] (Fin (n * 2) → ℝ) :=
  ((basisOneI.smulTower' (Pi.basisFun ℂ (Fin n))).reindex finProdFinEquiv).equivFun
    |>.toContinuousLinearEquiv

/-- **Even real coordinates on $\mathbb{C}^n$ are real parts.** For a natural number $n$, a point
$z \in \mathbb{C}^n$ and an index $k < n$, the real coordinate of $z$ with index $2k$ is the real
part of the entry of $z$ with index $k$.

Source: derived here. It applies `Module.Basis.smulTower'_repr`, `Module.Basis.repr_reindex` and
`Pi.basisFun_repr`, with the routine steps `Fin.ext`, `Equiv.symm_apply_apply` and `zero_add`. -/
@[simp]
theorem realCoords_apply_two_mul {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    realCoords n z ⟨2 * k, by omega⟩ = (z k).re := by
  have hk : (⟨2 * k, by omega⟩ : Fin (n * 2)) = finProdFinEquiv (k, 0) := by
    ext
    simp [finProdFinEquiv]
  rw [hk]
  simp [realCoords, Module.Basis.smulTower'_repr]

/-- **Odd real coordinates on $\mathbb{C}^n$ are imaginary parts.** For a natural number $n$, a
point $z \in \mathbb{C}^n$ and an index $k < n$, the real coordinate of $z$ with index $2k + 1$ is
the imaginary part of the entry of $z$ with index $k$.

Source: derived here. It applies `Module.Basis.smulTower'_repr`, `Module.Basis.repr_reindex` and
`Pi.basisFun_repr`, with the routine steps `Fin.ext`, `Equiv.symm_apply_apply`, `Nat.mod_succ` and
`Matrix.cons_val_fin_one`. -/
@[simp]
theorem realCoords_apply_two_mul_add_one {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    realCoords n z ⟨2 * k + 1, by omega⟩ = (z k).im := by
  have hk : (⟨2 * k + 1, by omega⟩ : Fin (n * 2)) = finProdFinEquiv (k, 1) := by
    ext
    simp [finProdFinEquiv]
    omega
  rw [hk]
  simp [realCoords, Module.Basis.smulTower'_repr]

/-- **The real Jacobian determinant of a holomorphic map is the squared modulus of its complex
determinant.** Let $n$ be a natural number, let $p \in \mathbb{C}^n$, let
$U \subseteq \mathbb{C}^n$ be a neighbourhood of $p$, and let
$f \colon \mathbb{C}^n \to \mathbb{C}^n$ be holomorphic on $U$ (complex differentiable at every
point of $U$). Let $A$ be the $n \times n$ complex
Jacobian matrix of $f$ at $p$, whose entry in row $j$ and column $k$ is the complex derivative of
the $j$-th component of $f$ at $p$ along the $k$-th coordinate vector, and let $B$ be the
$2n \times 2n$ real Jacobian matrix of $f$ at $p$, the matrix of the partial derivatives of $f$ in
the real coordinates $(x_1, y_1, \dots, x_n, y_n)$, $z_k = x_k + i y_k$, of both spaces. Then
$\det B = |\det A|^2$. Only the values of $f$ near $p$ enter the two matrices.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§1.3, Proposition 1.3.7, p. 31;
pp. 30–31)][lebl2026scv] (not read; unverified); its setting, $U$ open and $p \in U$, is the
special case. The proof is derived here. It applies
`MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv`, `HasFDerivAt.comp`,
`ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.restrictScalars`, `HasFDerivAt.fderiv`,
`LinearMap.det_toMatrix'`, `LinearMap.det_conj`, `DifferentiableAt.fderiv_restrictScalars`,
`LinearMap.det_restrictScalars`, `Algebra.norm_complex_apply` and `Complex.normSq_eq_norm_sq`, with
the routine steps `DifferentiableOn.differentiableAt`, `DifferentiableAt.hasFDerivAt`,
`HasFDerivAt.differentiableAt`, `ContinuousLinearEquiv.symm_apply_apply` and the extensionality
lemmas `Matrix.ext`, `LinearMap.pi_ext'` and `LinearMap.ext_ring`. -/
theorem det_jacobianMatrix_realCoords_eq_norm_sq {n : ℕ} {U : Set (Fin n → ℂ)} {p : Fin n → ℂ}
    (hU : U ∈ 𝓝 p) {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : DifferentiableOn ℂ f U) :
    (MetaMathlibExt.jacobianMatrix (fun x => realCoords n (f ((realCoords n).symm x)))
        (realCoords n p)).det =
      ‖(Matrix.of fun j k => fderiv ℂ f p (Pi.single k 1) j).det‖ ^ 2 := by
  have hd : DifferentiableAt ℂ f p := hf.differentiableAt hU
  set c := realCoords n
  have hF : HasFDerivAt (fun x => c (f (c.symm x)))
      ((c : (Fin n → ℂ) →L[ℝ] (Fin (n * 2) → ℝ)).comp ((fderiv ℝ f p).comp
        (c.symm : (Fin (n * 2) → ℝ) →L[ℝ] (Fin n → ℂ)))) (c p) := by
    have h1 : HasFDerivAt f (fderiv ℝ f p) (c.symm (c p)) := by
      rw [c.symm_apply_apply]
      exact (hd.restrictScalars ℝ).hasFDerivAt
    exact c.hasFDerivAt.comp _ (h1.comp _ c.symm.hasFDerivAt)
  rw [MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv _ _ hF.differentiableAt, hF.fderiv,
    LinearMap.det_toMatrix']
  have hA : (Matrix.of fun j k => fderiv ℂ f p (Pi.single k 1) j) =
      LinearMap.toMatrix' (fderiv ℂ f p : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
    ext j k
    rfl
  rw [hA, LinearMap.det_toMatrix']
  have hconj : (((c : (Fin n → ℂ) →L[ℝ] (Fin (n * 2) → ℝ)).comp ((fderiv ℝ f p).comp
      (c.symm : (Fin (n * 2) → ℝ) →L[ℝ] (Fin n → ℂ)))) :
        (Fin (n * 2) → ℝ) →ₗ[ℝ] (Fin (n * 2) → ℝ)) =
      ((c : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (n * 2) → ℝ)) : (Fin n → ℂ) →ₗ[ℝ] (Fin (n * 2) → ℝ)) ∘ₗ
        (fderiv ℝ f p : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) ∘ₗ
        (((c : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (n * 2) → ℝ)).symm) :
          (Fin (n * 2) → ℝ) →ₗ[ℝ] (Fin n → ℂ)) := by
    ext x
    rfl
  rw [hconj, LinearMap.det_conj, hd.fderiv_restrictScalars ℝ]
  rw [show (((fderiv ℂ f p).restrictScalars ℝ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
      (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) =
        ((fderiv ℂ f p : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))).restrictScalars ℝ from rfl]
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

end MathlibExt.SeveralComplexVariables
