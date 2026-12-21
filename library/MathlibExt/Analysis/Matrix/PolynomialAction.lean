/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order

/-!
# Euclidean norm bound for the polynomial action of a symmetric matrix

The spectral norm of a polynomial in a real symmetric matrix is controlled by the polynomial
values on the eigenvalues. This gives a bound for its action on any vector in Euclidean space.
-/

@[expose] public section

open Polynomial WithLp
open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- **Polynomial action bound for a symmetric matrix.** For a real symmetric matrix $A$ of
positive order $n$, let $\lambda_1,\ldots,\lambda_n$ be its eigenvalues with multiplicity.
Every real polynomial $p$ and vector $v\in\mathbb R^n$ satisfy
$\|p(A)v\|_2\le (\max_i |p(\lambda_i)|)\|v\|_2$, where $p(A)$ denotes matrix polynomial
evaluation and the vector norms are Euclidean.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §6.11.4,
proof of Proposition 6.32, pp. 216–217
(https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), for the bound
$\|p(A)v\|_2\le\kappa_2(X)\max_i|p(\lambda_i)|\,\|v\|_2$ when $A=X\Lambda X^{-1}$ is
diagonalizable and $p(0)=1$. The case of a real symmetric matrix, where an orthonormal
eigenbasis gives $\kappa_2(X)=1$, and the extension to all polynomials are derived here. -/
theorem IsHermitian.norm_aeval_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (p : ℝ[X]) (v : EuclideanSpace ℝ ι) :
    ‖toLp 2 (aeval A p *ᵥ v)‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |p.eval (hA.eigenvalues i)|) * ‖v‖ := by
  let M := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |p.eval (hA.eigenvalues i)|
  have hmax (i : ι) : |p.eval (hA.eigenvalues i)| ≤ M :=
    Finset.le_sup' (fun j ↦ |p.eval (hA.eigenvalues j)|) (Finset.mem_univ i)
  refine ((aeval A p).l2_opNorm_mulVec v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← cfc_polynomial p A (isHermitian_iff_isSelfAdjoint.mp hA)]
  refine norm_cfc_le ((abs_nonneg _).trans (hmax (Classical.arbitrary ι))) fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
  exact hmax i

end Matrix
