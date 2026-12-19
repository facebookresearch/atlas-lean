/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.LinearAlgebra.Charpoly.CompositionSeries

/-!
# Rado's eigenvalue replacement theorem

If $AX=X\Omega$, then adding $XC$ to $A$ replaces the characteristic factor of $\Omega$ by
that of $\Omega+CX$. The product identity does not need independent columns. With independent
columns the two factorizations share the characteristic polynomial on the quotient by the
column space of $X$.
-/

public section

open Polynomial

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Rado's characteristic-polynomial identity.** Let $A$ and $\Omega$ be square matrices over a
field, and let $X$ satisfy $AX=X\Omega$. For every matrix $C$ of the opposite rectangular shape,
$\chi_{A+XC}\chi_\Omega=\chi_A\chi_{\Omega+CX}$. Neither a diagonal $\Omega$ nor full column
rank of $X$ is required.

Source: A. I. Julio and R. L. Soto, *The role of certain Brauer and Rado results in the
nonnegative inverse spectral problems*, Electron. J. Linear Algebra 36 (2020), 484–502
(https://doi.org/10.13001/ela.2020.4935), read in arXiv:2003.08722v1, §2, Theorem 2.2, p. 5
(https://arxiv.org/pdf/2003.08722v1#page=5), for Rado's eigenvalue replacement with independent
eigenvectors. The polynomial identity over any field, with arbitrary intertwining $X,\Omega$
and including empty index types, is derived here. -/
theorem charpoly_rado_update (A : Matrix n n K) (X : Matrix n m K) (Ω : Matrix m m K)
    (hX : A * X = X * Ω) (C : Matrix m n K) :
    (A + X * C).charpoly * Ω.charpoly = A.charpoly * (Ω + C * X).charpoly := by
  -- Move the block shear from the left to the right. Both products are block triangular,
  -- because the upper-right entry cancels on one side by construction and on the other by hX.
  let P := fromBlocks (1 : Matrix n n K) X 0 (1 : Matrix m m K)
  let N := fromBlocks A (-(X * Ω)) C Ω
  have hl : P * N = fromBlocks (A + X * C) 0 C Ω := by
    simp [P, N, fromBlocks_multiply]
  have hr : N * P = fromBlocks A 0 C (Ω + C * X) := by
    simp [P, N, fromBlocks_multiply, hX, add_comm]
  simpa only [hl, hr, charpoly_fromBlocks_zero₁₂] using charpoly_mul_comm P N

/-- **Rado's replacement theorem with a common residual factor.** If the columns of $X$ are
independent and $AX=X\Omega$, there is a monic polynomial $q$ such that $\chi_A=\chi_\Omega q$
and, for every $C$, $\chi_{A+XC}=\chi_{\Omega+CX}q$. Thus whenever the polynomials split, the
roots of $q$ are retained with their algebraic multiplicities, even if some of them also occur
in the replaced factor.

Source: A. I. Julio and R. L. Soto, *The role of certain Brauer and Rado results in the
nonnegative inverse spectral problems*, Electron. J. Linear Algebra 36 (2020), 484–502
(https://doi.org/10.13001/ela.2020.4935), read in arXiv:2003.08722v1, §2, Theorem 2.2, p. 5
(https://arxiv.org/pdf/2003.08722v1#page=5), for the spectral list when $X$ consists of independent
eigenvectors. The common monic factor over an arbitrary field, including nonsplit matrices and
a nondiagonal $\Omega$, and the empty-index cases are derived here. -/
theorem exists_monic_charpoly_rado_factor (A : Matrix n n K) (X : Matrix n m K)
    (Ω : Matrix m m K) (hX : A * X = X * Ω) (hi : LinearIndependent K X.col) :
    ∃ q : K[X], q.Monic ∧ A.charpoly = Ω.charpoly * q ∧
      ∀ C : Matrix m n K, (A + X * C).charpoly = (Ω + C * X).charpoly * q := by
  classical
  let W := LinearMap.range X.mulVecLin
  have inter (v : m → K) : A *ᵥ (X *ᵥ v) = X *ᵥ (Ω *ᵥ v) := by
    rw [mulVec_mulVec, hX, mulVec_mulVec]
  have inv : W ≤ W.comap A.mulVecLin := by
    rintro _ ⟨v, rfl⟩; exact ⟨Ω *ᵥ v, (inter v).symm⟩
  let e := LinearEquiv.ofInjective X.mulVecLin (mulVec_injective_iff.mpr hi)
  have conj : e.conj Ω.mulVecLin = A.mulVecLin.restrict inv := by
    apply LinearMap.ext; intro y
    obtain ⟨v, rfl⟩ := e.surjective y
    apply Subtype.ext
    change X *ᵥ (Ω *ᵥ (e.symm (e v))) = A *ᵥ (X *ᵥ v)
    rw [e.symm_apply_apply]; exact (inter v).symm
  have hrest : (A.mulVecLin.restrict inv).charpoly = Ω.charpoly := by
    rw [← conj, LinearEquiv.charpoly_conj, charpoly_mulVecLin]
  let q := (W.mapQ W A.mulVecLin inv).charpoly
  have hA : A.charpoly = Ω.charpoly * q := by
    simpa only [charpoly_mulVecLin, hrest] using
      A.mulVecLin.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W inv
  refine ⟨q, LinearMap.charpoly_monic _, hA, fun C => ?_⟩
  apply mul_right_cancel₀ Ω.charpoly_monic.ne_zero
  calc (A + X * C).charpoly * Ω.charpoly = A.charpoly * (Ω + C * X).charpoly :=
        charpoly_rado_update A X Ω hX C
    _ = ((Ω + C * X).charpoly * q) * Ω.charpoly := by rw [hA]; ac_rfl

end Matrix
