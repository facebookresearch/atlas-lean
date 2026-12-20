/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import MathlibExt.Analysis.Matrix.HermitianPseudoInverse

/-!
# Positive semidefinite solutions of a matrix interpolation equation

For two labeled families of columns, characterize when a positive semidefinite map sends one to
the other. When it exists, the least such map only requires the spectral pseudoinverse of the
Hermitian cross matrix, even if the columns are dependent.

## Main results

* `Matrix.isLeast_posSemidef_mul_eq`: the least interpolant in the Löwner order.
* `Matrix.exists_posSemidef_mul_eq_iff`: exact solvability conditions.
-/

public section

namespace Matrix

open scoped MatrixOrder ComplexOrder

variable {K m n : Type*} [RCLike K] [Fintype m] [Fintype n]

-- A solution forces every coefficient vector annihilated by the cross matrix to be annihilated
-- by the target family. Positivity is essential to pass from a zero quadratic value to a kernel.
private theorem cross_conditions (X Y : Matrix m n K) {T : Matrix m m K}
    (ht : T.PosSemidef) (htx : T * X = Y) :
    (Xᴴ * Y).PosSemidef ∧ (Xᴴ * Y).mulVecLin.ker ≤ Y.mulVecLin.ker := by
  refine ⟨by simpa only [Matrix.mul_assoc, htx] using ht.conjTranspose_mul_mul_same X, ?_⟩
  intro z hz
  change (Xᴴ * Y) *ᵥ z = 0 at hz
  change Y *ᵥ z = 0
  rw [← htx, ← mulVec_mulVec]
  apply ht.dotProduct_mulVec_zero_iff.mp
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec z T X, htx, mulVec_mulVec, hz,
    dotProduct_zero]

/-- **Least positive semidefinite interpolating matrix.** Let $X,Y$ be real or complex rectangular
matrices of the same size. If $G=X^*Y$ is positive semidefinite and $\ker G\subseteq\ker Y$, then
$YG^\dagger Y^*$ is the least positive semidefinite solution of $TX=Y$ in the Löwner order,
where $G^\dagger$ is the Moore–Penrose inverse, zero on the zero eigenspace.

Source: Y. Tian, *Equalities and inequalities for Hermitian solutions and Hermitian definite
solutions of the two matrix equations $AX=B$ and $AXA^*=B$*, Aequationes Math. 86 (2013),
107–135, [DOI](https://doi.org/10.1007/s00010-012-0179-1); read in
[arXiv:1301.4238v1](https://arxiv.org/pdf/1301.4238v1), Lemma 1.10(b), (1.38), p. 4, for the
parametrization of complex positive semidefinite solutions of the left-sided equation. The
right-sided formulation, its real specialization and its Löwner leastness are derived here. -/
theorem isLeast_posSemidef_mul_eq [DecidableEq n] (X Y : Matrix m n K)
    (hg : (Xᴴ * Y).PosSemidef) (hk : (Xᴴ * Y).mulVecLin.ker ≤ Y.mulVecLin.ker) :
    IsLeast {T : Matrix m m K | T.PosSemidef ∧ T * X = Y}
      (Y * spectralPseudoInverse (Xᴴ * Y) * Yᴴ) := by
  classical
  let G := Xᴴ * Y
  let D := spectralPseudoInverse G
  let L := Y * D * Yᴴ
  have hgdg : G * D * G = G := hg.isHermitian.mul_spectralPseudoInverse_mul
  have hd : Dᴴ = D := conjTranspose_spectralPseudoInverse G
  have hdgd : D * G * D = D := hg.isHermitian.spectralPseudoInverse_mul_spectralPseudoInverse
  have hdpos : D.PosSemidef := by
    have h : (Dᴴ * G * D).PosSemidef := hg.conjTranspose_mul_mul_same D
    rwa [hd, hdgd] at h
  have hL : L.PosSemidef := hdpos.mul_mul_conjTranspose_same Y
  have hc : Yᴴ * X = G := by simpa only [G, conjTranspose_mul, conjTranspose_conjTranspose]
    using hg.isHermitian.eq
  have hsolve : L * X = Y := by
    have hy : Y * (D * G) = Y := by
      apply ext_iff_mulVec.mpr; intro z
      have h0 : G *ᵥ ((D * G) *ᵥ z - z) = 0 := by
        rw [mulVec_sub, mulVec_mulVec, ← mul_assoc, hgdg, sub_self]
      have h : Y *ᵥ ((D * G) *ᵥ z - z) = 0 := hk h0
      rwa [mulVec_sub, mulVec_mulVec, sub_eq_zero] at h
    simpa only [L, Matrix.mul_assoc, hc] using hy
  refine ⟨⟨hL, hsolve⟩, ?_⟩
  rintro T ⟨ht, htx⟩
  -- The residual is a congruence of T, so it is positive semidefinite even if T is singular.
  let W := (1 : Matrix m m K) - X * D * Yᴴ
  have htw : T * W = T - L := by
    simp only [W, L, mul_sub, mul_one, ← Matrix.mul_assoc, htx]
  have hzx : (T - L) * X = 0 := by rw [Matrix.sub_mul, htx, hsolve, sub_self]
  have hxz : Xᴴ * (T - L) = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_sub, ht.isHermitian.eq, hL.isHermitian.eq,
      conjTranspose_zero] using congrArg conjTranspose hzx
  have hwz : Wᴴ * (T - L) = T - L := by
    simp only [W, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      sub_mul, one_mul, Matrix.mul_assoc, hxz, Matrix.mul_zero, sub_zero]
  have hres := ht.conjTranspose_mul_mul_same W
  rw [mul_assoc, htw, hwz] at hres
  exact Matrix.le_iff.mpr hres

/-- **Solvability of positive semidefinite matrix interpolation.** For real or complex rectangular
matrices $X,Y$ of the same size, there is a positive semidefinite matrix $T$ with $TX=Y$ if and
only if $X^*Y$ is positive semidefinite and $\ker(X^*Y)\subseteq\ker Y$.

Source: Y. Tian, *Equalities and inequalities for Hermitian solutions and Hermitian definite
solutions of the two matrix equations $AX=B$ and $AXA^*=B$*, Aequationes Math. 86 (2013),
107–135, [DOI](https://doi.org/10.1007/s00010-012-0179-1); read in
[arXiv:1301.4238v1](https://arxiv.org/pdf/1301.4238v1), Lemma 1.10(b), p. 4, for the complex
left-sided equation in terms of ranges. The right-sided kernel criterion and its real
specialization are derived here. -/
theorem exists_posSemidef_mul_eq_iff (X Y : Matrix m n K) :
    (∃ T : Matrix m m K, T.PosSemidef ∧ T * X = Y) ↔
      (Xᴴ * Y).PosSemidef ∧ (Xᴴ * Y).mulVecLin.ker ≤ Y.mulVecLin.ker := by
  classical
  exact ⟨fun ⟨_, ht, htx⟩ ↦ cross_conditions X Y ht htx,
    fun ⟨hg, hk⟩ ↦ ⟨_, (isLeast_posSemidef_mul_eq X Y hg hk).1⟩⟩

end Matrix
