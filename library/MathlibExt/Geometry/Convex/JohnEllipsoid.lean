/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# John's maximal-volume inscribed ellipsoid

An *ellipsoid* in `ℝⁿ = EuclideanSpace ℝ (Fin n)` is the image `T(B₂ⁿ) + c` of the closed Euclidean
unit ball under a positive definite symmetric matrix `T` and a translation `c`; its volume is
`ω_n det T`, where `ω_n` is the volume of the unit ball. For a compact convex set `K ⊆ ℝⁿ` with
nonempty interior, `john_ellipsoid` shows that `K` contains an ellipsoid of maximal volume, that it
is unique, and that its center is the origin when `K = -K`.

## Main definitions and results

* `unitBallImage M c`: the image of the closed unit ball under `y ↦ M y + c`, an ellipsoid when `M`
  is positive definite.
* `volume_unitBallImage`: its volume is `|det M|` times the volume of the unit ball.
* `IsMaximalEllipsoid K T c`: `T(B₂ⁿ) + c` is a maximal-volume ellipsoid contained in `K`.
* `john_ellipsoid`: existence, uniqueness and, for `K = -K`, centering at the origin.

Existence is the compactness argument of Howard's Lemma 2.1, followed by the polar decomposition
of his Lemma 4.1. Uniqueness follows his Theorem 3: the midpoint of two maximal ellipsoids is
inscribed by convexity, the strict log-concavity of the determinant (his Proposition 4.2) gives
equal matrices, and a larger ellipsoid in the convex hull of two ellipsoids with different centers
gives equal centers.

## References

* [R. Howard, *The John ellipsoid theorem* (§2 Lemma 2.1; §4 Lemma 4.1, Proposition 4.2 and
  Theorem 3)][howard1997john]
-/

@[expose] public section

open Matrix MeasureTheory Metric
open scoped MatrixOrder

namespace MathlibExt.Geometry.JohnEllipsoid

noncomputable section

variable {n : ℕ}

/-- **Image of the closed unit ball.** `unitBallImage M c = {M y + c | ‖y‖ ≤ 1}` is the image of
the closed Euclidean unit ball `B₂ⁿ` of `ℝⁿ = EuclideanSpace ℝ (Fin n)` under `y ↦ M y + c`, for a
square matrix `M` and a translation `c`. For a positive definite symmetric `M` it is the ellipsoid
`M(B₂ⁿ) + c` of the page "Existence and uniqueness of John's maximal-volume inscribed ellipsoid".

Source: [R. Howard, *The John ellipsoid theorem* (§1, p. 1)][howard1997john], where an ellipsoid is
the image of the closed unit ball under a nonsingular affine map. That a positive definite
symmetric `M` suffices is its Lemma 4.1, which `exists_posDef_unitBallImage_eq` proves here. -/
noncomputable def unitBallImage (M : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun y => Matrix.toEuclideanLin M y + c) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- A point lies in `unitBallImage M c` if and only if it is `M y + c` for a `y` of norm at most
`1`.

Proved here; the source has no such statement. -/
lemma mem_unitBallImage {M : Matrix (Fin n) (Fin n) ℝ} {c x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBallImage M c ↔ ∃ y, ‖y‖ ≤ 1 ∧ Matrix.toEuclideanLin M y + c = x := by
  simp [unitBallImage]

/-- `unitBallImage M c ⊆ K` if and only if `M y + c ∈ K` for every `y` of norm at most `1`.

Proved here; the source has no such statement. -/
private lemma unitBallImage_subset_iff {M : Matrix (Fin n) (Fin n) ℝ} {c : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    unitBallImage M c ⊆ K ↔ ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1 →
      Matrix.toEuclideanLin M y + c ∈ K := by
  rw [unitBallImage, Set.image_subset_iff]
  constructor
  · intro h y hy
    exact h (by simpa using hy)
  · intro h y hy
    exact h y (by simpa using hy)

/-- The determinant of the linear map of a matrix on `EuclideanSpace ℝ (Fin n)` is the determinant
of the matrix.

Proved here; the source has no such statement. -/
private lemma det_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (Matrix.toEuclideanLin M) = M.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- **Volume of an image of the unit ball.** `volume (unitBallImage M c) = |det M| · volume B₂ⁿ`,
so that it is `ω_n det M` for a positive definite `M`, where `ω_n` is the volume of the unit ball.

Source: [R. Howard, *The John ellipsoid theorem* (§2, p. 2, before Lemma 2.1)][howard1997john],
which states `Vol(E) = |det A| Vol(Bⁿ)` for `E = A Bⁿ + b` as a standard fact; the proof here is the
change of variables `MeasureTheory.Measure.addHaar_image_linearMap`. -/
lemma volume_unitBallImage (M : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    volume (unitBallImage M c) =
      ENNReal.ofReal |M.det| * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h : unitBallImage M c =
      (fun x => x + -c) ⁻¹' (Matrix.toEuclideanLin M '' closedBall 0 1) := by
    ext x
    simp only [unitBallImage, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, by rw [hyx]; simp⟩
  rw [h, measure_preimage_add_right, Measure.addHaar_image_linearMap, det_toEuclideanLin]

/-- Conjugation by a unitary matrix does not change the determinant.

Proved here; the source has no such statement. -/
private lemma det_conjStarAlgAut (U : unitary (Matrix (Fin n) (Fin n) ℝ))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U X).det = X.det := by
  rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul]
  have h : det (star (U : Matrix (Fin n) (Fin n) ℝ)) * det (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    rw [← det_mul]
    simp
  calc _ = X.det * (det (star (U : Matrix (Fin n) (Fin n) ℝ)) *
        det (U : Matrix (Fin n) (Fin n) ℝ)) := by ring
    _ = X.det := by rw [h, mul_one]

/-- **The inequality of arithmetic and geometric means for the spectrum.** For a positive
definite matrix `C`, `det C ≤ det ((1 + C) / 2) ^ 2`, with equality only for `C = 1`.

Derived here, with the arithmetic-geometric mean inequality of each eigenvalue; the source's
Proposition 4.2 (§4, p. 8) reaches the same step, for `n > 0`, `det (I + C)^(1/n) ≥ 1 + det C^(1/n)`
with equality only for a multiple of `I`, through the elementary symmetric functions of the
eigenvalues. -/
private lemma det_le_det_half_one_add_sq {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    C.det ≤ (det ((1 / 2 : ℝ) • (1 + C))) ^ 2 ∧
      (C.det = (det ((1 / 2 : ℝ) • (1 + C))) ^ 2 → C = 1) := by
  have hH := hC.isHermitian
  set U := hH.eigenvectorUnitary with hU
  set Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U with hΦ
  set lam := hH.eigenvalues with hlam
  have hpos : ∀ i, 0 < lam i := fun i => hC.eigenvalues_pos i
  have hCD : C = Φ (diagonal lam) := by
    have h := hH.spectral_theorem
    have hD : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) =
        diagonal lam := by
      congr 1
    rw [hD] at h
    exact h
  have hmid : (1 / 2 : ℝ) • (1 + C) = Φ (diagonal (fun i => (1 + lam i) / 2)) := by
    have : diagonal (fun i => (1 + lam i) / 2) =
        (1 / 2 : ℝ) • (1 + (diagonal lam : Matrix (Fin n) (Fin n) ℝ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    rw [this, map_smul, map_add, map_one, ← hCD]
  have hdetC : C.det = ∏ i, lam i := by
    have := hH.det_eq_prod_eigenvalues
    simpa using this
  have hdetM : det ((1 / 2 : ℝ) • (1 + C)) = ∏ i, (1 + lam i) / 2 := by
    rw [hmid, det_conjStarAlgAut, det_diagonal]
  rw [hdetC, hdetM, ← Finset.prod_pow]
  refine ⟨?_, ?_⟩
  · refine Finset.prod_le_prod₀ (fun i _ => (hpos i).le) (fun i _ => ?_)
    nlinarith [sq_nonneg (1 - lam i)]
  · intro heq
    have hall : ∀ i, lam i = 1 := by
      by_contra hne
      push Not at hne
      obtain ⟨i₀, hi₀⟩ := hne
      have hlt : ∏ i, lam i < ∏ i, ((1 + lam i) / 2) ^ 2 := by
        rw [← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun i => ((1 + lam i) / 2) ^ 2) (Finset.mem_univ i₀)]
        have hP : 0 < ∏ i ∈ Finset.univ.erase i₀, lam i :=
          Finset.prod_pos fun i _ => hpos i
        have hPle : ∏ i ∈ Finset.univ.erase i₀, lam i ≤
            ∏ i ∈ Finset.univ.erase i₀, ((1 + lam i) / 2) ^ 2 :=
          Finset.prod_le_prod₀ (fun i _ => (hpos i).le) fun i _ => by
            nlinarith [sq_nonneg (1 - lam i)]
        have h1 : lam i₀ < ((1 + lam i₀) / 2) ^ 2 := by
          have : 0 < (1 - lam i₀) ^ 2 := by
            have : 1 - lam i₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hi₀)
            positivity
          nlinarith
        calc lam i₀ * ∏ i ∈ Finset.univ.erase i₀, lam i
            < ((1 + lam i₀) / 2) ^ 2 * ∏ i ∈ Finset.univ.erase i₀, lam i := by gcongr
          _ ≤ ((1 + lam i₀) / 2) ^ 2 * ∏ i ∈ Finset.univ.erase i₀, ((1 + lam i) / 2) ^ 2 := by
            gcongr
      exact absurd heq (ne_of_lt hlt)
    have : (diagonal lam : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      ext i j
      by_cases h : i = j
      · subst h; simp [hall i]
      · simp [h]
    rw [hCD, this, map_one]

/-- A positive definite matrix has a positive definite square root: `CFC.sqrt A` is positive
definite and its square is `A`.

Source: [R. Howard, *The John ellipsoid theorem* (§4, proof of Proposition 4.2,
p. 8)][howard1997john], which uses
the positive definite square root of `A`; here it is `CFC.sqrt A`, the square root of the continuous
functional calculus. -/
private lemma posDef_sqrt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef ∧ CFC.sqrt A * CFC.sqrt A = A := by
  have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A := hA.posSemidef.nonneg
  have hSS : CFC.sqrt A * CFC.sqrt A = A := by rw [← sq]; exact CFC.sq_sqrt A h0
  have hSpsd : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  refine ⟨?_, hSS⟩
  rw [hSpsd.posDef_iff_det_ne_zero]
  intro h
  have : A.det = 0 := by rw [← hSS, det_mul, h, zero_mul]
  exact hA.det_pos.ne' this

/-- **Strict log-concavity of the determinant at a midpoint.** For positive definite `A` and `B`,
`det A · det B ≤ det ((A + B) / 2) ^ 2`, with equality only if `A = B`.

Source: [R. Howard, *The John ellipsoid theorem* (§4, Proposition 4.2, pp. 8–9)][howard1997john],
which states, for `n > 0`, the stronger Minkowski determinant inequality
`det (A + B)^(1/n) ≥ det A^(1/n) + det B^(1/n)`, with equality exactly for `B = c A`. The midpoint
form here is derived by the reduction in its proof, to `C = P⁻¹ B P⁻¹` with `P² = A`, and
`det_le_det_half_one_add_sq`. -/
private lemma det_mul_det_le_det_half_add_sq {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hB : B.PosDef) :
    A.det * B.det ≤ (det ((1 / 2 : ℝ) • (A + B))) ^ 2 ∧
      (A.det * B.det = (det ((1 / 2 : ℝ) • (A + B))) ^ 2 → A = B) := by
  obtain ⟨hS, hSS⟩ := posDef_sqrt hA
  set S := CFC.sqrt A with hSdef
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSinv : S⁻¹.PosDef := hS.inv
  have hSS' : S * S⁻¹ = 1 := mul_nonsing_inv _ hSunit
  have hSS'' : S⁻¹ * S = 1 := nonsing_inv_mul _ hSunit
  have hSinv_inj : Function.Injective (S⁻¹).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit]
    exact hSinv.isUnit
  set C := S⁻¹ * B * S⁻¹ with hCdef
  have hC : C.PosDef := by
    have := hB.conjTranspose_mul_mul_same hSinv_inj
    rwa [hSinv.isHermitian.eq] at this
  have hBC : B = S * C * S := by
    rw [hCdef]
    calc B = (S * S⁻¹) * B * (S⁻¹ * S) := by rw [hSS', hSS'', one_mul, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hmid : (1 / 2 : ℝ) • (A + B) = S * ((1 / 2 : ℝ) • (1 + C)) * S := by
    have : S * ((1 / 2 : ℝ) • (1 + C)) * S = (1 / 2 : ℝ) • (S * S + S * C * S) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        smul_add]
    rw [this, hSS, ← hBC]
  have hdetS : S.det * S.det = A.det := by rw [← det_mul, hSS]
  have hdetmid : det ((1 / 2 : ℝ) • (A + B)) = A.det * det ((1 / 2 : ℝ) • (1 + C)) := by
    rw [hmid, det_mul, det_mul, ← hdetS]; ring
  have hdetB : B.det = A.det * C.det := by
    rw [hBC, det_mul, det_mul, ← hdetS]; ring
  obtain ⟨hle, heq⟩ := det_le_det_half_one_add_sq hC
  set m := det ((1 / 2 : ℝ) • (1 + C)) with hm
  have hApos : 0 < A.det := hA.det_pos
  rw [hdetmid, hdetB]
  refine ⟨?_, ?_⟩
  · calc A.det * (A.det * C.det) ≤ A.det * (A.det * m ^ 2) := by gcongr
      _ = (A.det * m) ^ 2 := by ring
  · intro h
    have : C.det = m ^ 2 := by
      have h2 : A.det * (A.det * C.det) = A.det * (A.det * m ^ 2) := by rw [h]; ring
      have := mul_left_cancel₀ hApos.ne' h2
      exact mul_left_cancel₀ hApos.ne' this
    have hC1 := heq this
    rw [hBC, hC1, Matrix.mul_one, hSS]

/-- The coordinates of the linear map of a matrix on `EuclideanSpace ℝ (Fin n)` are the product of
the matrix with the coordinate vector.

Proved here; the source has no such statement. -/
private lemma ofLp_toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin M y).ofLp = M *ᵥ y.ofLp := by
  simp [Matrix.toEuclideanLin]

/-- The squared norm in `EuclideanSpace ℝ (Fin n)` is the dot product of the coordinates with
themselves.

Proved here; the source has no such statement. -/
private lemma norm_sq_eq_dotProduct (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

/-- A matrix `N` with `Nᵀ N = 1` preserves the norm of `EuclideanSpace ℝ (Fin n)`.

Proved here; the source has no such statement. -/
private lemma norm_toEuclideanLin_of_transpose_mul {N : Matrix (Fin n) (Fin n) ℝ} (h : Nᵀ * N = 1)
    (y : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin N y‖ = ‖y‖ := by
  have h2 : ‖Matrix.toEuclideanLin N y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_sq_eq_dotProduct, norm_sq_eq_dotProduct, ofLp_toEuclideanLin]
    calc (N *ᵥ y.ofLp) ⬝ᵥ (N *ᵥ y.ofLp) = ((N *ᵥ y.ofLp) ᵥ* N) ⬝ᵥ y.ofLp := by
          rw [dotProduct_mulVec]
      _ = (Nᵀ *ᵥ (N *ᵥ y.ofLp)) ⬝ᵥ y.ofLp := by rw [Matrix.mulVec_transpose]
      _ = ((Nᵀ * N) *ᵥ y.ofLp) ⬝ᵥ y.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = y.ofLp ⬝ᵥ y.ofLp := by rw [h, one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- The linear map of a product of matrices on `EuclideanSpace ℝ (Fin n)` is the composition.

Proved here; the source has no such statement. -/
private lemma toEuclideanLin_mul (A B : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A * B) y = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B y) := by
  ext i
  simp [Matrix.mulVec_mulVec]

/-- **Polar decomposition of an ellipsoid.** For a matrix `M` with `det M ≠ 0` there is a positive
definite symmetric `T` with `unitBallImage T c = unitBallImage M c` and `det T = |det M|`.

Source: [R. Howard, *The John ellipsoid theorem* (§4, Lemma 4.1, pp. 7–8)][howard1997john], where
`A = P U` with `P` positive definite and `U` orthogonal, so that `A Bⁿ = P Bⁿ`. Here `T = P =
CFC.sqrt (M Mᵀ)` and `U = P⁻¹ M`; the source only cites the polar decomposition. -/
private lemma exists_posDef_unitBallImage_eq {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0)
    (c : EuclideanSpace ℝ (Fin n)) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, T.PosDef ∧ T.det = |M.det| ∧
      unitBallImage T c = unitBallImage M c := by
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMinj : Function.Injective Mᵀ.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit]
    rwa [Matrix.isUnit_iff_isUnit_det, det_transpose]
  have hA : (M * Mᵀ).PosDef := by
    have := Matrix.PosDef.mul_conjTranspose_self M (fun a b hab => hMinj (by
      show Mᵀ *ᵥ a = Mᵀ *ᵥ b
      rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose]; exact hab))
    simpa using this
  obtain ⟨hS, hSS⟩ := posDef_sqrt hA
  set S := CFC.sqrt (M * Mᵀ) with hSdef
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSinv : S⁻¹.PosDef := hS.inv
  have hSS' : S * S⁻¹ = 1 := mul_nonsing_inv _ hSunit
  have hSS'' : S⁻¹ * S = 1 := nonsing_inv_mul _ hSunit
  have hSinvT : (S⁻¹)ᵀ = S⁻¹ := by
    have := hSinv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set Q := S⁻¹ * M with hQdef
  have hQQ : Q * Qᵀ = 1 := by
    rw [hQdef, transpose_mul, hSinvT]
    calc S⁻¹ * M * (Mᵀ * S⁻¹) = S⁻¹ * (M * Mᵀ) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSS]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSS', hSS'', one_mul]
  have hQQ' : Qᵀ * Q = 1 := by
    exact mul_eq_one_comm.mp hQQ
  have hMSQ : M = S * Q := by
    rw [hQdef, ← Matrix.mul_assoc, hSS', one_mul]
  have hdet : S.det = |M.det| := by
    have h2 : S.det * S.det = M.det * M.det := by
      rw [← det_mul, hSS, det_mul, det_transpose]
    have h3 : S.det ^ 2 = |M.det| ^ 2 := by rw [sq_abs]; nlinarith
    exact (sq_eq_sq₀ hS.det_pos.le (abs_nonneg _)).mp h3
  refine ⟨S, hS, hdet, ?_⟩
  ext x
  simp only [mem_unitBallImage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Matrix.toEuclideanLin Qᵀ y, ?_, ?_⟩
    · rw [norm_toEuclideanLin_of_transpose_mul (by rw [transpose_transpose]; exact hQQ)]
      exact hy
    · rw [← toEuclideanLin_mul, hMSQ, Matrix.mul_assoc, hQQ, mul_one]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Matrix.toEuclideanLin Q y, ?_, ?_⟩
    · rw [norm_toEuclideanLin_of_transpose_mul hQQ']
      exact hy
    · rw [← toEuclideanLin_mul, hMSQ]

/-- **Maximal-volume inscribed ellipsoid.** `IsMaximalEllipsoid K T c` says that `T` is positive
definite and symmetric, that the ellipsoid `T(B₂ⁿ) + c` is contained in `K`, and that it has maximal
Lebesgue volume among all ellipsoids `T'(B₂ⁿ) + c'`, with `T'` positive definite, contained in `K`.

Source: [R. Howard, *The John ellipsoid theorem* (§1, p. 1, and §2, p. 2)][howard1997john], which
maximizes volume over the ellipsoids inside `K`; the page's positive definite parametrization is its
Lemma 4.1. -/
def IsMaximalEllipsoid (K : Set (EuclideanSpace ℝ (Fin n))) (T : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : Prop :=
  T.PosDef ∧ unitBallImage T c ⊆ K ∧
    ∀ (T' : Matrix (Fin n) (Fin n) ℝ) (c' : EuclideanSpace ℝ (Fin n)), T'.PosDef →
      unitBallImage T' c' ⊆ K → volume (unitBallImage T' c') ≤ volume (unitBallImage T c)

/-- The unit ball of `EuclideanSpace ℝ (Fin n)` has positive volume.

Proved here; the source has no such statement. -/
private lemma volume_closedBall_pos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  Metric.measure_closedBall_pos volume _ one_pos

/-- The unit ball of `EuclideanSpace ℝ (Fin n)` has finite volume.

Proved here; the source has no such statement. -/
private lemma volume_closedBall_lt_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
  measure_closedBall_lt_top

/-- For positive definite `T` and `T'`, the volume of `unitBallImage T' c'` is at most that of
`unitBallImage T c` if and only if `det T' ≤ det T`.

Derived here from `volume_unitBallImage`; the source has no such statement. -/
private lemma volume_unitBallImage_le_iff {T T' : Matrix (Fin n) (Fin n) ℝ}
    {c c' : EuclideanSpace ℝ (Fin n)}
    (hT : T.PosDef) (hT' : T'.PosDef) :
    volume (unitBallImage T' c') ≤ volume (unitBallImage T c) ↔ T'.det ≤ T.det := by
  rw [volume_unitBallImage, volume_unitBallImage, abs_of_pos hT.det_pos, abs_of_pos hT'.det_pos,
    ENNReal.mul_le_mul_iff_left volume_closedBall_pos.ne' volume_closedBall_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff hT.det_pos.le]

/-- A maximal-volume ellipsoid has maximal determinant among the positive definite ellipsoids
contained in `K`.

Derived here from `volume_unitBallImage_le_iff`; the source has no such statement. -/
private lemma IsMaximalEllipsoid.det_le {K : Set (EuclideanSpace ℝ (Fin n))}
    {T T' : Matrix (Fin n) (Fin n) ℝ}
    {c c' : EuclideanSpace ℝ (Fin n)} (h : IsMaximalEllipsoid K T c) (hT' : T'.PosDef)
    (hsub : unitBallImage T' c' ⊆ K) : T'.det ≤ T.det :=
  (volume_unitBallImage_le_iff h.1 hT').mp (h.2.2 T' c' hT' hsub)

/-- For fixed `y`, the point `M y + c` depends continuously on the pair `(M, c)`.

Proved here; the source has no such statement. -/
private lemma continuous_unitBallImage_point (y : EuclideanSpace ℝ (Fin n)) :
    Continuous fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) =>
      Matrix.toEuclideanLin p.1 y + p.2 := by
  have h : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => Matrix.toEuclideanLin M y := by
    have h1 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ y.ofLp :=
      Continuous.matrix_mulVec continuous_id continuous_const
    have h2 : (fun M : Matrix (Fin n) (Fin n) ℝ => Matrix.toEuclideanLin M y) =
        fun M => WithLp.toLp 2 (M *ᵥ y.ofLp) := by
      funext M
      ext i
      simp
    rw [h2]
    exact (PiLp.continuous_toLp 2 _).comp h1
  exact (h.comp continuous_fst).add continuous_snd

/-- **Existence of a maximal-volume inscribed ellipsoid.** A compact set `K` with nonempty interior
contains a maximal-volume ellipsoid.

Source: [R. Howard, *The John ellipsoid theorem* (§2, Lemma 2.1, pp. 2–3)][howard1997john]: the set
of pairs `(A, b)` with `A Bⁿ + b ⊆ K` is closed and bounded, so `|det A|` has a maximum on it. The
source's proof does not mention that the set is nonempty or that the maximum is positive, which use
the interior of `K` here, and its maximizer `A₀` is an arbitrary matrix;
`exists_posDef_unitBallImage_eq` replaces it by a positive definite one. -/
private lemma exists_isMaximalEllipsoid {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hKint : (interior K).Nonempty) :
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)),
      IsMaximalEllipsoid K T c := by
  set S : Set (Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {p | unitBallImage p.1 p.2 ⊆ K} with hS
  have hSeq : S = ⋂ (y : EuclideanSpace ℝ (Fin n)) (_ : ‖y‖ ≤ 1),
      {p | Matrix.toEuclideanLin p.1 y + p.2 ∈ K} := by
    ext p
    simp only [hS, Set.mem_ofPred_eq, unitBallImage_subset_iff, Set.mem_iInter]
  have hSclosed : IsClosed S := by
    rw [hSeq]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      hKc.isClosed.preimage (continuous_unitBallImage_point y)
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set Box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => Set.Icc (-(2 * R)) (2 * R)
    with hBox
  have hSbox : S ⊆ Box ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro p hp
    have hmem : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1 →
        Matrix.toEuclideanLin p.1 y + p.2 ∈ K := unitBallImage_subset_iff.mp hp
    have hc : ‖p.2‖ ≤ R := by
      have h0 := hR (hmem 0 (by simp))
      simpa using h0
    refine ⟨?_, by simpa using hc⟩
    intro i _ j _
    have hy : ‖(EuclideanSpace.single j (1 : ℝ))‖ ≤ 1 := by simp
    have h1 : ‖Matrix.toEuclideanLin p.1 (EuclideanSpace.single j 1) + p.2‖ ≤ R := by
      simpa using hR (hmem _ hy)
    have h2 : ‖Matrix.toEuclideanLin p.1 (EuclideanSpace.single j 1)‖ ≤ 2 * R := by
      calc _ = ‖(Matrix.toEuclideanLin p.1 (EuclideanSpace.single j 1) + p.2) - p.2‖ := by simp
        _ ≤ ‖Matrix.toEuclideanLin p.1 (EuclideanSpace.single j 1) + p.2‖ + ‖p.2‖ :=
          norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have h3 := PiLp.norm_apply_le (Matrix.toEuclideanLin p.1 (EuclideanSpace.single j 1)) i
    have e : (Matrix.toEuclideanLin p.1 (EuclideanSpace.single j 1)) i = p.1 i j := by
      simp
    rw [e, Real.norm_eq_abs] at h3
    exact abs_le.mp (h3.trans h2)
  have hBoxc : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hSc : IsCompact S :=
    (hBoxc.prod (isCompact_closedBall _ _)).of_isClosed_subset hSclosed hSbox
  obtain ⟨x₀, hx₀⟩ := hKint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  set M₀ : Matrix (Fin n) (Fin n) ℝ := (r / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) with hM₀
  have hp₀ : (M₀, x₀) ∈ S := by
    change unitBallImage M₀ x₀ ⊆ K
    rw [unitBallImage_subset_iff]
    intro y hy
    have e : Matrix.toEuclideanLin M₀ y = (r / 2 : ℝ) • y := by
      ext i
      simp [hM₀]
    rw [e]
    refine interior_subset (hball ?_)
    rw [mem_ball_iff_norm]
    simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    nlinarith
  have hcont : ContinuousOn
      (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) => |p.1.det|) S :=
    (continuous_abs.comp (Continuous.matrix_det continuous_fst)).continuousOn
  obtain ⟨p, hpS, hpmax⟩ := hSc.exists_isMaxOn ⟨_, hp₀⟩ hcont
  have hdet0 : |M₀.det| ≤ |p.1.det| := isMaxOn_iff.mp hpmax _ hp₀
  have hdetM₀ : |M₀.det| = (r / 2) ^ n := by
    rw [hM₀, det_smul, det_one, mul_one, Fintype.card_fin, abs_of_pos (by positivity)]
  have hdetp : p.1.det ≠ 0 := by
    intro h
    rw [h, abs_zero, hdetM₀] at hdet0
    have : 0 < (r / 2) ^ n := by positivity
    linarith
  obtain ⟨T, hTpd, hTdet, hTeq⟩ := exists_posDef_unitBallImage_eq hdetp p.2
  refine ⟨T, p.2, hTpd, ?_, fun T' c' hT' hsub => ?_⟩
  · rw [hTeq]; exact hpS
  · rw [volume_unitBallImage_le_iff hTpd hT', ← abs_of_pos hT'.det_pos, ← abs_of_pos hTpd.det_pos,
      hTdet]
    simpa [abs_abs] using isMaxOn_iff.mp hpmax (T', c') hsub

/-- The inner product of `EuclideanSpace ℝ (Fin n)` is the dot product of the coordinates.

Proved here; the source has no such statement. -/
private lemma inner_eq_dotProduct' (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Two inscribed ellipsoids with the same matrix and different centers are not maximal.** If
`unitBallImage T c₁` and `unitBallImage T c₂` lie in the convex set `K`, with `T` positive definite
and `c₁ ≠ c₂`, then `K` contains a positive definite ellipsoid of strictly larger determinant.

Source: [R. Howard, *The John ellipsoid theorem* (§4, end of the proof of Theorem 3, pp. 9–10, with
Figure 7)][howard1997john], which says that the convex hull of the two ellipsoids contains an
ellipsoid of greater volume and draws it, after an affine change of variables, for two balls.
Here the ellipsoid is explicit: `T R (B₂ⁿ)` centered at the midpoint, with `R = 1 + w wᵀ / ‖w‖`
and `w = T⁻¹ (c₂ - c₁) / 2`; its determinant is `(1 + ‖w‖) det T`, and each of its points is a
convex combination of two points of the two given ellipsoids. -/
private lemma exists_bigger_of_ne_centers {K : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ K)
    {T : Matrix (Fin n) (Fin n) ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin n)} (hT : T.PosDef)
    (h₁ : unitBallImage T c₁ ⊆ K) (h₂ : unitBallImage T c₂ ⊆ K) (hne : c₁ ≠ c₂) :
    ∃ (T' : Matrix (Fin n) (Fin n) ℝ) (c' : EuclideanSpace ℝ (Fin n)),
      T'.PosDef ∧ unitBallImage T' c' ⊆ K ∧ T.det < T'.det := by
  have hTunit : IsUnit T.det := isUnit_iff_ne_zero.mpr hT.det_pos.ne'
  have hTT : T * T⁻¹ = 1 := mul_nonsing_inv _ hTunit
  set d : EuclideanSpace ℝ (Fin n) := c₂ - c₁ with hd
  have hd0 : d.ofLp ≠ 0 := by
    intro h
    apply hne
    have : d = 0 := by ext i; simpa using congrFun h i
    exact (sub_eq_zero.mp this).symm
  set w : Fin n → ℝ := (1 / 2 : ℝ) • (T⁻¹ *ᵥ d.ofLp) with hw
  have hTw : T *ᵥ w = (1 / 2 : ℝ) • d.ofLp := by
    rw [hw, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hTT, one_mulVec]
  have hw0 : w ≠ 0 := by
    intro h
    apply hd0
    have : (1 / 2 : ℝ) • d.ofLp = 0 := by rw [← hTw, h, mulVec_zero]
    simpa using this
  have hq : 0 < w ⬝ᵥ w := by
    rcases (dotProduct_star_self_nonneg w).lt_or_eq with h | h
    · simpa using h
    · exact absurd (dotProduct_self_eq_zero.mp (by simpa using h.symm)) hw0
  set ρ : ℝ := Real.sqrt (w ⬝ᵥ w) with hρ
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hq
  have hρsq : ρ * ρ = w ⬝ᵥ w := Real.mul_self_sqrt hq.le
  set R : Matrix (Fin n) (Fin n) ℝ := 1 + vecMulVec ((1 / ρ) • w) w with hR
  have hRdet : R.det = 1 + ρ := by
    have : R = 1 + replicateCol Unit ((1 / ρ) • w) * replicateRow Unit w := by
      rw [hR, vecMulVec_eq Unit]
    rw [this, det_one_add_replicateCol_mul_replicateRow]
    rw [dotProduct_smul, smul_eq_mul]
    field_simp
    linarith
  set M := T * R with hM
  have hMdet : M.det = T.det * (1 + ρ) := by rw [hM, det_mul, hRdet]
  have hMgt : T.det < |M.det| := by
    rw [hMdet, abs_of_pos (by have := hT.det_pos; positivity)]
    have := hT.det_pos
    nlinarith
  have hMne : M.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hMgt; linarith [hT.det_pos]
  set c : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (c₁ + c₂) with hc
  have hsub : unitBallImage M c ⊆ K := by
    rw [unitBallImage_subset_iff]
    intro y hy
    set s : ℝ := (w ⬝ᵥ y.ofLp) / ρ with hs
    have hs1 : |s| ≤ 1 := by
      have h1 : |w ⬝ᵥ y.ofLp| ≤ ρ := by
        have := abs_real_inner_le_norm (WithLp.toLp 2 w) y
        rw [inner_eq_dotProduct'] at this
        have hn : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ = ρ := by
          rw [hρ, ← Real.sqrt_sq (norm_nonneg _)]
          congr 1
          rw [norm_sq_eq_dotProduct]
        rw [hn] at this
        simpa using this.trans (by nlinarith [norm_nonneg y] : ρ * ‖y‖ ≤ ρ)
      rw [hs, abs_div, abs_of_pos hρpos, div_le_one hρpos]
      exact h1
    set l : ℝ := (1 + s) / 2 with hl
    have hl0 : 0 ≤ l := by have := (abs_le.mp hs1).1; rw [hl]; linarith
    have hl1 : 0 ≤ 1 - l := by have := (abs_le.mp hs1).2; rw [hl]; linarith
    have hmem₁ : Matrix.toEuclideanLin T y + c₁ ∈ K := unitBallImage_subset_iff.mp h₁ y hy
    have hmem₂ : Matrix.toEuclideanLin T y + c₂ ∈ K := unitBallImage_subset_iff.mp h₂ y hy
    have hRy : R *ᵥ y.ofLp = y.ofLp + (w ⬝ᵥ y.ofLp / ρ) • w := by
      rw [hR, Matrix.add_mulVec, one_mulVec, vecMulVec_mulVec]
      congr 1
      rw [op_smul_eq_smul, smul_smul]
      congr 1
      field_simp
    have hMy : M *ᵥ y.ofLp = T *ᵥ y.ofLp + (s / 2) • d.ofLp := by
      rw [hM, ← Matrix.mulVec_mulVec, hRy, Matrix.mulVec_add, Matrix.mulVec_smul, hTw,
        smul_smul]
      congr 2
      rw [hs]; ring
    have key : Matrix.toEuclideanLin M y + c =
        (1 - l) • (Matrix.toEuclideanLin T y + c₁) + l • (Matrix.toEuclideanLin T y + c₂) := by
      ext i
      have e1 : (Matrix.toEuclideanLin M y) i = (M *ᵥ y.ofLp) i :=
        congrFun (ofLp_toEuclideanLin M y) i
      have e2 : (Matrix.toEuclideanLin T y) i = (T *ᵥ y.ofLp) i :=
        congrFun (ofLp_toEuclideanLin T y) i
      have e3 : d.ofLp i = c₂.ofLp i - c₁.ofLp i := by simp [hd]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1, e2, hMy, Pi.add_apply,
        Pi.smul_apply, e3, hc, hl]
      ring
    rw [key]
    exact hconv hmem₁ hmem₂ hl1 hl0 (by ring)
  obtain ⟨S, hSpd, hSdet, hSeq⟩ := exists_posDef_unitBallImage_eq hMne c
  exact ⟨S, c, hSpd, by rw [hSeq]; exact hsub, by rw [hSdet]; exact hMgt⟩

/-- **Uniqueness of the maximal-volume inscribed ellipsoid.** Two maximal-volume ellipsoids of a
convex set `K` have the same matrix and the same center.

Source: [R. Howard, *The John ellipsoid theorem* (§4, Theorem 3, stated on p. 7 and proved on
pp. 9–10)][howard1997john]: the matrices agree by the midpoint ellipsoid and
`det_mul_det_le_det_half_add_sq`, and the centers by `exists_bigger_of_ne_centers`. -/
private lemma IsMaximalEllipsoid.unique {K : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ K)
    {T₁ T₂ : Matrix (Fin n) (Fin n) ℝ} {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsMaximalEllipsoid K T₁ c₁) (h₂ : IsMaximalEllipsoid K T₂ c₂) :
    T₁ = T₂ ∧ c₁ = c₂ := by
  have hdet1 : T₂.det ≤ T₁.det := h₁.det_le h₂.1 h₂.2.1
  have hdet2 : T₁.det ≤ T₂.det := h₂.det_le h₁.1 h₁.2.1
  have hdeq : T₁.det = T₂.det := le_antisymm hdet2 hdet1
  set T : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (T₁ + T₂) with hT
  set c : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (c₁ + c₂) with hc
  have hTpd : T.PosDef := (h₁.1.add h₂.1).smul (by norm_num)
  have hsub : unitBallImage T c ⊆ K := by
    rw [unitBallImage_subset_iff]
    intro y hy
    have hm₁ := unitBallImage_subset_iff.mp h₁.2.1 y hy
    have hm₂ := unitBallImage_subset_iff.mp h₂.2.1 y hy
    have : Matrix.toEuclideanLin T y + c =
        (1 / 2 : ℝ) • (Matrix.toEuclideanLin T₁ y + c₁) +
          (1 / 2 : ℝ) • (Matrix.toEuclideanLin T₂ y + c₂) := by
      rw [hT, hc]
      simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_add]
      abel
    rw [this]
    exact hconv hm₁ hm₂ (by norm_num) (by norm_num) (by norm_num)
  have hdetT : T.det ≤ T₁.det := h₁.det_le hTpd hsub
  obtain ⟨hle, heq⟩ := det_mul_det_le_det_half_add_sq h₁.1 h₂.1
  have hT12 : T₁ = T₂ := by
    apply heq
    have h0 : 0 ≤ T.det := hTpd.det_pos.le
    have hsq : T.det ^ 2 ≤ T₁.det * T₂.det := by
      rw [← hdeq]; nlinarith
    exact le_antisymm hle hsq
  subst hT12
  refine ⟨rfl, ?_⟩
  by_contra hne
  obtain ⟨T', c', hpd, hsub', hlt⟩ :=
    exists_bigger_of_ne_centers hconv h₁.1 h₁.2.1 h₂.2.1 hne
  have := h₁.det_le hpd hsub'
  linarith

/-- **John's maximal-volume inscribed ellipsoid.** Let `K ⊆ ℝⁿ` (`n ≥ 1`) be compact and convex
with nonempty interior. Then:

1. (Existence.) some ellipsoid `T(B₂ⁿ) + c`, with `T` positive definite and symmetric, contained
   in `K` has maximal volume among all such ellipsoids contained in `K`;
2. (Uniqueness.) two such maximal ellipsoids have the same `T` and the same `c`;
3. (Symmetry.) if `K = -K`, the center `c` of a maximal ellipsoid is `0`.

The hypothesis `1 ≤ n` of the page is not used, as the statement holds in dimension `0`, and is
named `_hn`.

Source: [R. Howard, *The John ellipsoid theorem* (§2, Lemma 2.1, and §4, Lemma 4.1, Proposition 4.2
and Theorem 3)][howard1997john], for items 1 and 2. The source does not state item 3, which is
derived here from item 2: reflecting a maximal ellipsoid in the origin gives a maximal ellipsoid
of the same volume, with center `-c`. The proof of its Theorem 2 (§3, p. 6) says only that a
variant of Lemma 2.1 gives a symmetric ellipsoid of maximal volume in a symmetric body, for the
`√n` bound, without relating it to the unique maximal ellipsoid. The page's other sources, John
(1948) and Artstein-Avidan, Giannopoulos and Milman, were not opened. -/
theorem john_ellipsoid (n : ℕ) (_hn : 1 ≤ n) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hKc : IsCompact K) (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty) :
    (∃ (T : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)), IsMaximalEllipsoid K T c) ∧
    (∀ (T₁ T₂ : Matrix (Fin n) (Fin n) ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin n)),
      IsMaximalEllipsoid K T₁ c₁ → IsMaximalEllipsoid K T₂ c₂ → T₁ = T₂ ∧ c₁ = c₂) ∧
    ((∀ x ∈ K, -x ∈ K) → ∀ (T : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)),
      IsMaximalEllipsoid K T c → c = 0) := by
  refine ⟨exists_isMaximalEllipsoid hKc hKint, fun _ _ _ _ h₁ h₂ => h₁.unique hKconv h₂, ?_⟩
  intro hsymm T c h
  have h' : IsMaximalEllipsoid K T (-c) := by
    refine ⟨h.1, ?_, fun T' c' hT' hsub => ?_⟩
    · rw [unitBallImage_subset_iff]
      intro y hy
      have := hsymm _ (unitBallImage_subset_iff.mp h.2.1 (-y) (by simpa using hy))
      have e : Matrix.toEuclideanLin T y + -c = -(Matrix.toEuclideanLin T (-y) + c) := by
        rw [map_neg]; abel
      rw [e]
      exact this
    · have := h.2.2 T' c' hT' hsub
      rwa [volume_unitBallImage T (-c), ← volume_unitBallImage T c]
  have := (h.unique hKconv h').2
  have h2 : (2 : ℝ) • c = 0 := by
    rw [two_smul]
    nth_rewrite 1 [this]
    simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end

end MathlibExt.Geometry.JohnEllipsoid
