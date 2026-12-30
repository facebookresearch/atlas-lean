/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frobenius distance from an idempotent to an orthogonal projection

The shifted Hermitian part $H=Q+Q^*-I$ converts the distance problem into a linear trace
problem on projections. Idempotency of $Q$ forces the eigenvalues of $H$ outside $(-1,1)$.
In an eigenbasis, the trace is uniquely maximized by taking precisely the positive coordinates.
Complementing a projection exchanges the smallest and largest squared distances.
-/

open Matrix Unitary Finset
open scoped ComplexOrder Matrix.Norms.Frobenius

namespace Matrix.IdempotentApproximation

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def center (Q : Mat n) : Mat n := Q + Qᴴ - 1

private theorem center_hermitian (Q : Mat n) : (center Q).IsHermitian := by
  simp only [Matrix.IsHermitian, center, conjTranspose_sub, conjTranspose_add,
    conjTranspose_conjTranspose, conjTranspose_one, add_comm]

/-- **Positive spectral projection of the shifted Hermitian part.**

For a complex square matrix $Q$, form $H=Q+Q^*-I$. This orthogonal projection acts by one
on the eigenspaces of $H$ with positive eigenvalues and by zero on the remaining eigenspaces.
It is defined whether or not $Q$ is idempotent.

Source: X. Tian, Q. Xu and C. Fu, *The Frobenious distances from projections to an
idempotent matrix* (preprint title), Linear Algebra and its Applications 688 (2024), 21–43,
[DOI](https://doi.org/10.1016/j.laa.2024.02.010), read in
[arXiv:2312.01233v2, Definition 2.1, (2.2), p. 5](https://arxiv.org/pdf/2312.01233v2#page=5).
The authors define the matched projection of an idempotent by a different formula.
Tian, Xu and Fu recall (2.2) from their earlier work [6], not consulted here. The positive
spectral description is proved here. -/
@[expose] public noncomputable def matchedProjection (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.IsHermitian.cfc (A := Q + Qᴴ - 1) (by
    simp only [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_add,
      conjTranspose_conjTranspose, conjTranspose_one, add_comm])
    (fun t : ℝ ↦ if 0 < t then 1 else 0)

private def Proj (P : Mat n) : Prop := P.IsHermitian ∧ P * P = P

private noncomputable def pick (d : Fin n → ℝ) : Mat n :=
  diagonal (fun i ↦ if 0 < d i then 1 else 0)

section

/- Every eigenvalue of the Hermitian center of an idempotent has absolute value at least one. -/
private theorem one_le_abs_eigen {n : ℕ} (Q : Mat n) (hQ : Q * Q = Q) (i : Fin n) :
    1 ≤ |(center_hermitian Q).eigenvalues i| := by
  have hstar : Qᴴ * Qᴴ = Qᴴ := by
    simpa only [conjTranspose_mul] using congrArg Matrix.conjTranspose hQ
  have hgram : center Q * center Q - 1 = (Q - Qᴴ)ᴴ * (Q - Qᴴ) := by
    simp only [center, conjTranspose_sub, conjTranspose_conjTranspose]
    noncomm_ring [hQ, hstar]
  have hpos : (center Q * center Q - 1).PosSemidef :=
    hgram ▸ posSemidef_conjTranspose_mul_self _
  let h := center_hermitian Q
  let v := h.eigenvectorBasis i
  have hv : star (⇑v) ⬝ᵥ ⇑v = (1 : ℂ) := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      h.eigenvectorBasis.orthonormal.1 i]
    norm_num
  have he := hpos.re_dotProduct_nonneg (⇑v)
  have hvec : center Q *ᵥ ⇑v = h.eigenvalues i • ⇑v := h.mulVec_eigenvectorBasis i
  simp only [sub_mulVec, ← mulVec_mulVec, hvec, mulVec_smul, one_mulVec, dotProduct_sub,
    dotProduct_smul, hv, map_sub, RCLike.smul_re, RCLike.one_re, mul_one] at he
  change 1 ≤ |h.eigenvalues i|
  nlinarith [sq_abs (h.eigenvalues i), abs_nonneg (h.eigenvalues i)]

/- The Hermitian center of an idempotent has no zero eigenvalue. -/
private theorem eigen_ne_zero {n : ℕ} (Q : Mat n) (hQ : Q * Q = Q) (i : Fin n) :
    (center_hermitian Q).eigenvalues i ≠ 0 :=
  abs_pos.mp (zero_lt_one.trans_le (one_le_abs_eigen Q hQ i))

end

section

variable {n : ℕ}

private theorem frobenius_sq_eq_re_trace {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    (X : Matrix m k 𝕜) : ‖X‖ ^ 2 = RCLike.re (Xᴴ * X).trace := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Finset.sum_comm]
  simp only [Real.rpow_two, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    RCLike.star_def, RCLike.conj_mul, map_sum, RCLike.re_ofReal_pow]

/- The squared Frobenius distance from a projection to an arbitrary matrix. -/
private theorem distance_trace (Q P : Mat n) (hP : Proj P) :
    ‖P - Q‖ ^ 2 = ‖Q‖ ^ 2 - (P * center Q).trace.re := by
  rw [frobenius_sq_eq_re_trace, frobenius_sq_eq_re_trace]
  change ((P - Q)ᴴ * (P - Q)).trace.re = (Qᴴ * Q).trace.re - (P * center Q).trace.re
  simp only [center, conjTranspose_sub, hP.1.eq, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_add, hP.2, Matrix.mul_one, trace_sub, trace_add, Complex.sub_re,
    Complex.add_re, trace_mul_comm Qᴴ P]
  ring

/- The complement of an orthogonal projection is an orthogonal projection. -/
private theorem proj_compl (P : Mat n) (hP : Proj P) : Proj (1 - P) := by
  refine ⟨?_, ?_⟩
  · change (1 - P)ᴴ = 1 - P
    rw [conjTranspose_sub, conjTranspose_one, hP.1.eq]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self, sub_zero]

/- The sum of squared distances to complementary projections is independent of the projection. -/
private theorem complement_sum (Q P : Mat n) (hP : Proj P) :
    ‖P - Q‖ ^ 2 + ‖(1 - P) - Q‖ ^ 2 = 2 * ‖Q‖ ^ 2 - (center Q).trace.re := by
  rw [distance_trace Q P hP, distance_trace Q (1 - P) (proj_compl P hP), Matrix.sub_mul,
    Matrix.one_mul, trace_sub, Complex.sub_re]
  ring

end

section

variable {n : ℕ}

/- The real part of a diagonal entry of a Hermitian projection is nonnegative. -/
private theorem diag_nonneg (P : Mat n) (hP : Proj P) (i : Fin n) : 0 ≤ (P i i).re := by
  have h := posSemidef_conjTranspose_mul_self P
  rw [hP.1.eq, hP.2] at h
  exact (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1

/- The real part of a diagonal entry of a Hermitian projection is at most one. -/
private theorem diag_le_one (P : Mat n) (hP : Proj P) (i : Fin n) : (P i i).re ≤ 1 := by
  have h : Proj (1 - P) := ⟨isHermitian_one.sub hP.1, IsIdempotentElem.one_sub hP.2⟩
  simpa using diag_nonneg (1 - P) h i

/- A Hermitian projection with the zero-one diagonal prescribed by `d` is `pick d`. -/
private theorem projection_eq_pick (P : Mat n) (d : Fin n → ℝ) (hP : Proj P)
    (hd : ∀ i, (P i i).re = if 0 < d i then 1 else 0) : P = pick d := by
  -- The diagonal entry of `Aᴴ * A` is the squared norm of the corresponding column.
  have column_zero (A : Mat n) (hA : Proj A) (j : Fin n) (hj : (A j j).re = 0) :
      ∀ i, A i j = 0 := by
    have hreal := Complex.conj_eq_iff_re.mp (hA.1.apply j j)
    have hzero : A j j = 0 := by simpa [hj] using hreal.symm
    have hgram : Aᴴ * A = A := by rw [hA.1.eq, hA.2]
    have hcol := dotProduct_star_self_eq_zero (v := fun i ↦ A i j)
    exact congrFun (hcol.mp ((congrArg (fun B : Mat n ↦ B j j) hgram).trans hzero))
  apply Matrix.ext
  intro i j
  by_cases hj : 0 < d j
  · have hcomp : Proj (1 - P) := ⟨isHermitian_one.sub hP.1, IsIdempotentElem.one_sub hP.2⟩
    have h := column_zero (1 - P) hcomp j (by simp [hd, hj]) i
    have he : P i j = (1 : Mat n) i j := (sub_eq_zero.mp h).symm
    rw [he]
    by_cases hij : i = j
    · subst i
      simp [pick, hj]
    · simp [pick, hij]
  · rw [column_zero P hP j (by simpa [hj] using hd j) i]
    by_cases hij : i = j <;> simp [pick, hij, hj]

end

section

/- A nonzero real weight has a unique maximizing endpoint on the unit interval. -/
private theorem weighted_selector {n : ℕ} (d p : Fin n → ℝ) (hne : ∀ i, d i ≠ 0)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    (∑ i, d i * p i) ≤ (∑ i, d i * (if 0 < d i then 1 else 0)) ∧
      (((∑ i, d i * p i) = ∑ i, d i * (if 0 < d i then 1 else 0)) ↔
        ∀ i, p i = (if 0 < d i then 1 else 0)) := by
  have he (i : Fin n) : d i * p i ≤ d i * (if 0 < d i then 1 else 0) := by
    split_ifs with hi
    · exact mul_le_mul_of_nonneg_left (hp1 i) hi.le
    · exact mul_le_mul_of_nonpos_left (hp0 i) (le_of_not_gt hi)
  constructor
  · exact Finset.sum_le_sum fun i _ ↦ he i
  · constructor
    · intro h i
      have h' := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ he j)).mp h i (Finset.mem_univ i)
      exact mul_left_cancel₀ (hne i) h'
    · intro h
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun t ↦ d i * t) (h i)

end

section

variable {n : ℕ}

/- The matrix of `P` in the orthonormal eigenbasis of `center Q`. -/
private noncomputable def coords (Q P : Mat n) : Mat n :=
  conjStarAlgAut ℂ _ (star (center_hermitian Q).eigenvectorUnitary) P

private theorem coords_injective (Q : Mat n) : Function.Injective (coords Q) :=
  (conjStarAlgAut ℂ _ (star (center_hermitian Q).eigenvectorUnitary)).injective

private theorem coords_proj_iff (Q P : Mat n) : Proj (coords Q P) ↔ Proj P := by
  let e := conjStarAlgAut ℂ _ (star (center_hermitian Q).eigenvectorUnitary)
  change (star (e P) = e P ∧ e P * e P = e P) ↔ (star P = P ∧ P * P = P)
  have hinj : Function.Injective (fun X : Mat n ↦ e X) := e.injective
  rw [← map_star, ← map_mul]
  exact and_congr hinj.eq_iff hinj.eq_iff

private theorem coords_proj (Q P : Mat n) (hP : Proj P) : Proj (coords Q P) :=
  (coords_proj_iff Q P).2 hP

private theorem coords_matched (Q : Mat n) :
    coords Q (matchedProjection Q) = pick (center_hermitian Q).eigenvalues := by
  have hm : matchedProjection Q =
      (center_hermitian Q).cfc (fun t : ℝ ↦ if 0 < t then 1 else 0) := rfl
  rw [hm]
  unfold coords IsHermitian.cfc pick
  rw [← conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]
  congr 1
  funext i
  by_cases hi : 0 < (center_hermitian Q).eigenvalues i <;> simp [Function.comp_apply, hi]

private theorem matched_proj (Q : Mat n) : Proj (matchedProjection Q) := by
  rw [← coords_proj_iff Q, coords_matched]
  constructor
  · apply isHermitian_diagonal_iff.mpr
    intro i
    by_cases hi : 0 < (center_hermitian Q).eigenvalues i <;> simp [hi]
  · unfold pick
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : 0 < (center_hermitian Q).eigenvalues i <;> simp [hi]

private theorem trace_coords (Q P : Mat n) : (P * center Q).trace.re =
    ∑ i, (center_hermitian Q).eigenvalues i * ((coords Q P) i i).re := by
  let e := conjStarAlgAut ℂ _ (star (center_hermitian Q).eigenvectorUnitary)
  have htr (X : Mat n) : (e X).trace = X.trace := by
    rw [conjStarAlgAut_star_apply, trace_mul_cycle, ← coe_star, coe_mul_star_self, one_mul]
  rw [← htr (P * center Q), map_mul]
  change ((coords Q P) * e (center Q)).trace.re = _
  rw [(center_hermitian Q).conjStarAlgAut_star_eigenvectorUnitary]
  simp [Matrix.trace, Matrix.diag, mul_diagonal, Complex.mul_re, mul_comm]

end

private theorem trace_extreme {n : ℕ} (Q P : Mat n) (hQ : Q * Q = Q) (hP : Proj P) :
    (P * center Q).trace.re ≤ (matchedProjection Q * center Q).trace.re ∧
      ((P * center Q).trace.re = (matchedProjection Q * center Q).trace.re ↔
        P = matchedProjection Q) := by
  let d := (center_hermitian Q).eigenvalues
  let W := coords Q P
  have hpW : Proj W := coords_proj Q P hP
  have sel := weighted_selector d (fun i ↦ (W i i).re) (eigen_ne_zero Q hQ)
    (diag_nonneg W hpW) (diag_le_one W hpW)
  have hdiag (i : Fin n) : ((pick d) i i).re = (if 0 < d i then 1 else 0) := by
    by_cases hi : 0 < d i <;> simp [pick, hi]
  have hp : (P * center Q).trace.re = ∑ i, d i * (W i i).re := trace_coords Q P
  have he : (matchedProjection Q * center Q).trace.re = ∑ i, d i * (if 0 < d i then 1 else 0) := by
    rw [trace_coords, coords_matched]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (d i * ·) (hdiag i)
  refine ⟨by simpa only [hp, he] using sel.1, ?_⟩
  constructor
  · intro h
    have hw : W = pick d := projection_eq_pick W d hpW (sel.2.mp (by rwa [hp, he] at h))
    exact (coords_injective Q) (hw.trans (coords_matched Q).symm)
  · rintro rfl
    rfl

private theorem nearest {n : ℕ} (Q P : Mat n) (hQ : Q * Q = Q) (hP : Proj P) :
    ‖matchedProjection Q - Q‖ ≤ ‖P - Q‖ ∧
      (‖P - Q‖ = ‖matchedProjection Q - Q‖ ↔ P = matchedProjection Q) := by
  have h := trace_extreme Q P hQ hP
  have hp := distance_trace Q P hP
  have hm := distance_trace Q (matchedProjection Q) (matched_proj Q)
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [h.1]), ?_⟩
  constructor
  · intro he
    apply h.2.mp
    rw [he] at hp
    linarith only [hp, hm]
  · rintro rfl
    rfl

private theorem farthest {n : ℕ} (Q P : Mat n) (hQ : Q * Q = Q) (hP : Proj P) :
    ‖P - Q‖ ≤ ‖(1 - matchedProjection Q) - Q‖ ∧
      (‖P - Q‖ = ‖(1 - matchedProjection Q) - Q‖ ↔ P = 1 - matchedProjection Q) := by
  have h := nearest Q (1 - P) hQ (proj_compl P hP)
  have hp := complement_sum Q P hP
  have he := complement_sum Q (matchedProjection Q) (matched_proj Q)
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h.1
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hp, he, hs]), ?_⟩
  constructor
  · intro hv
    have hc : 1 - P = matchedProjection Q := by
      apply h.2.mp
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hv] at hp
      linarith only [hp, he]
    rw [← hc]
    abel
  · rintro rfl
    rfl

/-- **Unique nearest and farthest orthogonal projections to a complex idempotent.**

Let $Q$ be a complex square matrix with $Q^2=Q$, not necessarily Hermitian. Let $E$ be the
positive spectral projection of $Q+Q^*-I$. Both $E$ and $I-E$ are orthogonal projections.
For every Hermitian idempotent $P$ of the same size,
$\|E-Q\|_F\le\|P-Q\|_F\le\|I-E-Q\|_F$. Equality in the first bound holds exactly when $P=E$;
equality in the second holds exactly when $P=I-E$. No rank is prescribed for $P$.

Source: X. Tian, Q. Xu and C. Fu, *The Frobenious distances from projections to an
idempotent matrix* (preprint title), Linear Algebra and its Applications 688 (2024), 21–43,
[DOI](https://doi.org/10.1016/j.laa.2024.02.010), read in
[arXiv:2312.01233v2](https://arxiv.org/pdf/2312.01233v2), Theorems 3.2, 3.3 and 4.2,
pp. 8, 11 and 14.
The authors identify the unique nearest and farthest projections as the matched projection
and its complement. The positive spectral description, also for the empty matrix, is proved
here. -/
public theorem matchedProjection_extrema (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q * Q = Q) :
    let E := matchedProjection Q
    E.IsHermitian ∧ E * E = E ∧ (1 - E).IsHermitian ∧ (1 - E) * (1 - E) = 1 - E ∧
      ∀ P : Matrix (Fin n) (Fin n) ℂ, P.IsHermitian → P * P = P →
        (‖E - Q‖ ≤ ‖P - Q‖ ∧ (‖P - Q‖ = ‖E - Q‖ ↔ P = E)) ∧
        (‖P - Q‖ ≤ ‖(1 - E) - Q‖ ∧ (‖P - Q‖ = ‖(1 - E) - Q‖ ↔ P = 1 - E)) := by
  have he := matched_proj Q
  have hf := proj_compl (matchedProjection Q) he
  exact ⟨he.1, he.2, hf.1, hf.2, fun P hP hPP ↦
    ⟨nearest Q P hQ ⟨hP, hPP⟩, farthest Q P hQ ⟨hP, hPP⟩⟩⟩

end Matrix.IdempotentApproximation
