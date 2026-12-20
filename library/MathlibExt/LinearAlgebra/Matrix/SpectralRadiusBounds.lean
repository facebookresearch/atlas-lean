/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetrizable
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Row-sum and weighted quadratic-form bounds on the spectral radius

The matrices `K` and `A` here are real square matrices indexed by a finite type. The spectral
radius `ρ(K)` of `K` is the spectral radius of the complexified matrix, the largest modulus of a
complex eigenvalue of `K`, taken in `[0, ∞]`.

* If `K` has nonnegative entries and the index type is nonempty, `ρ(K)` lies between the least
  and the largest row sum of `K` (`ofReal_inf'_rowSum_le_spectralRadius`,
  `spectralRadius_le_ofReal_sup'_rowSum`).
* If `K` has nonnegative entries, `ρ(K)` is at least each diagonal entry of `K`
  (`ofReal_diag_le_spectralRadius_of_nonneg`).
* If `A` is positively symmetrizable (`Matrix.IsPosSymmetrizable`: some weight vector `w` with
  positive entries has `w i * A i j = w j * A j i` for all `i` and `j`, so that `diag(w) A` is
  symmetric), every complex eigenvalue of `A` is real
  (`IsPosSymmetrizable.im_eq_zero_of_mem_spectrum`).
* Let the index type be nonempty, `w` a weight vector with positive entries, `d` and `u` real
  vectors, `c ≥ 0`, and `D` a real number with `|d i| ≤ D` for every `i`. Then the diagonal
  matrix `diag(d)` plus the matrix `c u (w ⊙ u)ᵀ` of rank at most one, whose `(i, j)` entry is
  `c u i w j u j`, has spectral radius at most `D + c ∑ i, w i u i²`
  (`spectralRadius_diagonal_add_smul_vecMulVec_le`).

The two lower bounds follow from the Collatz–Wielandt bound
`Matrix.le_spectralRadius_of_smul_le_mulVec`, applied to the all-ones vector and to a
coordinate vector. The other bounds take an eigenvector `x` for an eigenvalue `z`: a coordinate
of largest modulus gives the row-sum upper bound, and the weighted form
`∑ i, w i x̄ i (A x) i = z ∑ i, w i |x i|²` gives the last two. For a positively symmetrizable `A`,
with `w` its weights, this form equals its own complex conjugate, and for `diag(d) + c u (w ⊙ u)ᵀ`
it is `∑ i, w i d i |x i|² + c |∑ i, w i u i x i|²`, which the Cauchy–Schwarz inequality bounds.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013:
  Section 8.1 (row sums of nonnegative matrices) and Section 4.3 (Weyl's inequality, which gives
  the last bound for the symmetrized matrix `diag(w)^{1/2} A diag(w)^{-1/2}`).
-/

public section

open scoped ENNReal NNReal ComplexConjugate

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- An eigenvalue of a complex matrix has an eigenvector. -/
private theorem exists_eigenvector_of_mem_spectrum [DecidableEq ι] {M : Matrix ι ι ℂ} {z : ℂ}
    (hz : z ∈ spectrum ℂ M) : ∃ x : ι → ℂ, x ≠ 0 ∧ M *ᵥ x = z • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  exact ⟨x, hx.2, by simpa [Module.End.mem_eigenspace_iff] using hx.1⟩

/-- The spectral radius is at most `r ≥ 0` if every eigenvalue has modulus at most `r`. -/
private theorem spectralRadius_le_ofReal_of_forall [DecidableEq ι] {M : Matrix ι ι ℂ} {r : ℝ}
    (hr : 0 ≤ r)
    (h : ∀ z ∈ spectrum ℂ M, ‖z‖ ≤ r) : spectralRadius ℂ M ≤ ENNReal.ofReal r := by
  refine iSup₂_le fun z hz => ?_
  rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hz
  rcases hz with hz | rfl
  · have h1 : ‖z‖₊ ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]
      exact h z hz
    exact ENNReal.coe_le_coe.2 h1
  · simp

/-- The eigenvalue equation `A x = z x` of a real matrix, coordinate by coordinate. -/
private theorem sum_mul_eq_of_mulVec_eq {A : Matrix ι ι ℝ} {x : ι → ℂ} {z : ℂ}
    (hx : A.map (algebraMap ℝ ℂ) *ᵥ x = z • x) (i : ι) :
    ∑ j, (A i j : ℂ) * x j = z * x i := by
  simpa [mulVec, dotProduct] using congrFun hx i

/-- For weights `w` with positive entries, a nonzero complex vector `x` has a positive weighted
squared norm `∑ i, w i |x i|²`. -/
private theorem sum_weight_mul_norm_sq_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) {x : ι → ℂ}
    (hx : x ≠ 0) : 0 < ∑ i, w i * ‖x i‖ ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) ⟨i, Finset.mem_univ i, ?_⟩
  exact mul_pos (hw i) (pow_pos (norm_pos_iff.2 hi) 2)

/-- `|x|² = x̄ x` as complex numbers. -/
private theorem ofReal_norm_sq_eq (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = conj x * x := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The weighted form `∑ i, w i x̄ i (A x) i` of an eigenvector is the eigenvalue times
`∑ i, w i |x i|²`. -/
private theorem weightedForm_eq {A : Matrix ι ι ℝ} {w : ι → ℝ} {x : ι → ℂ} {z : ℂ}
    (hx : A.map (algebraMap ℝ ℂ) *ᵥ x = z • x) :
    ∑ i, ∑ j, ((w i * A i j : ℝ) : ℂ) * (conj (x i) * x j) =
      z * ((∑ i, w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sum_mul_eq_of_mulVec_eq hx i
  calc ∑ j, ((w i * A i j : ℝ) : ℂ) * (conj (x i) * x j)
      = (w i : ℂ) * conj (x i) * ∑ j, (A i j : ℂ) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
    _ = z * ((w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        rw [h, Complex.ofReal_mul, ofReal_norm_sq_eq]
        ring

-- **Least row sum.** Let `K` be a real matrix with nonnegative entries, indexed by a nonempty
-- finite type. Then its least row sum is at most its spectral radius.
theorem ofReal_inf'_rowSum_le_spectralRadius [Nonempty ι] {K : Matrix ι ι ℝ}
    (hK : ∀ i j, 0 ≤ K i j) :
    ENNReal.ofReal (Finset.univ.inf' Finset.univ_nonempty fun i => ∑ j, K i j) ≤
      spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_spectralRadius_of_smul_le_mulVec hK (z := fun _ => 1) (fun _ => zero_le_one)
    (fun h => one_ne_zero (congrFun h i₀))
    (Finset.le_inf' _ _ fun i _ => Finset.sum_nonneg fun j _ => hK i j) fun i => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, mulVec, dotProduct]
  exact Finset.inf'_le (fun i => ∑ j, K i j) (Finset.mem_univ i)

-- **Largest row sum.** Let `K` be a real matrix with nonnegative entries, indexed by a nonempty
-- finite type. Then its spectral radius is at most its largest row sum.
theorem spectralRadius_le_ofReal_sup'_rowSum [Nonempty ι] {K : Matrix ι ι ℝ}
    (hK : ∀ i j, 0 ≤ K i j) :
    spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) ≤
      ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty fun i => ∑ j, K i j) := by
  classical
  set m := Finset.univ.sup' Finset.univ_nonempty fun i => ∑ j, K i j with hm_def
  have hle : ∀ i, ∑ j, K i j ≤ m := fun i =>
    Finset.le_sup' (fun i => ∑ j, K i j) (Finset.mem_univ i)
  obtain ⟨i₁⟩ := ‹Nonempty ι›
  have hm : 0 ≤ m := (Finset.sum_nonneg fun j _ => hK i₁ j).trans (hle i₁)
  refine spectralRadius_le_ofReal_of_forall hm fun z hz => ?_
  obtain ⟨x, hx0, hx⟩ := exists_eigenvector_of_mem_spectrum hz
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => ‖x i‖
  have hxi₀ : 0 < ‖x i₀‖ := by
    by_contra h
    push Not at h
    exact hx0 (funext fun i => norm_le_zero_iff.1 ((hi₀ i).trans h))
  have h1 : z * x i₀ = ∑ j, (K i₀ j : ℂ) * x j := (sum_mul_eq_of_mulVec_eq hx i₀).symm
  have h2 : ‖z‖ * ‖x i₀‖ ≤ m * ‖x i₀‖ := by
    rw [← norm_mul, h1]
    calc ‖∑ j, (K i₀ j : ℂ) * x j‖ ≤ ∑ j, ‖(K i₀ j : ℂ) * x j‖ := norm_sum_le _ _
      _ = ∑ j, K i₀ j * ‖x j‖ := Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK i₀ j)]
      _ ≤ ∑ j, K i₀ j * ‖x i₀‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀ j) (hK i₀ j)
      _ = (∑ j, K i₀ j) * ‖x i₀‖ := by rw [Finset.sum_mul]
      _ ≤ m * ‖x i₀‖ := mul_le_mul_of_nonneg_right (hle i₀) (norm_nonneg _)
  exact le_of_mul_le_mul_right h2 hxi₀

-- **Diagonal entries.** Let `K` be a real matrix with nonnegative entries. Then each of its
-- diagonal entries is at most its spectral radius.
theorem ofReal_diag_le_spectralRadius_of_nonneg {K : Matrix ι ι ℝ} (hK : ∀ i j, 0 ≤ K i j)
    (i : ι) :
    ENNReal.ofReal (K i i) ≤ spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) := by
  classical
  refine le_spectralRadius_of_smul_le_mulVec hK (z := Pi.single i 1) (fun l => ?_)
    (fun h => by simpa using congrFun h i) (hK i i) fun l => ?_
  · by_cases h : l = i
    · subst h
      simp
    · simp [h]
  · by_cases h : l = i
    · subst h
      simp [mulVec, dotProduct, Pi.single_apply]
    · simp [h, mulVec, dotProduct, Pi.single_apply, hK l i]

-- **Real eigenvalues of a positively symmetrizable matrix.** Let the real matrix `A` be
-- positively symmetrizable: some weight vector `w` with positive entries has
-- `w i * A i j = w j * A j i` for all `i` and `j`. Then every complex eigenvalue of `A` is real.
theorem IsPosSymmetrizable.im_eq_zero_of_mem_spectrum [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsPosSymmetrizable) {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    z.im = 0 := by
  obtain ⟨w, hw, hsymm⟩ := isPosSymmetrizable_iff.1 hA
  have hA : ∀ i j, w i * A i j = w j * A j i := fun i j => by
    simpa only [diagonal_mul] using hsymm.apply j i
  obtain ⟨x, hx0, hx⟩ := exists_eigenvector_of_mem_spectrum hz
  set N : ℝ := ∑ i, w i * ‖x i‖ ^ 2
  have hN : 0 < N := sum_weight_mul_norm_sq_pos hw hx0
  set T : ℂ := ∑ i, ∑ j, ((w i * A i j : ℝ) : ℂ) * (conj (x i) * x j)
  have hT : T = z * N := weightedForm_eq hx
  have hTc : conj T = T := by
    simp only [T, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA j i]
    ring
  have hzN : conj z * (N : ℂ) = z * N := by
    rw [← hT, ← hTc, hT, map_mul, Complex.conj_ofReal]
  have hz' : conj z = z :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hN.ne') hzN
  exact Complex.conj_eq_iff_im.1 hz'

-- **Diagonal plus a weighted symmetric matrix of rank at most one.** Let the index type be
-- nonempty, `w` a weight vector with positive entries, `d` and `u` real vectors, `c ≥ 0`, and
-- `D` a real number with `|d i| ≤ D` for every `i`. Then `diag(d) + c u (w ⊙ u)ᵀ`, whose
-- `(i, j)` entry is `d i δ_ij + c u i w j u j`, has spectral radius at most
-- `D + c ∑ i, w i u i²`.
theorem spectralRadius_diagonal_add_smul_vecMulVec_le [DecidableEq ι] [Nonempty ι]
    {d u w : ι → ℝ} {c D : ℝ} (hw : ∀ i, 0 < w i) (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ D) :
    spectralRadius ℂ
        ((diagonal d + c • vecMulVec u fun i => w i * u i).map (algebraMap ℝ ℂ)) ≤
      ENNReal.ofReal (D + c * ∑ i, w i * u i ^ 2) := by
  obtain ⟨i₁⟩ := ‹Nonempty ι›
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd i₁)
  have hW : 0 ≤ ∑ i, w i * u i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  refine spectralRadius_le_ofReal_of_forall (add_nonneg hD (mul_nonneg hc hW)) fun z hz => ?_
  obtain ⟨x, hx0, hx⟩ := exists_eigenvector_of_mem_spectrum hz
  set A : Matrix ι ι ℝ := diagonal d + c • vecMulVec u fun i => w i * u i
  set N : ℝ := ∑ i, w i * ‖x i‖ ^ 2
  have hN : 0 < N := sum_weight_mul_norm_sq_pos hw hx0
  set s : ℂ := ∑ j, ((w j * u j : ℝ) : ℂ) * x j
  -- the weighted form splits into the diagonal part and `c |s|²`
  have hsplit : ∑ i, ∑ j, ((w i * A i j : ℝ) : ℂ) * (conj (x i) * x j) =
      ((∑ i, w i * d i * ‖x i‖ ^ 2 + c * ‖s‖ ^ 2 : ℝ) : ℂ) := by
    have hrow : ∀ i, ∑ j, ((w i * A i j : ℝ) : ℂ) * (conj (x i) * x j) =
        ((w i * d i * ‖x i‖ ^ 2 : ℝ) : ℂ) + (c : ℂ) * (((w i * u i : ℝ) : ℂ) * conj (x i)) * s := by
      intro i
      have hA : ∀ j, A i j = (if i = j then d i else 0) + c * (u i * (w j * u j)) := fun j => by
        simp [A, diagonal_apply, vecMulVec_apply]
      simp only [hA, mul_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
        simp only [↓reduceIte]
        push_cast
        rw [Complex.conj_mul']
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
    have hconj : ∑ i, ((w i * u i : ℝ) : ℂ) * conj (x i) = conj s := by
      simp only [s, map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hconj]
    push_cast
    rw [mul_assoc (c : ℂ), Complex.conj_mul']
  have hform : z * (N : ℂ) =
      ((∑ i, w i * d i * ‖x i‖ ^ 2 + c * ‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [← weightedForm_eq hx, hsplit]
  -- Cauchy–Schwarz: `|s|² ≤ (∑ w u²) N`
  have hs : ‖s‖ ^ 2 ≤ (∑ i, w i * u i ^ 2) * N := by
    have h1 : ‖s‖ ≤ ∑ j, w j * |u j| * ‖x j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hw j)]
    have h2 : (∑ j, w j * |u j| * ‖x j‖) ^ 2 ≤ (∑ j, w j * u j ^ 2) * N :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
        (fun j _ => le_of_eq (by rw [mul_pow, mul_pow, sq_abs]; ring))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hdiag : ∑ i, w i * d i * ‖x i‖ ^ 2 ≤ D * N := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hwx : 0 ≤ w i * ‖x i‖ ^ 2 := mul_nonneg (hw i).le (sq_nonneg _)
    calc w i * d i * ‖x i‖ ^ 2 = d i * (w i * ‖x i‖ ^ 2) := by ring
      _ ≤ |d i| * (w i * ‖x i‖ ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hwx
      _ ≤ D * (w i * ‖x i‖ ^ 2) := mul_le_mul_of_nonneg_right (hd i) hwx
  have hbound : ‖z‖ * N ≤ (D + c * ∑ i, w i * u i ^ 2) * N := by
    have hnorm : ‖z‖ * N = |∑ i, w i * d i * ‖x i‖ ^ 2 + c * ‖s‖ ^ 2| := by
      have := congrArg norm hform
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le, Complex.norm_real,
        Real.norm_eq_abs] at this
    rw [hnorm]
    have habs : |∑ i, w i * d i * ‖x i‖ ^ 2 + c * ‖s‖ ^ 2| ≤
        |∑ i, w i * d i * ‖x i‖ ^ 2| + c * ‖s‖ ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hc (sq_nonneg _))]
    have hdiag' : |∑ i, w i * d i * ‖x i‖ ^ 2| ≤ D * N := by
      refine abs_le.2 ⟨?_, hdiag⟩
      have : -(D * N) ≤ ∑ i, w i * d i * ‖x i‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hwx : 0 ≤ w i * ‖x i‖ ^ 2 := mul_nonneg (hw i).le (sq_nonneg _)
        have h1 : -D ≤ d i := (abs_le.1 (hd i)).1
        nlinarith
      exact this
    calc |∑ i, w i * d i * ‖x i‖ ^ 2 + c * ‖s‖ ^ 2|
        ≤ |∑ i, w i * d i * ‖x i‖ ^ 2| + c * ‖s‖ ^ 2 := habs
      _ ≤ D * N + c * ((∑ i, w i * u i ^ 2) * N) :=
          add_le_add hdiag' (mul_le_mul_of_nonneg_left hs hc)
      _ = (D + c * ∑ i, w i * u i ^ 2) * N := by ring
  exact le_of_mul_le_mul_right hbound hN

end Matrix
