/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Weakly chained diagonal dominance and Kron reduction of column Laplacians

A square matrix `A` is weakly diagonally dominant by columns when, in every column, the norm of
the diagonal entry is at least the sum of the norms of the other entries. It is *weakly chained*
when, moreover, from every column `k` a chain of columns `k = k₀, k₁, …, kₘ` with
`A kₗ₊₁ kₗ ≠ 0` leads to a strictly dominant column. Such a matrix is nonsingular: suppose for
contradiction there is a nonzero left null vector. At an entry of largest norm of that vector,
the column is not strictly dominant, and the largest norm passes to every row index of a nonzero
entry of that column, hence along a chain to a strictly dominant column, a contradiction.

For a real Z-matrix (nonpositive off-diagonal entries) with nonnegative column sums, Gershgorin's
circle theorem, applied to the transpose, places every complex eigenvalue in a closed disc that
lies in the closed right half-plane and has no point on the imaginary axis other than `0`. If the
matrix is nonsingular, every eigenvalue therefore has positive real part: it is a nonsingular
M-matrix.

A real Z-matrix `L` with zero column sums is a *column Laplacian*: reading `L b a < 0` as an
edge `a → b`, it is the Laplacian of a weighted directed graph, as in linear compartmental
models and reaction networks. Index it by a disjoint union `R ⊕ E`. When from every `e ∈ E` a
path of edges leads into `R`, the block `L_EE` is a nonsingular M-matrix, so `L_EE⁻¹ ≥ 0`
entrywise, and the Schur complement `L_RR - L_RE L_EE⁻¹ L_ER` (the Kron reduction of `L` onto
`R`) is again a column Laplacian.

## Main results

* `Matrix.det_ne_zero_of_sum_col_le_diag_of_reach`: a weakly chained diagonally dominant matrix
  (by columns) over a normed field has nonzero determinant.
* `Matrix.IsZMatrix.isNonsingularMMatrix_of_sum_col_nonneg`: a real Z-matrix with nonnegative
  column sums and nonzero determinant is a nonsingular M-matrix.
* `Matrix.IsZMatrix.isNonsingularMMatrix_of_reach`: a real Z-matrix with nonnegative column
  sums, from every index of which a chain of negative entries leads to a column with positive
  sum, is a nonsingular M-matrix.
* `Matrix.kronReduction_of_reach`: Kron reduction of a column Laplacian over `R ⊕ E`, when every
  index of `E` reaches `R`.
-/

@[expose] public section

open Finset Relation

namespace Matrix

section Chained

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Weakly chained diagonally dominant matrices are nonsingular (column form).** Let $A$ be a
square matrix over a normed field, with rows and columns indexed by a finite type $\iota$.
Suppose that every column is weakly diagonally dominant,
$\sum_{i \ne k} \lVert A_{ik} \rVert \le \lVert A_{kk} \rVert$ for every $k \in \iota$, and that
from every $k \in \iota$ a chain $k = k_0, k_1, \dots, k_m = j$ ($m \ge 0$) with
$A_{k_{l+1} k_l} \ne 0$ for every $l < m$ leads to a strictly dominant column $j$, one with
$\sum_{i \ne j} \lVert A_{ij} \rVert < \lVert A_{jj} \rVert$. Then $\det A \ne 0$.

Source: derived here. -/
theorem det_ne_zero_of_sum_col_le_diag_of_reach {K : Type*} [NormedField K] {A : Matrix ι ι K}
    (hdom : ∀ k, ∑ i ∈ univ.erase k, ‖A i k‖ ≤ ‖A k k‖)
    (hreach : ∀ k, ∃ j, ReflTransGen (fun a b => A b a ≠ 0) k j ∧
      ∑ i ∈ univ.erase j, ‖A i j‖ < ‖A j j‖) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.2 hdet
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv0
  obtain ⟨k₀, -, hk₀⟩ := exists_max_image univ (fun i => ‖v i‖) ⟨i₀, mem_univ _⟩
  have hMpos : 0 < ‖v k₀‖ := (norm_pos_iff.2 hi₀).trans_le (hk₀ i₀ (mem_univ _))
  -- At an entry of largest norm, the column is not strictly dominant, and every nonzero entry of
  -- the column leads to an entry of largest norm.
  have key : ∀ k, ‖v k‖ = ‖v k₀‖ →
      ¬∑ i ∈ univ.erase k, ‖A i k‖ < ‖A k k‖ ∧ ∀ i, A i k ≠ 0 → ‖v i‖ = ‖v k₀‖ := by
    intro k hk
    have hsum : v k * A k k = -∑ i ∈ univ.erase k, v i * A i k := by
      have h := congrFun hv k
      simp only [vecMul, dotProduct, Pi.zero_apply] at h
      rw [← add_sum_erase _ _ (mem_univ k)] at h
      linear_combination h
    have h1 : ‖v k₀‖ * ‖A k k‖ ≤ ∑ i ∈ univ.erase k, ‖v i‖ * ‖A i k‖ := by
      rw [← hk, ← norm_mul, hsum, norm_neg]
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => norm_mul _ _)
    have h2 : ∀ i ∈ univ.erase k, 0 ≤ (‖v k₀‖ - ‖v i‖) * ‖A i k‖ := fun i _ =>
      mul_nonneg (sub_nonneg.2 (hk₀ i (mem_univ _))) (norm_nonneg _)
    have h3 : ∑ i ∈ univ.erase k, (‖v k₀‖ - ‖v i‖) * ‖A i k‖ =
        ‖v k₀‖ * ∑ i ∈ univ.erase k, ‖A i k‖ - ∑ i ∈ univ.erase k, ‖v i‖ * ‖A i k‖ := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h4 : 0 ≤ ‖v k₀‖ * (‖A k k‖ - ∑ i ∈ univ.erase k, ‖A i k‖) :=
      mul_nonneg hMpos.le (sub_nonneg.2 (hdom k))
    have h5 := sum_nonneg h2
    refine ⟨fun hlt => ?_, fun i hi => ?_⟩
    · have := mul_pos hMpos (sub_pos.2 hlt)
      nlinarith
    · by_cases hik : i = k
      · rw [hik, hk]
      · have hzero : ∑ i ∈ univ.erase k, (‖v k₀‖ - ‖v i‖) * ‖A i k‖ = 0 := by nlinarith
        have hi0 := (sum_eq_zero_iff_of_nonneg h2).1 hzero i (mem_erase.2 ⟨hik, mem_univ _⟩)
        rcases mul_eq_zero.1 hi0 with h | h
        · linarith
        · exact absurd (norm_eq_zero.1 h) hi
  obtain ⟨j, hpath, hstrict⟩ := hreach k₀
  have hj : ‖v j‖ = ‖v k₀‖ := by
    clear hstrict
    induction hpath with
    | refl => rfl
    | tail _ hbc ih => exact (key _ ih).2 _ hbc
  exact (key j hj).1 hstrict

/-- In a Z-matrix, the off-diagonal absolute values of a column add up to the diagonal entry
minus the column sum. -/
private theorem sum_erase_abs_of_isZMatrix {A : Matrix ι ι ℝ} (hA : A.IsZMatrix) (k : ι) :
    ∑ i ∈ univ.erase k, |A i k| = A k k - ∑ i, A i k := by
  rw [← add_sum_erase _ _ (mem_univ k), sub_add_cancel_left, ← sum_neg_distrib]
  exact sum_congr rfl fun i hi => abs_of_nonpos (hA i k (mem_erase.1 hi).1)

omit [DecidableEq ι] in
/-- A Z-matrix column with nonnegative sum has a nonnegative diagonal entry. -/
private theorem diag_nonneg_of_isZMatrix {A : Matrix ι ι ℝ} (hA : A.IsZMatrix) {k : ι}
    (hk : 0 ≤ ∑ i, A i k) : 0 ≤ A k k := by
  classical
  have h := sum_erase_abs_of_isZMatrix hA k
  have : 0 ≤ ∑ i ∈ univ.erase k, |A i k| := sum_nonneg fun _ _ => abs_nonneg _
  linarith

/-- **A nonsingular Z-matrix with nonnegative column sums is a nonsingular M-matrix.** Let $A$ be
a real square matrix indexed by a finite type, with nonpositive off-diagonal entries
($A_{ij} \le 0$ for $i \ne j$), nonnegative column sums ($\sum_i A_{ij} \ge 0$ for every $j$)
and $\det A \ne 0$. Then $A$ is a nonsingular M-matrix: every complex eigenvalue of $A$ has
positive real part.

Source: derived here. -/
theorem IsZMatrix.isNonsingularMMatrix_of_sum_col_nonneg {A : Matrix ι ι ℝ} (hA : A.IsZMatrix)
    (hcol : ∀ j, 0 ≤ ∑ i, A i j) (hdet : A.det ≠ 0) : A.IsNonsingularMMatrix := by
  refine ⟨hA, fun μ hμ => ?_⟩
  have hμ' : μ ∈ spectrum ℂ ((-A)ᵀ.map (algebraMap ℝ ℂ)) := by
    rwa [transpose_map, spectrum_transpose]
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ'
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ'
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  have hrad : ∑ j ∈ univ.erase k, ‖((-A)ᵀ.map (algebraMap ℝ ℂ)) k j‖ = A k k - ∑ i, A i k := by
    rw [← sum_erase_abs_of_isZMatrix hA k]
    exact sum_congr rfl fun j _ => by simp [Complex.norm_real]
  have hcenter : ((-A)ᵀ.map (algebraMap ℝ ℂ)) k k = -(A k k : ℂ) := by simp
  rw [hrad, hcenter, sub_neg_eq_add] at hk
  have ha : 0 ≤ A k k := diag_nonneg_of_isZMatrix hA (hcol k)
  have hk' : ‖μ + (A k k : ℂ)‖ ^ 2 ≤ A k k ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hk.trans (by linarith [hcol k])) 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hk'
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    add_zero] at hk'
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [spectrum.zero_mem_iff] at hμ
    refine hμ ?_
    rw [← RingHom.mapMatrix_apply]
    exact (((isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hdet)).neg).map _
  by_contra hre
  push Not at hre
  have hre0 : μ.re = 0 := by nlinarith
  have him0 : μ.im = 0 := by nlinarith
  exact hμ0 (Complex.ext hre0 him0)

/-- **Weakly chained Z-matrices with nonnegative column sums are nonsingular M-matrices.** Let
$A$ be a real square matrix indexed by a finite type $\iota$, with nonpositive off-diagonal
entries ($A_{ij} \le 0$ for $i \ne j$) and nonnegative column sums ($\sum_i A_{ij} \ge 0$ for
every $j$). Suppose that from every $k \in \iota$ a chain $k = k_0, k_1, \dots, k_m = j$
($m \ge 0$) with $A_{k_{l+1} k_l} < 0$ for every $l < m$ leads to an index $j$ with positive
column sum $\sum_i A_{ij} > 0$. Then $A$ is a nonsingular M-matrix: every complex eigenvalue of
$A$ has positive real part.

Source: derived here. -/
theorem IsZMatrix.isNonsingularMMatrix_of_reach {A : Matrix ι ι ℝ} (hA : A.IsZMatrix)
    (hcol : ∀ j, 0 ≤ ∑ i, A i j)
    (hreach : ∀ k, ∃ j, ReflTransGen (fun a b => A b a < 0) k j ∧ 0 < ∑ i, A i j) :
    A.IsNonsingularMMatrix := by
  have hdiag : ∀ k, ‖A k k‖ = A k k := fun k =>
    Real.norm_of_nonneg (diag_nonneg_of_isZMatrix hA (hcol k))
  have hrad : ∀ k, ∑ i ∈ univ.erase k, ‖A i k‖ = A k k - ∑ i, A i k := fun k => by
    simp only [Real.norm_eq_abs]
    exact sum_erase_abs_of_isZMatrix hA k
  refine hA.isNonsingularMMatrix_of_sum_col_nonneg hcol
    (det_ne_zero_of_sum_col_le_diag_of_reach (fun k => ?_) (fun k => ?_))
  · rw [hrad, hdiag]
    linarith [hcol k]
  · obtain ⟨j, hj, hpos⟩ := hreach k
    refine ⟨j, ReflTransGen.mono (fun a b (h : A b a < 0) => h.ne) k j hj, ?_⟩
    rw [hrad, hdiag]
    linarith

end Chained

section Kron

variable {R E : Type*}

/-- A path of edges `a → b` (with `L b a < 0`) from an index of `E` into `R` first leaves `E`
along an edge from some `e' ∈ E` into `R`, after a path of such edges inside `E`. -/
private theorem exists_reach_toBlocks₂₂ {L : Matrix (R ⊕ E) (R ⊕ E) ℝ} {a : R ⊕ E} {r : R}
    (h : ReflTransGen (fun a b => L b a < 0) a (Sum.inl r)) (e : E) (ha : a = Sum.inr e) :
    ∃ e', ReflTransGen (fun a b => L.toBlocks₂₂ b a < 0) e e' ∧
      ∃ r', L (Sum.inl r') (Sum.inr e') < 0 := by
  induction h using ReflTransGen.head_induction_on generalizing e with
  | refl => exact absurd ha Sum.inl_ne_inr
  | @head a c hac hcr ih =>
    subst ha
    rcases c with r' | e'
    · exact ⟨e, ReflTransGen.refl, r', hac⟩
    · obtain ⟨e'', h1, h2⟩ := ih e' rfl
      exact ⟨e'', ReflTransGen.head (r := fun a b => L.toBlocks₂₂ b a < 0) hac h1, h2⟩

variable [Fintype R] [Fintype E] [DecidableEq E]

/-- **Kron reduction of a column Laplacian.** Let $R$ and $E$ be finite types and let $L$ be a
real square matrix indexed by their disjoint union $R \sqcup E$, with nonpositive off-diagonal
entries ($L_{ij} \le 0$ for $i \ne j$) and zero column sums ($\sum_i L_{ij} = 0$ for every $j$).
Read $L_{ba} < 0$ as an edge $a \to b$, and suppose that from every $e \in E$ a directed path of
such edges leads to some element of $R$. Write $L_{RR}$, $L_{RE}$, $L_{ER}$ and $L_{EE}$ for the
blocks of $L$, the first index naming the rows and the second the columns. Then $L_{EE}$ is a
nonsingular M-matrix (a Z-matrix all of whose complex eigenvalues have positive real part), and
the Schur complement
$\hat L = L_{RR} - L_{RE} L_{EE}^{-1} L_{ER}$ has nonnegative diagonal entries, nonpositive
off-diagonal entries and zero column sums.

Source: derived here. -/
theorem kronReduction_of_reach {L : Matrix (R ⊕ E) (R ⊕ E) ℝ} (hoff : L.IsZMatrix)
    (hcol : ∀ j, ∑ i, L i j = 0)
    (hescape : ∀ e : E, ∃ r : R, ReflTransGen (fun a b => L b a < 0) (Sum.inr e) (Sum.inl r)) :
    let Lhat : Matrix R R ℝ := L.toBlocks₁₁ - L.toBlocks₁₂ * L.toBlocks₂₂⁻¹ * L.toBlocks₂₁
    L.toBlocks₂₂.IsNonsingularMMatrix ∧ (∀ i, 0 ≤ Lhat i i) ∧ Lhat.IsZMatrix ∧
      ∀ j, ∑ i, Lhat i j = 0 := by
  intro Lhat
  have hcolE : ∀ e, ∑ e', L.toBlocks₂₂ e' e = -∑ r, L (Sum.inl r) (Sum.inr e) := by
    intro e
    have h := hcol (Sum.inr e)
    rw [Fintype.sum_sum_type] at h
    simp only [toBlocks₂₂, of_apply]
    linarith
  have hZE : L.toBlocks₂₂.IsZMatrix := fun e e' h => hoff _ _ (by simpa using h)
  have hM : L.toBlocks₂₂.IsNonsingularMMatrix := by
    refine hZE.isNonsingularMMatrix_of_reach (fun e => ?_) (fun e => ?_)
    · rw [hcolE]
      exact neg_nonneg.2 (sum_nonpos fun r _ => hoff _ _ Sum.inl_ne_inr)
    · obtain ⟨r, hr⟩ := hescape e
      obtain ⟨e', hp, r', hr'⟩ := exists_reach_toBlocks₂₂ hr e rfl
      refine ⟨e', hp, ?_⟩
      rw [hcolE, ← sum_neg_distrib]
      exact sum_pos' (fun r _ => neg_nonneg.2 (hoff _ _ Sum.inl_ne_inr))
        ⟨r', mem_univ _, neg_pos.2 hr'⟩
  have hinv := hM.inv_nonneg
  have hdet : IsUnit L.toBlocks₂₂.det := (isUnit_iff_isUnit_det _).1 hM.isUnit
  have hZ : Lhat.IsZMatrix := by
    intro i j hij
    have h1 : L.toBlocks₁₁ i j ≤ 0 := hoff _ _ (by simpa using hij)
    have h2 : 0 ≤ (L.toBlocks₁₂ * L.toBlocks₂₂⁻¹ * L.toBlocks₂₁) i j := by
      simp only [Matrix.mul_apply]
      refine sum_nonneg fun e' _ => mul_nonneg_of_nonpos_of_nonpos ?_ (hoff _ _ Sum.inr_ne_inl)
      exact sum_nonpos fun e _ =>
        mul_nonpos_of_nonpos_of_nonneg (hoff _ _ Sum.inl_ne_inr) (hinv _ _)
    simp only [Lhat, Matrix.sub_apply]
    linarith
  have hcolhat : ∀ j, ∑ i, Lhat i j = 0 := by
    have h11 : (fun _ => (1 : ℝ)) ᵥ* L.toBlocks₁₁ = -((fun _ => (1 : ℝ)) ᵥ* L.toBlocks₂₁) := by
      funext j
      have h := hcol (Sum.inl j)
      rw [Fintype.sum_sum_type] at h
      simp only [vecMul, dotProduct, one_mul, Pi.neg_apply, toBlocks₁₁, toBlocks₂₁, of_apply]
      linarith
    have h12 : (fun _ => (1 : ℝ)) ᵥ* L.toBlocks₁₂ = -((fun _ => (1 : ℝ)) ᵥ* L.toBlocks₂₂) := by
      funext e
      have h := hcol (Sum.inr e)
      rw [Fintype.sum_sum_type] at h
      simp only [vecMul, dotProduct, one_mul, Pi.neg_apply, toBlocks₁₂, toBlocks₂₂, of_apply]
      linarith
    have key : (fun _ => (1 : ℝ)) ᵥ* Lhat = 0 := by
      simp only [Lhat, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, h12, h11, Matrix.neg_vecMul,
        Matrix.vecMul_vecMul _ _ L.toBlocks₂₂⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
        sub_self]
    intro j
    simpa [Matrix.vecMul, dotProduct] using congrFun key j
  refine ⟨hM, fun i => diag_nonneg_of_isZMatrix hZ (hcolhat i).symm.le, hZ, hcolhat⟩

end Kron

end Matrix
