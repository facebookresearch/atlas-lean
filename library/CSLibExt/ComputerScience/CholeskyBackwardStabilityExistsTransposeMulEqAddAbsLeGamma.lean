/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.CholeskyBackwardError
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius

/-!
# Backward stability of floating-point Cholesky factorization

Let `A` be a real symmetric positive definite `n × n` matrix and let `R` be the factor that Cholesky
factorization of `A` computes, with every pivot positive, in the binary floating-point model of
`Cslib.Algorithms.Lean.FloatingPoint` (`p`-bit significands, unbounded exponent, round to nearest
with ties to even, unit roundoff `u = 2^(-p)`), as
`Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError.IsFlCholesky` describes it. If
`(n + 1) u < 1/2`, then `Rᵀ R` is a symmetric perturbation of `A`, and the perturbation is small
entrywise, relative to `|Rᵀ| |R|`, and in the Euclidean operator norm, relative to the trace and to
the norm of `A`.

## Main results

`Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError.exists_transpose_mul_eq_add_abs_le_gamma`
is the componentwise and normwise backward error bound, with the bounds on the columns of `R` and on
the Frobenius norm of `|Rᵀ| |R|`.

## Proof outline

* On and above the diagonal, entry `(i, j)` of `Rᵀ R - A` is the error of the recurrence that
  computes `R i j`: the error of the floating-point `A i j - ∑_{k<i} R k i * R k j`
  (`Cslib.Algorithms.Lean.FloatingPoint.LUBackwardError.abs_subDotFl_add_sum_sub_le`), and then one
  rounding for a quotient, or one rounding of a square root, which counts twice since `R i i` is
  squared. This gives the constant `γ_{i+1}` above the diagonal and `γ_{i+2}` on it, for `i`
  counted from `0`, and both are at most `γ_{n+1}`. Below the diagonal the bound follows by
  symmetry.
* The diagonal entries of the entrywise bound give the bound on the columns of `R`. Summed over the
  columns, it bounds the square of the Frobenius norm of `R`, and so the Frobenius norm of
  `|Rᵀ| |R|`, by `tr A / (1 - γ_{n+1})`.
* The operator norm is at most the Frobenius norm, and each diagonal entry of `A` is at most the
  operator norm of `A`.

## References

* [N. J. Higham, *Analysis of the Cholesky decomposition of a semi-definite matrix*
  (Lemma 3.1 and (3.5)–(3.6), pp. 8–9)][higham1990cholesky]
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError

open Matrix Cslib.Algorithms.Lean.FloatingPoint.DotProductError
open Finset Cslib.Algorithms.Lean.FloatingPoint.LUBackwardError
open Matrix.EckartYoungFrobenius (frobSq frobSq_eq_norm_sq)

/-- If `(n + 1) u < 1/2` for `u = 2^(-p)`, then `m u < 1` for every `m ≤ n + 1`. -/
private theorem natCast_mul_lt_one {n p m : ℕ} (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2)
    (hm : m ≤ n + 1) : (m : ℝ) * 2 ^ (-(p : ℤ)) < 1 := by
  have h0 : (0 : ℝ) < 2 ^ (-(p : ℤ)) := two_zpow_pos _
  have hm' : (m : ℝ) ≤ n + 1 := by exact_mod_cast hm
  nlinarith

/-- If `(n + 1) u < 1/2` for `u = 2^(-p)`, then `0 < γ_{n+1} < 1`. -/
private theorem gamma_pos_and_lt_one {n p : ℕ} (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2) :
    0 < (gamma p (n + 1) : ℝ) ∧ (gamma p (n + 1) : ℝ) < 1 := by
  have h0 : (0 : ℝ) < 2 ^ (-(p : ℤ)) := two_zpow_pos _
  have hd : 0 < 1 - ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) := by linarith
  unfold gamma
  push_cast
  exact ⟨by positivity, by rw [div_lt_one hd]; linarith⟩

/-- **Square of a rounded square root.** If `u < 1` for `u = 2^(-p)`, `s ≥ 0` and `r = fl(√s)`, then
`|r² - s| ≤ ((1 + γ₁)² - 1) |r|²`. -/
private theorem abs_fl_sqrt_mul_self_sub_le {p : ℕ} (hu : (2 : ℝ) ^ (-(p : ℤ)) < 1) {s : ℝ}
    (hs : 0 ≤ s) :
    |fl p √s * fl p √s - s| ≤
      ((1 + gamma p 1) * (1 + gamma p 1) - 1) * (|fl p √s| * |fl p √s|) := by
  have h := abs_fl_sub_le_gamma_one_mul hu √s
  set r := fl p √s
  have hγ : 0 ≤ (gamma p 1 : ℝ) := gamma_nonneg (by simpa using hu)
  have hsum : |r + √s| ≤ (2 + gamma p 1) * |r| := by
    calc |r + √s| = |2 * r - (r - √s)| := by ring_nf
      _ ≤ |2 * r| + |r - √s| := abs_sub _ _
      _ ≤ 2 * |r| + gamma p 1 * |r| := by rw [abs_mul, abs_two]; gcongr
      _ = _ := by ring
  calc |r * r - s| = |r - √s| * |r + √s| := by
        rw [← abs_mul]
        congr 1
        linear_combination Real.mul_self_sqrt hs
    _ ≤ gamma p 1 * |r| * ((2 + gamma p 1) * |r|) := by gcongr
    _ = _ := by ring

/-- **One entry of the factorization.** Let `s` be the floating-point value of `c - ∑_{l<m} aₗ bₗ`
that `subDotFl` computes, let `|t - s| ≤ γₖ |t|`, and let `(m + k) u < 1` for `u = 2^(-p)`. Then
`|∑_{l<m} aₗ bₗ + t - c| ≤ γ_{m+k} (∑_{l<m} |aₗ bₗ| + |t|)`. -/
private theorem abs_add_sum_sub_le_of_abs_sub_le {p m k : ℕ} {t c : ℝ} {a b : ℕ → ℝ}
    (hk : ((m + k : ℕ) : ℝ) * 2 ^ (-(p : ℤ)) < 1)
    (ht : |t - subDotFl p c a b m| ≤ gamma p k * |t|) :
    |∑ l ∈ range m, a l * b l + t - c| ≤
      gamma p (m + k) * (∑ l ∈ range m, |a l * b l| + |t|) := by
  have hu : (0 : ℝ) < 2 ^ (-(p : ℤ)) := two_zpow_pos _
  have hm : (m : ℝ) * 2 ^ (-(p : ℤ)) < 1 := by
    have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
    nlinarith
  have key := abs_subDotFl_add_sum_sub_le c a b m hm
  have hprod := one_add_gamma_mul_le (K := ℝ) (p := p) hk
  have hmono := gamma_mono (K := ℝ) (p := p) (Nat.le_add_right m k) hk
  have hγ : 0 ≤ (gamma p m : ℝ) := gamma_nonneg hm
  set s := subDotFl p c a b m
  set P := ∑ l ∈ range m, |a l * b l|
  set S := ∑ l ∈ range m, a l * b l
  have hP : 0 ≤ P := sum_nonneg fun _ _ => abs_nonneg _
  have hs : |s| ≤ (1 + gamma p k) * |t| := by
    have := abs_sub_abs_le_abs_sub s t
    rw [abs_sub_comm] at this
    linarith
  calc |S + t - c| = |(s + S - c) + (t - s)| := by ring_nf
    _ ≤ |s + S - c| + |t - s| := abs_add_le _ _
    _ ≤ gamma p m * (P + (1 + gamma p k) * |t|) + gamma p k * |t| := by
        gcongr
        exact key.trans (by gcongr)
    _ = gamma p m * P + ((1 + gamma p m) * (1 + gamma p k) - 1) * |t| := by ring
    _ ≤ gamma p (m + k) * P + gamma p (m + k) * |t| := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Entries of `Rᵀ R` and `|Rᵀ| |R|`.** If `R` is upper triangular, then the sums over all rows
`k` that give the entries `(i, j)` stop at `k = i`. -/
private theorem transpose_mul_apply_eq_sum_range {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (i j : Fin n) :
    (Rᵀ * R) i j = ∑ k ∈ range i, colSeq R i k * colSeq R j k + R i i * R i j ∧
      (Rᵀ.map abs * R.map abs) i j =
        ∑ k ∈ range i, |colSeq R i k * colSeq R j k| + |R i i * R i j| := by
  have hz (k : Fin n) (hk : (i : ℕ) < k) : R k i = 0 := hR hk
  have hlt (k : ℕ) (hk : k ∈ range (i : ℕ)) : k < n := (mem_range.1 hk).trans i.isLt
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  constructor
  · rw [sum_fin_eq_sum_range_add i.isLt _ fun k hk => by rw [hz k hk, zero_mul]]
    congr 1
    exact sum_congr rfl fun k hk => by simp [colSeq, hlt k hk]
  · rw [sum_fin_eq_sum_range_add i.isLt _ fun k hk => by rw [hz k hk, abs_zero, zero_mul]]
    congr 1
    · exact sum_congr rfl fun k hk => by simp [colSeq, hlt k hk, abs_mul]
    · rw [abs_mul]

/-- **Componentwise backward error.** If `A` is symmetric, `(n + 1) u < 1/2` for `u = 2^(-p)`, and
`R` is the factor that floating-point Cholesky factorization computes from `A` with every pivot
positive, then `|Rᵀ R - A| ≤ γ_{n+1} |Rᵀ| |R|` entrywise. -/
private theorem abs_transpose_mul_sub_apply_le {n p : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2) (hR : IsFlCholesky p A R)
    (i j : Fin n) :
    |(Rᵀ * R - A) i j| ≤ gamma p (n + 1) * (Rᵀ.map abs * R.map abs) i j := by
  wlog hij : i ≤ j generalizing i j
  · have h := this j i (le_of_not_ge hij)
    have h1 : (Rᵀ * R - A)ᵀ = Rᵀ * R - A := by
      rw [transpose_sub, transpose_mul, transpose_transpose, hA.eq]
    have h2 : (Rᵀ.map abs * R.map abs)ᵀ = Rᵀ.map abs * R.map abs := by
      rw [transpose_mul, transpose_map, transpose_transpose]
    rwa [← Matrix.transpose_apply (Rᵀ * R - A), h1,
      ← Matrix.transpose_apply (Rᵀ.map abs * R.map abs), h2] at h
  have hu1 : (2 : ℝ) ^ (-(p : ℤ)) < 1 := by
    simpa using natCast_mul_lt_one (m := 1) hu (by omega)
  have hγ1 : 0 ≤ (gamma p 1 : ℝ) := gamma_nonneg (by simpa using hu1)
  obtain ⟨hsum, habs⟩ := transpose_mul_apply_eq_sum_range hR.isUpperTriangular i j
  rw [Matrix.sub_apply, hsum, habs]
  have hP : 0 ≤ ∑ k ∈ range (i : ℕ), |colSeq R i k * colSeq R j k| + |R i i * R i j| :=
    add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  rcases hij.eq_or_lt with rfl | hlt
  · have hi : (i : ℕ) + 2 ≤ n + 1 := by omega
    have h2 : ((1 + 1 : ℕ) : ℝ) * 2 ^ (-(p : ℤ)) < 1 := natCast_mul_lt_one hu (by omega)
    refine (abs_add_sum_sub_le_of_abs_sub_le (natCast_mul_lt_one hu hi) ?_).trans
      (mul_le_mul_of_nonneg_right (gamma_mono hi (natCast_mul_lt_one hu le_rfl)) hP)
    have h := abs_fl_sqrt_mul_self_sub_le hu1 (hR.pivot_pos i).le
    rw [← hR.diag_eq i, ← abs_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith [one_add_gamma_mul_le (K := ℝ) (p := p) h2]
  · have hi : (i : ℕ) + 1 ≤ n + 1 := by omega
    refine (abs_add_sum_sub_le_of_abs_sub_le (natCast_mul_lt_one hu hi) ?_).trans
      (mul_le_mul_of_nonneg_right (gamma_mono hi (natCast_mul_lt_one hu le_rfl)) hP)
    have hii : R i i ≠ 0 := by
      have hs := Real.sqrt_pos.2 (hR.pivot_pos i)
      have h := abs_fl_sub_le (p := p) √(subDotFl p (A i i) (colSeq R i) (colSeq R i) i)
      rw [← hR.diag_eq i, abs_of_pos hs] at h
      intro h0
      rw [h0, zero_sub, abs_neg, abs_of_pos hs] at h
      nlinarith
    have h := abs_fl_sub_le_gamma_one_mul hu1
      (subDotFl p (A i j) (colSeq R i) (colSeq R j) i / R i i)
    rw [← hR.apply_eq_of_lt i j hlt] at h
    calc |R i i * R i j - subDotFl p (A i j) (colSeq R i) (colSeq R j) i|
        = |R i i| * |R i j - subDotFl p (A i j) (colSeq R i) (colSeq R j) i / R i i| := by
          rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hii]
      _ ≤ |R i i| * (gamma p 1 * |R i j|) := by gcongr
      _ = _ := by rw [abs_mul]; ring

open scoped Matrix.Norms.Frobenius in
/-- The operator norm of a real `n × n` matrix acting on Euclidean space is at most its Frobenius
norm. -/
private theorem norm_toEuclideanCLM_le_frobenius_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h := frobenius_norm_mul M (replicateCol Unit x.ofLp)
  rwa [← replicateCol_mulVec, frobenius_norm_replicateCol, frobenius_norm_replicateCol] at h

/-- The trace of a real `n × n` matrix is at most `n` times its operator norm on Euclidean space. -/
private theorem trace_le_mul_norm_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ≤ n * ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by
  calc A.trace ≤ ∑ _i : Fin n, ‖toEuclideanCLM (𝕜 := ℝ) A‖ := sum_le_sum fun i _ => ?_
    _ = _ := by simp
  have h := inner_toEuclideanCLM A (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  have h' := (real_inner_le_norm (EuclideanSpace.single i (1 : ℝ))
    (toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single i 1))).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  rw [h] at h'
  simpa using h'

open scoped Matrix.Norms.Frobenius in
/-- **Backward stability of floating-point Cholesky factorization.** Let $n$ and $p$ be natural
numbers, let $u = 2^{-p}$, suppose that $(n + 1) u < 1/2$, and let
$\gamma_{n+1} = (n + 1) u / (1 - (n + 1) u)$. Let $\mathrm{fl}$ round each real number to nearest,
ties to even, to a binary floating-point number with a $p$-bit significand and unbounded exponent.
Let $A = (a_{ij})$ be a real symmetric positive definite $n \times n$ matrix, and let
$\hat R = (\hat r_{ij})$ be a real $n \times n$ matrix that Cholesky factorization computes from
$A$ in this arithmetic without taking the square root of a nonpositive pivot. That is, with
indices $1, \dots, n$ and, for $i \le j$, with $s_{ij}$ the number obtained from $a_{ij}$ by
subtracting the rounded products $\mathrm{fl}(\hat r_{ki} \hat r_{kj})$ for $k = 1, \dots, i - 1$,
one at a time in increasing order of $k$, rounding with $\mathrm{fl}$ after each subtraction:
$\hat r_{ij} = 0$ for $i > j$, and for every $j$, $s_{jj} > 0$,
$\hat r_{jj} = \mathrm{fl}(\sqrt{s_{jj}})$ and $\hat r_{ij} = \mathrm{fl}(s_{ij} / \hat r_{ii})$
for $i < j$. For a real matrix $M$, let $M^{\mathsf T}$ be its transpose and $|M|$ the matrix of
the absolute values of its entries, compared entrywise; let $\operatorname{tr}(A)$ be the trace of
$A$, $\|M\|_2$ the operator norm of $M$ acting on Euclidean space and $\|M\|_F$ its Frobenius
norm.

Then $0 < \gamma_{n+1} < 1$, and there is a real $n \times n$ matrix $\Delta A$ with
$\Delta A^{\mathsf T} = \Delta A$ such that all of the following hold:
$\hat R^{\mathsf T} \hat R = A + \Delta A$;
$|\Delta A| \le \gamma_{n+1} |\hat R^{\mathsf T}| |\hat R|$;
$\sum_{k=1}^{n} \hat r_{ki}^2 \le a_{ii} / (1 - \gamma_{n+1})$ for every $i$;
$\| |\hat R^{\mathsf T}| |\hat R| \|_F \le (1 - \gamma_{n+1})^{-1} \operatorname{tr}(A)
\le n (1 - \gamma_{n+1})^{-1} \|A\|_2$; and
$\|\Delta A\|_2 \le \gamma_{n+1} (1 - \gamma_{n+1})^{-1} \operatorname{tr}(A)
\le n \gamma_{n+1} (1 - \gamma_{n+1})^{-1} \|A\|_2$.

Source: [N. J. Higham, *Analysis of the Cholesky decomposition of a semi-definite matrix*
(Lemma 3.1 and (3.5)–(3.6), pp. 8–9)][higham1990cholesky] gives, for each completed stage, the
entrywise relations between $\hat R^{\mathsf T} \hat R$ and $A$ and the entrywise bound, in the
standard model of rounding, for a symmetric matrix whose entries are floating-point numbers. The
source does not prove the bounds on the columns, the Frobenius norm, the trace and the 2-norm, or
the case of a matrix with other real entries. -/
public theorem exists_transpose_mul_eq_add_abs_le_gamma {n p : ℕ}
    {A R : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hu : ((n : ℝ) + 1) * 2 ^ (-(p : ℤ)) < 1 / 2) (hR : IsFlCholesky p A R) :
    let γ : ℝ := gamma p (n + 1)
    0 < γ ∧ γ < 1 ∧
    ∃ ΔA : Matrix (Fin n) (Fin n) ℝ, ΔA.IsSymm ∧ Rᵀ * R = A + ΔA ∧
      (∀ i j, |ΔA i j| ≤ γ * (Rᵀ.map abs * R.map abs) i j) ∧
      (∀ i, ∑ k, R k i ^ 2 ≤ A i i / (1 - γ)) ∧
      ‖Rᵀ.map abs * R.map abs‖ ≤ (1 - γ)⁻¹ * A.trace ∧
      (1 - γ)⁻¹ * A.trace ≤ n * (1 - γ)⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) A‖ ∧
      ‖toEuclideanCLM (𝕜 := ℝ) ΔA‖ ≤ γ / (1 - γ) * A.trace ∧
      γ / (1 - γ) * A.trace ≤ n * γ / (1 - γ) * ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by
  intro γ
  obtain ⟨hγ0, hγ1⟩ : 0 < γ ∧ γ < 1 := gamma_pos_and_lt_one hu
  have hd : 0 < 1 - γ := sub_pos.2 hγ1
  have hAs : A.IsSymm := by simpa using hA.isHermitian
  have hΔ := abs_transpose_mul_sub_apply_le hAs hu hR
  have hcol (i : Fin n) : ∑ k, R k i ^ 2 ≤ A i i / (1 - γ) := by
    have h := (le_abs_self _).trans (hΔ i i)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      ← sq, sq_abs] at h
    rw [le_div_iff₀ hd]
    linear_combination h
  have hF : ‖Rᵀ.map abs * R.map abs‖ ≤ (1 - γ)⁻¹ * A.trace := by
    calc ‖Rᵀ.map abs * R.map abs‖ ≤ ‖Rᵀ.map abs‖ * ‖R.map abs‖ := frobenius_norm_mul _ _
      _ = ‖R‖ ^ 2 := by simp [sq]
      _ = ∑ i, ∑ k, R k i ^ 2 := by rw [← frobSq_eq_norm_sq, frobSq, sum_comm]
      _ ≤ ∑ i, A i i / (1 - γ) := sum_le_sum fun i _ => hcol i
      _ = _ := by rw [← sum_div, div_eq_inv_mul]; rfl
  have htr := trace_le_mul_norm_toEuclideanCLM A
  refine ⟨hγ0, hγ1, Rᵀ * R - A, ?_, by abel, hΔ, hcol, hF, ?_, ?_, ?_⟩
  · rw [IsSymm, transpose_sub, transpose_mul, transpose_transpose, hAs.eq]
  · calc (1 - γ)⁻¹ * A.trace ≤ (1 - γ)⁻¹ * (n * ‖toEuclideanCLM (𝕜 := ℝ) A‖) := by gcongr
      _ = _ := by ring
  · have hle : ‖Rᵀ * R - A‖ ≤ γ * ‖Rᵀ.map abs * R.map abs‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, ← frobSq_eq_norm_sq, ← frobSq_eq_norm_sq]
      simp only [frobSq, mul_sum, ← mul_pow]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => sq_le_sq' (neg_le_of_abs_le (hΔ i j))
        (le_of_abs_le (hΔ i j))
    calc ‖toEuclideanCLM (𝕜 := ℝ) (Rᵀ * R - A)‖ ≤ ‖Rᵀ * R - A‖ :=
          norm_toEuclideanCLM_le_frobenius_norm _
      _ ≤ γ * ((1 - γ)⁻¹ * A.trace) := hle.trans (by gcongr)
      _ = _ := by ring
  · calc γ / (1 - γ) * A.trace ≤ γ / (1 - γ) * (n * ‖toEuclideanCLM (𝕜 := ℝ) A‖) := by gcongr
      _ = _ := by ring

end Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError
