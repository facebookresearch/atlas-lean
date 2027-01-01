/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HankelTransform
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

section
open scoped BigOperators

-- Helpers for Heilermann's formula (production-matrix factorisation).
private noncomputable def motzkinE {K : Type*} [CommRing K] (alpha beta : ℕ → K) : ℕ → ℕ → K
  | 0 => fun k => if k = 0 then 1 else 0
  | (j + 1) => fun k =>
      motzkinE alpha beta j (k + 1) + alpha k * motzkinE alpha beta j k +
        (if k = 0 then 0 else beta k * motzkinE alpha beta j (k - 1))

private theorem motzkinE_vanish_aux {K : Type*} [CommRing K] (alpha beta : ℕ → K) :
    ∀ (j k : ℕ), j < k → motzkinE alpha beta j k = 0 := by
  intro j
  induction j with
  | zero =>
    intro k hk
    simp [motzkinE, hk.ne']
  | succ j ih =>
    intro k hk
    simp [motzkinE, ih k (by omega), ih (k + 1) (by omega), ih (k - 1) (by omega)]

private theorem motzkinE_diag {K : Type*} [CommRing K] (alpha beta : ℕ → K) (j : ℕ) :
    motzkinE alpha beta j j = ∏ t ∈ Finset.range j, beta (t + 1) := by
  induction j with
  | zero => simp [motzkinE]
  | succ j ih => simp [motzkinE, motzkinE_vanish_aux, ih, Finset.prod_range_succ, mul_comm]

private theorem motzkinM_vanish_aux {K : Type*} [CommRing K]
    {alpha beta : ℕ → K} {M : ℕ → ℕ → K}
    (hzero_succ : ∀ j : ℕ, M 0 (j + 1) = 0)
    (hstep : ∀ n j : ℕ, M (n + 1) (j + 1) =
      M n j + alpha (j + 1) * M n (j + 1) + beta (j + 2) * M n (j + 2)) :
    ∀ (n k : ℕ), n < k → M n k = 0
  | _, 0, hk => by omega
  | 0, k + 1, _ => hzero_succ k
  | n + 1, k + 1, hk => by
    have ih := motzkinM_vanish_aux hzero_succ hstep n
    simp [hstep, ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega)]

private theorem motzkinM_diag_aux {K : Type*} [CommRing K]
    {alpha beta : ℕ → K} {M : ℕ → ℕ → K} {mu0 : K}
    (hzero : M 0 0 = mu0)
    (hstep : ∀ n j : ℕ, M (n + 1) (j + 1) =
      M n j + alpha (j + 1) * M n (j + 1) + beta (j + 2) * M n (j + 2))
    (hvan : ∀ (n k : ℕ), n < k → M n k = 0) (n : ℕ) : M n n = mu0 := by
  induction n with
  | zero => exact hzero
  | succ n ih => simp [hstep, hvan, ih]

/-- Over a commutative ring `K`, for `m ≤ N` with `j + 1 ≤ m + d`, the sum of
`f k * motzkinE alpha beta j (k + d)` over `k < N` equals the sum over `k < m`: the dropped
terms have `j < k + d`, so `motzkinE` vanishes. -/
private theorem sum_range_mul_motzkinE_trunc {K : Type*} [CommRing K] (alpha beta : ℕ → K)
    (f : ℕ → K) {j d m N : ℕ} (hm : j + 1 ≤ m + d) (hN : m ≤ N) :
    ∑ k ∈ Finset.range N, f k * motzkinE alpha beta j (k + d) =
      ∑ k ∈ Finset.range m, f k * motzkinE alpha beta j (k + d) := by
  refine Finset.eventually_constant_sum (u := fun k => f k * motzkinE alpha beta j (k + d)) ?_ hN
  intro k hk
  rw [motzkinE_vanish_aux alpha beta j (k + d) (by omega), mul_zero]

private theorem motzkinM_expand_aux {K : Type*} [CommRing K]
    {alpha beta : ℕ → K} {M : ℕ → ℕ → K}
    (hbase : ∀ n : ℕ, M (n + 1) 0 = alpha 0 * M n 0 + beta 1 * M n 1)
    (hstep : ∀ n j : ℕ, M (n + 1) (j + 1) =
      M n j + alpha (j + 1) * M n (j + 1) + beta (j + 2) * M n (j + 2)) :
    ∀ (j i : ℕ), M (i + j) 0 = ∑ k ∈ Finset.range (j + 1), M i k * motzkinE alpha beta j k := by
  intro j
  induction j with
  | zero => simp [motzkinE]
  | succ j ih =>
    intro i
    have hSa := sum_range_mul_motzkinE_trunc alpha beta (M i) (j := j) (d := 1) (m := j)
      (N := j + 2) (by omega) (by omega)
    have hSb := sum_range_mul_motzkinE_trunc alpha beta (fun k => M i k * alpha k) (j := j)
      (d := 0) (m := j + 1) (N := j + 2) (by omega) (by omega)
    simp only [add_zero, mul_assoc] at hSb
    have hSc : ∑ k ∈ Finset.range (j + 2),
        M i k * (if k = 0 then (0 : K) else beta k * motzkinE alpha beta j (k - 1)) =
        ∑ t ∈ Finset.range (j + 1), M i (t + 1) * (beta (t + 1) * motzkinE alpha beta j t) := by
      simp [Finset.sum_range_succ']
    rw [show i + (j + 1) = i + 1 + j by omega, ih (i + 1)]
    simp only [motzkinE, mul_add, Finset.sum_add_distrib]
    rw [hSa, hSb, hSc]
    simp only [Finset.sum_range_succ' _ j, hbase, hstep, add_mul, Finset.sum_add_distrib]
    simp only [mul_assoc, mul_left_comm (M i _), zero_add]
    ring

private theorem prod_diag_eq_aux {K : Type*} [CommRing K] (beta : ℕ → K) (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), ∏ t ∈ Finset.range j, beta (t + 1)) =
      ∏ j ∈ Finset.range n, beta (j + 1) ^ (n - j) := by
  rw [Finset.prod_comm' (t' := Finset.range n) (s' := fun t => Finset.Ico (t + 1) (n + 1))
    (by simp; omega)]
  simp

/-- **Heilermann's formula for weighted Motzkin arrays.** Let $K$ be a commutative ring, let
$\alpha$, $\beta$ be sequences in $K$, let $\mu_0 \in K$, and let $(M_{n,j})_{n, j \ge 0}$ be an
array in $K$ with $M_{0,0} = \mu_0$ and, for all $n, j \ge 0$, $M_{0,j+1} = 0$,
$M_{n+1,0} = \alpha_0 M_{n,0} + \beta_1 M_{n,1}$ and
$M_{n+1,j+1} = M_{n,j} + \alpha_{j+1} M_{n,j+1} + \beta_{j+2} M_{n,j+2}$. Then for every
$n \ge 0$ the Hankel transform of the column $(M_{m,0})_{m \ge 0}$ at $n$, the determinant of the
$(n+1) \times (n+1)$ matrix $(M_{i+j,0})_{0 \le i, j \le n}$, equals
$$\mu_0^{n+1} \prod_{j=0}^{n-1} \beta_{j+1}^{\,n-j},$$
that is, $\mu_0^{n+1} \beta_1^n \beta_2^{n-1} \cdots \beta_n$, which is $\mu_0$ for $n = 0$.

No hypothesis that the $\beta_i$ are nonzero is needed.

Source: Paul Barry, *From Fibonacci to Robbins: Series Reversion and Hankel
Transforms*, Journal of Integer Sequences 24 (2021), Article 21.10.2,
lines 110–117,
https://cs.uwaterloo.ca/journals/JIS/VOL24/Barry2/barry461.tex;
source SHA-256
`9cd9826f06a6786a792c651fa1f84a8e2bb5b365fb8b57234a78b87714935f51`;
normalized line-span SHA-256
`a838e5996f223ba9e45347f17ad864912efc392f5c3d56ea749bcf62d3289825`;
concept `jis_dep_heilermann_049f63eb`;
grounded ID `jis_grounded_049f63eb8aadf7377777a597`.

Proves `Wanted` entry `hankelTransform_eq_prod_of_weightedMotzkin`.
-/
theorem hankelTransform_eq_prod_of_weightedMotzkin
    {K : Type*} [CommRing K]
    {alpha beta : ℕ → K} {M : ℕ → ℕ → K} {mu0 : K}
    (hzero : M 0 0 = mu0)
    (hzero_succ : ∀ j : ℕ, M 0 (j + 1) = 0)
    (hbase : ∀ n : ℕ, M (n + 1) 0 = alpha 0 * M n 0 + beta 1 * M n 1)
    (hstep : ∀ n j : ℕ, M (n + 1) (j + 1) =
      M n j + alpha (j + 1) * M n (j + 1) + beta (j + 2) * M n (j + 2))
    (n : ℕ) :
    hankelTransform (fun m => M m 0) n =
      mu0 ^ (n + 1) * ∏ j ∈ Finset.range n, beta (j + 1) ^ (n - j) := by
  have hMvan := motzkinM_vanish_aux hzero_succ hstep
  set L : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j => M i j with hLdef
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => motzkinE alpha beta j i with hCdef
  have hH : (Matrix.of fun i j : Fin (n + 1) => M (i.val + j.val) 0) = L * C := by
    ext i j
    simp only [hLdef, hCdef, Matrix.of_apply, Matrix.mul_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k => M i k * motzkinE alpha beta j k)]
    exact (motzkinM_expand_aux hbase hstep j i).trans
      (sum_range_mul_motzkinE_trunc alpha beta (M i) (d := 0) le_rfl (by omega)).symm
  have hdetL : L.det = mu0 ^ (n + 1) := by
    rw [Matrix.det_of_isLowerTriangular L fun i j hij => hMvan _ _ hij]
    simp [hLdef, motzkinM_diag_aux hzero hstep hMvan]
  have hdetC : C.det = ∏ j ∈ Finset.range n, beta (j + 1) ^ (n - j) := by
    have hC : C.IsUpperTriangular := fun i j hij => motzkinE_vanish_aux alpha beta _ _ hij
    rw [Matrix.det_of_isUpperTriangular hC, ← prod_diag_eq_aux,
      ← Fin.prod_univ_eq_prod_range (fun j => ∏ t ∈ Finset.range j, beta (t + 1))]
    simp [hCdef, motzkinE_diag]
  change Matrix.det (Matrix.of fun i j : Fin (n + 1) => M (i.val + j.val) 0) = _
  rw [hH, Matrix.det_mul, hdetL, hdetC]

end

end MetaMathlibExt
