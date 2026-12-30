/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt
section
private def tri : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 2 * tri n 0 + tri n 1
  | n + 1, k + 1 => tri n k + 2 * tri n (k + 1) + tri n (k + 2)

private theorem dblPascal (m k : ℕ) :
    ((m + 2).choose (k + 2) : ℤ) =
      (m.choose k : ℤ) + 2 * (m.choose (k + 1) : ℤ) + (m.choose (k + 2) : ℤ) := by
  push_cast [Nat.choose_succ_succ]
  ring

/-- Closed form of `tri`, for all `n` and `k`; both binomial coefficients vanish when `n < k`. -/
private theorem tri_closed (n k : ℕ) :
    tri n k = ((2 * n + 1).choose (n + k + 1) : ℤ) - ((2 * n + 1).choose (n + k + 2) : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [tri, Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 := dblPascal (2 * n + 1) n
      have h2 := dblPascal (2 * n + 1) (n + 1)
      rw [← Nat.choose_symm_half] at h1
      simp only [tri, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, add_zero]
      linarith
    | succ k =>
      have h1 := dblPascal (2 * n + 1) (n + k + 1)
      have h2 := dblPascal (2 * n + 1) (n + k + 2)
      simp only [tri, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega,
        show n + 1 + (k + 1) = n + k + 2 by omega, ← add_assoc]
      linarith

private theorem tri_eq_zero_of_lt (n k : ℕ) (h : n < k) : tri n k = 0 := by
  rw [tri_closed, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
    sub_self]

private theorem tri_self (n : ℕ) : tri n n = 1 := by
  simp [tri_closed, ← two_mul]

private theorem tri_zero_eq_catalan (n : ℕ) : tri n 0 = ((catalan (n + 1) : ℕ) : ℤ) := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
    Nat.choose_succ_succ, Nat.succ_eq_add_one, ← Nat.choose_symm_half] at h1
  have h2 := Nat.choose_succ_right_eq (2 * n + 1) (n + 1)
  rw [show 2 * n + 1 - (n + 1) = n by omega] at h2
  zify at h1 h2
  refine mul_left_cancel₀ (show (n : ℤ) + 2 ≠ 0 by omega) ?_
  rw [tri_closed, add_zero]
  linarith

private def dot (i j : ℕ) : ℤ := ∑ k ∈ Finset.range (i + j + 1), tri i k * tri j k

private theorem dot_zero (j : ℕ) : dot 0 j = tri j 0 := by
  unfold dot
  have h1 : ∀ b ∈ Finset.range (0 + j + 1), b ≠ 0 → tri 0 b * tri j b = 0 := by
    intro b hb hb0
    have : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨b', rfl⟩ := this
    simp [tri]
  have h3 : (0 : ℕ) ∉ Finset.range (0 + j + 1) → tri 0 0 * tri j 0 = 0 := by
    simp
  rw [Finset.sum_eq_single 0 h1 h3]
  simp [tri]

private theorem shiftA (i j : ℕ) :
    ∑ k ∈ Finset.range (i + j + 1), tri i (k+2) * tri j (k+1) =
    (∑ k ∈ Finset.range (i + j + 1), tri i (k+1) * tri j k) - tri i 1 * tri j 0 := by
  have hN : tri i (i + j + 2) * tri j (i + j + 1) = 0 :=
    mul_eq_zero_of_left (tri_eq_zero_of_lt i (i + j + 2) (by omega)) (tri j (i + j + 1))
  have h := (Finset.sum_range_add_sub_sum_range
    (fun k => tri i (k+1) * tri j k) 1 (i + j + 1)).symm
  rw [add_comm 1 (i + j + 1), Finset.sum_range_one, Finset.sum_range_succ _ (i + j + 1)] at h
  simpa [hN, add_comm 1] using h

private theorem shiftB (i j : ℕ) :
    ∑ k ∈ Finset.range (i + j + 1), tri i (k+1) * tri j (k+2) =
    (∑ k ∈ Finset.range (i + j + 1), tri i k * tri j (k+1)) - tri i 0 * tri j 1 := by
  have hN : tri i (i + j + 1) * tri j (i + j + 2) = 0 :=
    mul_eq_zero_of_left (tri_eq_zero_of_lt i (i + j + 1) (by omega)) (tri j (i + j + 2))
  have h := (Finset.sum_range_add_sub_sum_range
    (fun k => tri i k * tri j (k+1)) 1 (i + j + 1)).symm
  rw [add_comm 1 (i + j + 1), Finset.sum_range_one, Finset.sum_range_succ _ (i + j + 1)] at h
  simpa [hN, add_comm 1] using h

private theorem dot_succ (i j : ℕ) : dot (i + 1) j = dot i (j + 1) := by
  unfold dot
  have hN : (i + 1) + j + 1 = i + j + 2 := by omega
  have hN2 : i + (j + 1) + 1 = i + j + 2 := by omega
  rw [hN, hN2]
  set N := i + j + 1 with hNdef
  have hNp1 : i + j + 2 = N + 1 := by omega
  rw [hNp1]
  have eL : ∑ k ∈ Finset.range (N+1), tri (i+1) k * tri j k =
      tri (i+1) 0 * tri j 0 + ∑ k ∈ Finset.range N, tri (i+1) (k+1) * tri j (k+1) := by
    have h := Finset.sum_range_succ' (fun k => tri (i+1) k * tri j k) N
    rw [h, add_comm]
  have eR : ∑ k ∈ Finset.range (N+1), tri i k * tri (j+1) k =
      tri i 0 * tri (j+1) 0 + ∑ k ∈ Finset.range N, tri i (k+1) * tri (j+1) (k+1) := by
    have h := Finset.sum_range_succ' (fun k => tri i k * tri (j+1) k) N
    rw [h, add_comm]
  rw [eL, eR]
  have r0 : tri (i+1) 0 = 2 * tri i 0 + tri i 1 := rfl
  have r0' : tri (j+1) 0 = 2 * tri j 0 + tri j 1 := rfl
  rw [r0, r0']
  have expL : ∀ k : ℕ, tri (i+1) (k+1) * tri j (k+1) =
      (tri i k * tri j (k+1) + 2 * (tri i (k+1) * tri j (k+1)) + tri i (k+2) * tri j (k+1)) := by
    intro k
    change (tri i k + 2 * tri i (k+1) + tri i (k+2)) * tri j (k+1) = _
    ring
  have expR : ∀ k : ℕ, tri i (k+1) * tri (j+1) (k+1) =
      (tri i (k+1) * tri j k + 2 * (tri i (k+1) * tri j (k+1)) + tri i (k+1) * tri j (k+2)) := by
    intro k
    change tri i (k+1) * (tri j k + 2 * tri j (k+1) + tri j (k+2)) = _
    ring
  simp_rw [expL, expR]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have sA := shiftA i j
  have sB := shiftB i j
  rw [←hNdef] at sA sB
  linarith

private theorem dot_eq : ∀ (i j : ℕ), dot i j = tri (i + j) 0 := by
  intro i
  induction i with
  | zero =>
    intro j
    rw [dot_zero]
    have : 0 + j = j := by omega
    rw [this]
  | succ i ih =>
    intro j
    rw [dot_succ, ih]
    have : i + (j + 1) = (i + 1) + j := by omega
    rw [this]

private def Lmat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => tri i.val j.val

private def Tmat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i.val = j.val then 3
  else if i.val + 1 = j.val then 1
  else if j.val + 1 = i.val then 1
  else 0

private theorem Lmat_lower (n : ℕ) : (Lmat n).IsLowerTriangular := by
  intro i j hij
  change tri i.val j.val = 0
  have hlt : i.val < j.val := hij
  exact tri_eq_zero_of_lt i.val j.val hlt

private theorem Lmat_diag (n : ℕ) (i : Fin n) : Lmat n i i = 1 := by
  change tri i.val i.val = 1
  exact tri_self i.val

private theorem det_Lmat (n : ℕ) : (Lmat n).det = 1 := by
  have h := Matrix.det_of_isLowerTriangular (Lmat n) (Lmat_lower n)
  rw [h]
  have h1 : ∀ i : Fin n, Lmat n i i = 1 := Lmat_diag n
  simp_rw [h1]
  simp

/-- If `i < n` or `j < n`, then `∑_{k < n} tri i k * tri j k = tri (i + j) 0`, i.e. the sum
`dot i j` over `range (i + j + 1)` may be taken over `range n` instead. -/
private theorem sum_range_tri_mul_eq (n i j : ℕ) (h : i < n ∨ j < n) :
    (∑ k ∈ Finset.range n, tri i k * tri j k) = tri (i + j) 0 := by
  rw [← dot_eq]
  rcases le_total (i + j + 1) n with hle | hle
  · apply Eq.symm
    apply Finset.sum_subset (Finset.range_mono hle)
    intro k _ hk
    have hkle : i + j + 1 ≤ k := by simpa [Finset.mem_range] using hk
    have : tri i k = 0 := tri_eq_zero_of_lt i k (by omega)
    rw [this, zero_mul]
  · apply Finset.sum_subset (Finset.range_mono hle)
    intro k _ hk
    have hkle : n ≤ k := by simpa [Finset.mem_range] using hk
    rcases h with hi | hj
    · have : tri i k = 0 := tri_eq_zero_of_lt i k (by omega)
      rw [this, zero_mul]
    · have : tri j k = 0 := tri_eq_zero_of_lt j k (by omega)
      rw [this, mul_zero]

private theorem dot_range_n_left (n i j : ℕ) (hi : i < n) :
    (∑ k ∈ Finset.range n, tri i k * tri j k) = tri (i + j) 0 :=
  sum_range_tri_mul_eq n i j (Or.inl hi)

private theorem dot_range_n_right (n i j : ℕ) (hj : j < n) :
    (∑ k ∈ Finset.range n, tri i k * tri j k) = tri (i + j) 0 :=
  sum_range_tri_mul_eq n i j (Or.inr hj)

private theorem Tmat_eq_sum (n : ℕ) (a b : Fin n) :
    Tmat n a b = (if a.val = b.val then (3:ℤ) else 0) + (if a.val + 1 = b.val then (1:ℤ) else 0) +
        (if b.val + 1 = a.val then (1:ℤ) else 0) := by
  simp only [Tmat]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> omega

private theorem LT_apply (n : ℕ) (i k : Fin n) :
    (Lmat n * Tmat n) i k = tri i.val k.val + tri (i.val + 1) k.val := by
  obtain ⟨k, hk⟩ := k
  simp only [Matrix.mul_apply, Lmat, Tmat_eq_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => tri i j * ((if j = k then (3 : ℤ) else 0) +
    (if j + 1 = k then 1 else 0) + if k + 1 = j then 1 else 0))]
  have h : (if k + 1 < n then tri i (k + 1) else 0) = tri i (k + 1) :=
    ite_eq_left_iff.2 fun hk' => (tri_eq_zero_of_lt i (k + 1) (by omega)).symm
  cases k with
  | zero => simp [mul_add, Finset.sum_add_distrib, hk, h, tri]; ring
  | succ k => simp [mul_add, Finset.sum_add_distrib, hk, h, tri, show k < n by omega]; ring

private theorem LTLT_apply (n : ℕ) (i j : Fin n) :
    (Lmat n * Tmat n * (Lmat n).transpose) i j = tri (i.val + j.val) 0 + tri (i.val + 1 + j.val)
        0 := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin n, (Lmat n * Tmat n) i k * (Lmat n).transpose k j =
      ((tri i.val k.val + tri (i.val + 1) k.val) * tri j.val k.val) := by
    intro k
    rw [LT_apply]
    simp only [Matrix.transpose_apply, Lmat]
  have h2 : (∑ k : Fin n, (Lmat n * Tmat n) i k * (Lmat n).transpose k j)
      = (∑ k : Fin n, ((tri i.val k.val + tri (i.val + 1) k.val) * tri j.val k.val)) := by
    apply Finset.sum_congr rfl
    intro k _
    exact h1 k
  rw [h2]
  have h3 := Fin.sum_univ_eq_sum_range
      (fun m : ℕ => (tri i.val m + tri (i.val + 1) m) * tri j.val m) n
  have h4 : (∑ k : Fin n, (tri i.val k.val + tri (i.val + 1) k.val) * tri j.val k.val)
      = ∑ m ∈ Finset.range n, (tri i.val m + tri (i.val + 1) m) * tri j.val m := h3
  rw [h4]
  have hdist : ∀ m : ℕ, (tri i.val m + tri (i.val + 1) m) * tri j.val m
      = tri i.val m * tri j.val m + tri (i.val + 1) m * tri j.val m := by intro m; ring
  simp_rw [hdist]
  rw [Finset.sum_add_distrib]
  have e1 := dot_range_n_left n i.val j.val hi
  have e2 := dot_range_n_right n (i.val + 1) j.val hj
  rw [e1, e2]

private theorem H_eq (n : ℕ) :
    (fun i j : Fin n => ((catalan (i.val + j.val + 1) + catalan (i.val + j.val + 2) : ℕ) : ℤ))
    = Lmat n * Tmat n * (Lmat n).transpose := by
  funext i j
  rw [LTLT_apply]
  have e1 := tri_zero_eq_catalan (i.val + j.val)
  have e2 := tri_zero_eq_catalan (i.val + 1 + j.val)
  have h2 : i.val + 1 + j.val + 1 = i.val + j.val + 2 := by omega
  rw [h2] at e2
  rw [e1, e2]
  push_cast
  ring

private theorem det_Tmat_succ_succ (n : ℕ) : (Tmat (n+2)).det = 3 * (Tmat (n+1)).det -
    (Tmat n).det := by
  have h1 : (Tmat (n + 2)).submatrix Fin.succ Fin.succ = Tmat (n + 1) := by
    ext i j
    simp [Tmat]
  have h2 : ((Tmat (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).det = (Tmat n).det := by
    have h : ((Tmat (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix Fin.succ Fin.succ =
        Tmat n := by
      ext i j
      simp [Tmat]
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [h, Tmat]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [h1, h2, Tmat]
  ring

private theorem fib_add_four_aux (m : ℕ) : Nat.fib (m + 4) + Nat.fib m = 3 * Nat.fib (m + 2) := by
  have h1 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h2 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two (n := m + 1)
  have h3 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two (n := m + 2)
  omega

private theorem fib_step_aux (n : ℕ) : ((Nat.fib (2 * (n + 2) + 2) : ℕ) : ℤ) = 3 *
    ((Nat.fib (2 * (n + 1) + 2) : ℕ) : ℤ) - ((Nat.fib (2 * n + 2) : ℕ) : ℤ) := by
  have h : Nat.fib (2 * n + 2 + 4) + Nat.fib (2 * n + 2) = 3 * Nat.fib (2 * n + 2 + 2) :=
      fib_add_four_aux (2 * n + 2)
  have e1 : 2 * (n + 2) + 2 = 2 * n + 2 + 4 := by omega
  have e2 : 2 * (n + 1) + 2 = 2 * n + 2 + 2 := by omega
  rw [e1, e2]
  have hZ := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ
  linarith

private theorem det_Tmat_zero_aux : (Tmat 0).det = ((Nat.fib (2 * 0 + 2) : ℕ) : ℤ) := by
  have hbase : ((Nat.fib (2 * 0 + 2) : ℕ) : ℤ) = 1 := by rfl
  rw [hbase]
  exact Matrix.det_isEmpty

private theorem det_Tmat_one_aux : (Tmat 1).det = ((Nat.fib (2 * 1 + 2) : ℕ) : ℤ) := by
  have hbase : ((Nat.fib (2 * 1 + 2) : ℕ) : ℤ) = 3 := by rfl
  rw [hbase]
  rw [Matrix.det_fin_one]
  simp [Tmat]

private theorem det_Tmat_fib (n : ℕ) : (Tmat n).det = ((Nat.fib (2 * n + 2) : ℕ) : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => exact det_Tmat_zero_aux
  | one => exact det_Tmat_one_aux
  | more n ih1 ih2 =>
    rw [det_Tmat_succ_succ, ih2, ih1, fib_step_aux]

/-- **Layman's Catalan-sum Hankel determinant, including the empty matrix.** Let $C_m$ denote the
$m$-th Catalan number and $F_m$ the $m$-th Fibonacci number, with $F_0 = 0$ and $F_1 = 1$. For
every natural number $n$, the determinant of the $n \times n$ integer matrix whose $(i, j)$ entry
is $C_{i+j+1} + C_{i+j+2}$ for $0 \le i, j \le n-1$ equals $F_{2n+2}$. For $n = 0$ the matrix is
empty and both sides equal $1$.
-/
theorem layman_catalan_sum_hankel_det_unrestricted (n : ℕ) :
    Matrix.det (fun i j : Fin n =>
      ((catalan (i.val + j.val + 1) + catalan (i.val + j.val + 2) : ℕ) : ℤ)) =
      (Nat.fib (2 * n + 2) : ℤ) := by
  have hH : (fun i j : Fin n => ((catalan (i.val + j.val + 1) + catalan (i.val + j.val + 2) : ℕ) :
      ℤ))
      = Lmat n * Tmat n * (Lmat n).transpose := H_eq n
  rw [hH]
  rw [Matrix.det_mul, Matrix.det_mul, det_Lmat, one_mul, Matrix.det_transpose, det_Lmat, mul_one,
      det_Tmat_fib]

/-- **Layman's Catalan-sum Hankel determinant.** Let $C_m$ denote the $m$-th Catalan number and
$F_m$ the $m$-th Fibonacci number, with $F_0 = 0$ and $F_1 = 1$. For every integer $n \ge 1$, the
determinant of the $n \times n$ integer matrix whose $(i, j)$ entry is $C_{i+j+1} + C_{i+j+2}$ for
$0 \le i, j \le n-1$ equals $F_{2n+2}$.

Proves `Wanted` entry `layman_catalan_sum_hankel_det`.

Source: <https://cs.uwaterloo.ca/journals/JIS/VOL16/Bouras/bouras4.tex>, lines 109–117.
Source hash `12b867e2c1325f629838bfe224904d3bc59e21050fc9bdabc79d70f6a70f71ee`.
Concept `jis_dep_63ab37918a459a2ac2623d75`.
Corrected occurrence count: 3 mentions / 2 papers / 0 proof uses.
-/
@[nolint unusedArguments]
theorem layman_catalan_sum_hankel_det (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n =>
      ((catalan (i.val + j.val + 1) + catalan (i.val + j.val + 2) : ℕ) : ℤ)) =
      (Nat.fib (2 * n + 2) : ℤ) := by
  cases n with
  | zero => omega
  | succ n => exact layman_catalan_sum_hankel_det_unrestricted (n + 1)

end
end MetaMathlibExt
