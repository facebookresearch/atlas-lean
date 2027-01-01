/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.TaylorSlots
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Taylor coefficients and the remainder for exponential interpolation

The power series at radius four majorizes both the individual low-degree rows and the sum of
all omitted terms. A separate perturbation of the original entries is included in the last slot.
-/

namespace MetaMathlibExt.StarkHeegner

open Finset Real

private noncomputable def coef (d : ℕ) (t : ℝ) (n : ℕ) :=
  if d ≤ n then t ^ (n - d) / (n - d).factorial else 0

private lemma coef_nn (d : ℕ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ coef d t n := by
  dsimp [coef]; split <;> positivity

private lemma coef_sum (d : ℕ) (t x : ℝ) : HasSum (fun n ↦ coef d t n * x ^ n)
    (x ^ d * exp (t * x)) := by
  apply (hasSum_nat_add_iff' d).mp
  rw [show (∑ i ∈ range d, coef d t i * x ^ i) = 0 from sum_eq_zero fun i hi ↦ by
    simp [coef, not_le.mpr (mem_range.mp hi)], sub_zero]
  have h : HasSum (fun n : ℕ ↦ (t * x) ^ n / n.factorial) (exp (t * x)) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  apply (h.mul_left (x ^ d)).congr_fun
  intro n
  simp [coef, pow_add, mul_pow]
  ring

private lemma coef_tail (d N : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    |x ^ d * exp (t * x) - ∑ n ∈ range N, coef d t n * x ^ n| * 4 ^ N ≤
      (4 * x) ^ d * exp (t * (4 * x)) := by
  let f (n : ℕ) := coef d t n * x ^ n
  let g (n : ℕ) := coef d t n * (4 * x) ^ n
  have hf := coef_sum d t x
  have hg := coef_sum d t (4 * x)
  have hfn (n) : 0 ≤ f n := mul_nonneg (coef_nn d ht n) (pow_nonneg hx _)
  have hgn (n) : 0 ≤ g n := mul_nonneg (coef_nn d ht n) (pow_nonneg (by positivity) _)
  have hft := (hasSum_nat_add_iff' N).mpr hf
  have hgt := (hasSum_nat_add_iff' N).mpr hg
  have he : 0 ≤ x ^ d * exp (t * x) - ∑ n ∈ range N, f n :=
    hft.tsum_eq ▸ tsum_nonneg (fun n ↦ hfn (n + N))
  rw [abs_of_nonneg he, ← hft.tsum_eq, ← tsum_mul_right]
  refine le_trans (Summable.tsum_le_tsum (fun n ↦ ?_) (hft.summable.mul_right _) hgt.summable) ?_
  · rw [mul_pow]
    calc
      _ ≤ f (n + N) * 4 ^ (n + N) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)) (hfn _)
      _ = _ := by dsimp only [f]; ring
  · rw [hgt.tsum_eq]
    exact sub_le_self _ (sum_nonneg fun n _ ↦ hgn n)

/-- **Exponential interpolation upper bound.** Suppose the entries in row $i$ are approximated
by $x_j^{d_i}\exp(t_i x_j)$, where $0\le x_j\le W$ and $t_i\ge0$. Write $N$ for the number
of rows. If $Z_i$ bounds both $(4W)^{d_i}\exp(4t_i W)$ and $4^N$ times each approximation
error in that row, then $|\det A|4^{N(N-1)/2}\le(N+1)^N N!\prod_i(2Z_i)$.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§§8–9, (6.18)–(6.22))][openmaths2026twologsi]. The Taylor tail is bounded directly. -/
public theorem exponential_slot_bound {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (d : I → ℕ) (t x Z : I → ℝ) {W : ℝ} (hW : 0 ≤ W) (ht : ∀ i, 0 ≤ t i)
    (hx : ∀ j, 0 ≤ x j) (hw : ∀ j, x j ≤ W)
    (hZ : ∀ i, (4 * W) ^ d i * exp (t i * (4 * W)) ≤ Z i)
    (hA : ∀ i j, |A i j - x j ^ d i * exp (t i * x j)| * 4 ^ Fintype.card I ≤ Z i) :
    |A.det| * 4 ^ (∑ j ∈ range (Fintype.card I), j) ≤
      ((Fintype.card I : ℝ) + 1) ^ Fintype.card I * (Fintype.card I).factorial *
        ∏ i, (2 * Z i) := by
  let N := Fintype.card I
  let term (i : I) (m : ℕ) (j : I) := coef (d i) (t i) m * x j ^ m
  let P (i : I) (m : Fin (N + 1)) (j : I) := if m.val < N then term i m.val j
    else A i j - ∑ n ∈ range N, term i n j
  have hzero (i) : 0 ≤ Z i :=
    (mul_nonneg (pow_nonneg (by positivity) _) (exp_pos _).le).trans (hZ i)
  have hmaj (i j) : (4 * x j) ^ d i * exp (t i * (4 * x j)) ≤ Z i := by
    have hx4 := mul_le_mul_of_nonneg_left (hw j) (by norm_num : (0 : ℝ) ≤ 4)
    exact (mul_le_mul (pow_le_pow_left₀ (mul_nonneg (by norm_num) (hx j)) hx4 _)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx4 (ht i))) (exp_pos _).le
      (pow_nonneg (mul_nonneg (by norm_num) hW) _)).trans (hZ i)
  apply taylor_slot_det_bound A P (fun i ↦ 2 * Z i) 4 (by norm_num)
    (fun i ↦ mul_nonneg (by norm_num) (hzero i))
  · intro i j
    change A i j = ∑ m : Fin (N + 1), P i m j
    rw [Fin.sum_univ_castSucc]
    have hlow (m : Fin N) : P i m.castSucc j = term i m.val j := ite_eq_left m.isLt
    have hlast : P i (Fin.last N) j = A i j - ∑ n ∈ range N, term i n j :=
      ite_eq_right (lt_irrefl N)
    simp_rw [hlow, hlast, Fin.sum_univ_eq_sum_range (fun n ↦ term i n j)]
    ring
  · intro i m j
    apply (le_div_iff₀ (by positivity)).mpr
    by_cases hm : m.val < N
    · simp only [P, ite_eq_left hm, term, abs_of_nonneg (mul_nonneg (coef_nn _ (ht i) _)
          (pow_nonneg (hx j) _))]
      have hs := coef_sum (d i) (t i) (4 * x j)
      have hle := hs.summable.le_tsum m.val (fun n _ ↦ mul_nonneg (coef_nn _ (ht i) _)
        (pow_nonneg (mul_nonneg (by norm_num) (hx j)) _))
      rw [hs.tsum_eq, mul_pow] at hle
      calc
        _ = coef (d i) (t i) m.val * (4 ^ m.val * x j ^ m.val) := by ring
        _ ≤ _ := (hle.trans (hmaj i j)).trans (by linarith only [hzero i])
    · have he : m.val = N := by omega
      rw [show P i m j = _ from ite_eq_right hm, he]
      have h := coef_tail (d i) N (ht i) (hx j)
      have htri := abs_add_le (A i j - x j ^ d i * exp (t i * x j))
        (x j ^ d i * exp (t i * x j) - ∑ n ∈ range N, term i n j)
      rw [sub_add_sub_cancel] at htri
      have h' := mul_le_mul_of_nonneg_right htri (by positivity : 0 ≤ (4 : ℝ) ^ N)
      linarith only [h', hA i j, h.trans (hmaj i j)]
  · intro m hm
    exact ⟨fun i ↦ coef (d i) (t i) m.val, fun j ↦ x j ^ m.val, fun _ _ ↦
      ite_eq_left (show m.val < N from hm)⟩

end MetaMathlibExt.StarkHeegner
