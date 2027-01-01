/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.MinorUpper

/-!
# Comparing the arithmetic and analytic sizes of the same determinant

Taking real logarithms eliminates the unknown nonzero minor. The remaining terms depend only on
the dimensions, node bounds, and sums of row exponents.
-/

namespace MetaMathlibExt.StarkHeegner

open Finset Real Matrix

private lemma log_weights {I : Type*} [Fintype I] (k l : I → ℕ) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) : log (∏ i, x ^ k i * y ^ l i) =
      (∑ i, (k i : ℝ)) * log x + (∑ i, (l i : ℝ)) * log y := by
  rw [log_prod (fun i _ ↦ mul_ne_zero (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne'))]
  simp only [log_mul (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne'), log_pow,
    sum_add_distrib, sum_mul]

/-- **Logarithmic size comparison.** Suppose the nonzero power-basis minor has $N$ rows and nodes
$x_j=r_jq+s_ja\le W=Rq+Sa$, with $r_j\le R,s_j\le S$. For norm-one quadratic units of integral
trace with $0\le\log u\le2$, $0\le\log v\le4$, the assumption $4^N|a\log u-q\log v|\le1$
bounds $\binom N2\log4$ by the row weights and the factorial terms displayed below.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§9, (6.21)–(6.22))][openmaths2026twologsi]. -/
public theorem minor_log_comparison {I : Type*} [Fintype I] [DecidableEq I] (r s k l : I → ℕ)
    {a q R S : ℕ} (hr : ∀ j, r j ≤ R) (hs : ∀ j, s j ≤ S) (hq : 0 < q)
    {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) {t z : ℤ} (hT : u + u⁻¹ = t) (hZ : v + v⁻¹ = z)
    (hE : log u ≤ 2) (hH : log v ≤ 4) (hsmall : |a * log u - q * log v| * 4 ^ Fintype.card I ≤ 1)
    (hW : 0 < R * q + S * a) :
    let x := fun j ↦ r j * q + s j * a
    let W : ℕ := R * q + S * a
    let N := Fintype.card I
    (Matrix.of fun i j ↦ (x j : ℝ) ^ k i * (u ^ r j * v ^ s j) ^ l i).det ≠ 0 →
      (∑ i ∈ range N, (i : ℝ)) * log 4 ≤ log 24 + 5 * N * log (N + 1) + N * log 2 +
        (∑ i, (k i : ℝ)) * (log 4 + 4 * log W) + (∑ i, (l i : ℝ)) * (14 * R + 33 * S) := by
  intro x W N hD
  let D := (Matrix.of fun i j ↦ (x j : ℝ) ^ k i * (u ^ r j * v ^ s j) ^ l i).det
  let T := ∑ i ∈ range N, i
  let A := u ^ R * v ^ S
  let F := 8 * (R : ℝ) + 21 * S
  let M := (N.factorial : ℝ) * ∏ i, (W : ℝ) ^ k i * A ^ l i
  have hwp : 0 < (W : ℝ) := by exact_mod_cast hW
  have hap : 0 < A :=
    mul_pos (pow_pos (zero_lt_one.trans_le hu) _) (pow_pos (zero_lt_one.trans_le hv) _)
  have hnp : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr N.factorial_pos
  have hdp : 0 < |D| := abs_pos.mpr hD
  have hmp : 0 < M := mul_pos hnp (prod_pos fun i _ ↦ mul_pos (pow_pos hwp _) (pow_pos hap _))
  have hlo := minor_arithmetic_lower x r s k l hr hs (fun j ↦ Nat.add_le_add
    (Nat.mul_le_mul_right q (hr j)) (Nat.mul_le_mul_right a (hs j))) hW hu hv hT hZ hD
  have hhi := minor_analytic_upper r s k l hr hs hq hu hv hE hH hsmall
  change 1 ≤ 24 * |D| * M ^ 3 at hlo
  change |D| * 4 ^ T ≤ ((N : ℝ) + 1) ^ N * N.factorial *
    ∏ i, (2 * ((4 * (W : ℝ)) ^ k i * exp (l i * F))) at hhi
  have hl := log_le_log zero_lt_one hlo
  rw [log_one, log_mul (by positivity) (by positivity), log_mul (by norm_num) hdp.ne',
    log_pow] at hl
  have hlogM : log M = log N.factorial + (∑ i, (k i : ℝ)) * log W +
      (∑ i, (l i : ℝ)) * log A := by
    dsimp only [M]
    rw [log_mul hnp.ne' (by positivity), log_weights k l hwp hap, add_assoc]
  rw [hlogM] at hl
  have hh := log_le_log (mul_pos hdp (by positivity)) hhi
  rw [log_mul hdp.ne' (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) hnp.ne', log_pow, log_prod (fun _ _ ↦ by positivity)] at hh
  have hrow (i : I) : log (2 * ((4 * (W : ℝ)) ^ k i * exp (l i * F))) =
      log 2 + ((k i : ℝ) * (log 4 + log W) + l i * F) := by
    rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (exp_pos _).ne',
      log_pow, log_mul (by norm_num) hwp.ne', log_exp]
  simp only [hrow, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul] at hh
  have hfac : log N.factorial ≤ (N : ℝ) * log (N + 1) := by
    rw [← log_pow]
    apply log_le_log hnp
    exact_mod_cast (N.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
  have hlogA : log A ≤ 2 * R + 4 * S := by
    dsimp only [A]
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
    linarith only [mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg S)]
  have hcast : (T : ℝ) = ∑ i ∈ range N, (i : ℝ) := by simp [T]
  rw [← hcast]
  dsimp only [F] at hh
  change _ ≤ _ + 5 * (N : ℝ) * _ + N * _ + _ + _
  have ha := mul_le_mul_of_nonneg_left hlogA
    (sum_nonneg (s := univ) fun i _ ↦ Nat.cast_nonneg (α := ℝ) (l i))
  norm_num only [Nat.cast_ofNat] at hl
  dsimp only [N] at hh hl hfac ⊢
  linear_combination hh + hl + 4 * hfac + 3 * ha

end MetaMathlibExt.StarkHeegner
