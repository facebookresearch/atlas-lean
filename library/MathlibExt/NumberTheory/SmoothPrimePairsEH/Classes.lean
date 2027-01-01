/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Progressions
public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Local
import Mathlib.Tactic

/-!
# Two finite inequalities for the sieve sums

The ordinary sum is over the padded interval. The six translated sums are each over
exactly the dyadic interval used in the distribution hypothesis.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

noncomputable section

/-- For `0 < W * r < N`, a bound on the error for a unit class modulo `W * r`:
the primitive discrepancy plus `powerLoss N / φ(W * r)`, which bounds the correction
from the coprime mean to the full dyadic mass divided by `φ(W * r)`. -/
@[expose] public def primeError (W N r : ℕ) := dev N (W * r) + powerLoss N / (W * r).totient

variable {W v N q : ℕ} {X : ℝ}

private theorem combine {k : ℕ} (S : Finset ℕ) (w : ℕ → ℝ) (f : Fin k → ℕ → ℝ) (C G : ℝ)
    (h : ∀ i, |(∑ n ∈ S, w n * f i n) - C| ≤ G) :
    |(∑ n ∈ S, w n * ∑ i, f i n) - k * C| ≤ k * G := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  have he (c : ℝ) : (k : ℝ) * c = ∑ _i : Fin k, c := by simp
  rw [he C, he G, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => h i)

private theorem padded_count (hN : 150 ≤ N) (hq : 0 < q) (a : ℕ) :
    |(∑ n ∈ Icc (N - 150) (2 * N), residue q a n) - (N + 151 : ℝ) / q| ≤ 2 := by
  have h := abs_le.mp (residue_count hq a (2 * N + 1))
  have h' := abs_le.mp (residue_count hq a (N - 150))
  rw [show Icc (N - 150) (2 * N) = Ico (N - 150) (2 * N + 1) from
    (Ico_succ_right_eq_Icc _ _).symm, sum_Ico_eq_sub _ (by omega), abs_le]
  rw [Nat.cast_sub hN] at h'
  push_cast at h h'
  simp only [div_eq_mul_inv] at h h' ⊢
  constructor <;> linarith

private theorem ordinary_bound (H : Presieve W v) (hN : 150 ≤ N) (X : ℝ) :
    ClassBound W v X univ 0 (Icc (N - 150) (2 * N)) (fun _ => 1) (fun p => 6 / p)
      ((N + 151 : ℝ) / W) (fun _ => 2) := by
  intro s hp hc _
  let q := W * ∏ p ∈ s, p
  have hq : 0 < q := mul_pos H.pos (prod_pos fun p h => (hp p h).pos)
  obtain ⟨a, ha⟩ := ordinary_classes H hp hc
  have he := combine (Icc (N - 150) (2 * N)) (fun _ => 1) (fun i => residue q (a i))
    ((N + 151 : ℝ) / q) 2 (fun i => by simpa only [one_mul] using padded_count hN hq (a i))
  simp only [one_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  simp only [one_mul, Nat.add_zero, ha]
  rw [prod_div_distrib, prod_const, ← Nat.cast_prod]
  convert he using 3
  unfold q
  rw [Nat.cast_mul]
  ring

/-- For a presieve, `N ≥ 150`, and `X > 1`, the sum of ordinary weights on `[N-150,2N]`
is at most `(N+151)/W` times the six-coordinate sum of the squared profile, plus
`totalError X (fun _ => 2)`. -/
public theorem ordinary_sum (H : Presieve W v) (hN : 150 ≤ N) (hx : 1 < X) :
    (∑ n ∈ Icc (N - 150) (2 * N), weight W v X univ 0 n) ≤
      (N + 151 : ℝ) / W * box W X 6 (fun d => profile W X d ^ 2) + totalError X (fun _ => 2) := by
  have h := (abs_le.mp (expansion H hx (fun _ => by norm_num) (ordinary_bound H hN X))).2
  simp only [one_mul] at h
  exact (sub_le_iff_le_add'.mp h).trans (add_le_add
    (mul_le_mul_of_nonneg_left (ordinary_main H X) (by positivity)) le_rfl)

/-- The per-class prime error is nonnegative for positive `N`. -/
public theorem primeError_nonneg (hN : 0 < N) (W r : ℕ) : 0 ≤ primeError W N r := by
  have h0 : 0 ≤ powerLoss N := (sum_nonneg fun _ _ => vonMangoldt_nonneg).trans (nonprime_le hN)
  exact add_nonneg (dev_nonneg ..) (div_nonneg h0 (by positivity))

private theorem translated_bound (H : Presieve W v) (hN : 0 < N) (i : Fin 6)
    (hlt : W * ⌊X ^ 2⌋₊ < N) :
    ClassBound W v X (univ.erase i) (shift i) (Icc N (2 * N)) vonMangoldt
      (fun p => 5 / ((p : ℝ) - 1)) (lambdaSum N / W.totient) (primeError W N) := by
  intro s hp hc hs
  let r := ∏ p ∈ s, p
  have hq : 0 < W * r := mul_pos H.pos (prod_pos fun p h => (hp p h).pos)
  have hlt' := (Nat.mul_le_mul_left W hs).trans_lt hlt
  obtain ⟨a, ha⟩ := shifted_classes H i hp hc
  have he := combine (Icc N (2 * N)) vonMangoldt (fun j => residue (W * r) (a j).val.val)
    (lambdaSum N / (W * r).totient) (primeError W N r)
    (fun j => progression_bound hN hq hlt' (a j))
  have hco : W.Coprime r := Nat.coprime_prod_right_iff.mpr hc
  rw [Nat.totient_mul hco, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  simp_rw [mul_assoc (vonMangoldt _), ha]
  have hphi : (r.totient : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
    unfold r
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hp,
      Nat.div_self (prod_pos fun p h => (hp p h).pos), one_mul, Nat.cast_prod]
    exact prod_congr rfl fun p h => by rw [Nat.cast_sub (hp p h).one_lt.le, Nat.cast_one]
  rw [prod_div_distrib, prod_const, ← hphi]
  have heq : lambdaSum N / W.totient * (5 ^ s.card / (r.totient : ℝ)) =
      5 ^ s.card * (lambdaSum N / ((W.totient : ℝ) * r.totient)) := by ring
  rw [heq]
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (primeError_nonneg hN _ _))

/-- For a presieve, positive `N`, `X > 1` and `W ⌊X²⌋ < N`, the von Mangoldt sum on
`[N,2N]` with shift `i` omitted is at least `lambdaSum N / φ(W)` times `lower W X`, less
`totalError X (primeError W N)`. -/
public theorem prime_sum (H : Presieve W v) (hN : 0 < N) (hx : 1 < X) (i : Fin 6)
    (hlt : W * ⌊X ^ 2⌋₊ < N) :
    lambdaSum N / W.totient * lower W X - totalError X (primeError W N) ≤
      ∑ n ∈ Icc N (2 * N), vonMangoldt n * weight W v X (univ.erase i) (shift i) n := by
  have h := (abs_le.mp (expansion H hx (primeError_nonneg hN W)
    (translated_bound H hN i hlt))).1
  have hn : 0 ≤ lambdaSum N := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have he := mul_le_mul_of_nonneg_left (prime_main H hx)
    (div_nonneg hn (Nat.cast_nonneg W.totient))
  linarith

end

end MetaMathlibExt.SmoothPrimePairsEH
