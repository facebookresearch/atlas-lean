/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.Nat.Sqrt
public import MathlibExt.NumberTheory.SylvesterSchur.ResidualLarge.PowerBounds

import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaled ternary bound for the Sylvester-Schur large residual estimate

This file dispatches the range `3 * n ≤ N ≤ n ^ 2 + n` from root-log estimates and
base-exponent bounds.

## Main statements

* `first_residual_large_scaled_ternary_bound`: the large residual estimate used when
  `3 * n ≤ N ≤ n ^ 2 + n`.
* `sqrt_le_div_fifteen_of_le_four_mul` and
  `nthRoot_three_mul_log_le_one_fifth_of_le_four_mul`: reusable estimates for the central
  range `N ≤ 4 * n`.

## Implementation notes

The proof follows the same large/small split pattern as Mathlib's proof of Bertrand's postulate:
first reduce the product estimate to an exponent inequality, then cover the remaining range by
explicit monotone estimates.  The interval split
`[3, 4]`, `(4, 8]`, `(8, 16]`, `(16, 64]`, `(64, 512]`, and `(512, n + 1]`
controls the size of `N / n`.  The apparently arbitrary numerical cutoffs in the private
`Nat.nthRoot 3` lemmas are local certificates for bounding
`Nat.nthRoot 3 N * Nat.log 2 N`; they are kept private because they are proof data, not public
API.
-/

@[expose] public section

namespace Nat.SylvesterSchur
namespace Internal

/-! ### Algebraic reductions -/

private lemma four_pow_eq_two_pow_two_mul (n : ℕ) : 4 ^ n = 2 ^ (2 * n) := by
  rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]

private lemma scaled_ternary_bound_of_cancelled {n N A : ℕ}
    (h : n * (2 ^ n * (n ^ n * 4 ^ A)) < N ^ n) :
    n * (2 ^ n * ((3 * n) ^ n * 4 ^ (n + A))) <
      3 ^ n * 4 ^ n * N ^ n := by
  have hpos : 0 < 3 ^ n * 4 ^ n := by positivity
  calc
    n * (2 ^ n * ((3 * n) ^ n * 4 ^ (n + A)))
        = 3 ^ n * 4 ^ n * (n * (2 ^ n * (n ^ n * 4 ^ A))) := by
          rw [Nat.mul_pow, pow_add]
          ring
    _ < 3 ^ n * 4 ^ n * N ^ n := Nat.mul_lt_mul_of_pos_left h hpos

private lemma cancelled_bound_of_base_pow_exponent_cap_le {n N B A E : ℕ}
    (hnpos : 0 < n) (hNlo : B * n ≤ N) (hA : A ≤ E)
    (hbase : n * (2 ^ n * 4 ^ E) < B ^ n) :
    n * (2 ^ n * (n ^ n * 4 ^ A)) < N ^ n := by
  have hA4 : 4 ^ A ≤ 4 ^ E := Nat.pow_le_pow_right (by norm_num : 0 < 4) hA
  have hleft_le :
      n * (2 ^ n * (n ^ n * 4 ^ A)) ≤ (n * (2 ^ n * 4 ^ E)) * n ^ n := by
    calc
      n * (2 ^ n * (n ^ n * 4 ^ A)) = (n * (2 ^ n * 4 ^ A)) * n ^ n := by
        ring
      _ ≤ (n * (2 ^ n * 4 ^ E)) * n ^ n := by
        exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left n (Nat.mul_le_mul_left (2 ^ n) hA4))
  have hright_lt : (n * (2 ^ n * 4 ^ E)) * n ^ n < B ^ n * n ^ n :=
    Nat.mul_lt_mul_of_pos_right hbase (pow_pos hnpos n)
  have hBN_le : (B * n) ^ n ≤ N ^ n := Nat.pow_le_pow_left hNlo n
  have hBN : (B * n) ^ n = B ^ n * n ^ n := by rw [Nat.mul_pow]
  exact hleft_le.trans_lt (hright_lt.trans_le (by simpa [hBN] using hBN_le))

private lemma base_two_pow_exp {b D E n : ℕ} (hn_self : n ≤ 2 ^ D)
    (hExp : D + n + 2 * E < b * n) :
    n * (2 ^ n * 4 ^ E) < (2 ^ b) ^ n := by
  have hleft :
      n * (2 ^ n * 4 ^ E) ≤ 2 ^ D * (2 ^ n * 4 ^ E) :=
    Nat.mul_le_mul_right _ hn_self
  have hpow : 2 ^ D * (2 ^ n * 4 ^ E) = 2 ^ (D + n + 2 * E) := by
    rw [four_pow_eq_two_pow_two_mul E]
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have hlt : 2 ^ (D + n + 2 * E) < 2 ^ (b * n) :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) hExp
  have hrhs : 2 ^ (b * n) = (2 ^ b) ^ n := by rw [pow_mul]
  exact hleft.trans_lt (by simpa [hpow, hrhs] using hlt)

private lemma self_le_two_pow_two_mul_div_one_twenty_eight_add_one {n : ℕ}
    (hn : 512 ≤ n) :
    n ≤ 2 ^ (2 * (n / 128 + 1)) := by
  have hself := self_le_four_pow_div_one_twenty_eight_add_one hn
  have hpow : 4 ^ (n / 128 + 1) = 2 ^ (2 * (n / 128 + 1)) :=
    four_pow_eq_two_pow_two_mul (n / 128 + 1)
  rwa [hpow] at hself

private lemma range_3_base_exp {n : ℕ} (hn : 945 ≤ n) :
    n * (2 ^ n * 4 ^ (4 * n / 15)) < 3 ^ n := by
  have hself := self_le_four_pow_div_one_twenty_eight_add_one (by omega : 512 ≤ n)
  refine (Nat.mul_le_mul_right _ hself).trans_lt ?_
  simpa using four_pow_mul_two_pow_mul_four_pow_lt_three_pow_mul_four_pow
    (D := n / 128 + 1) (i := n) (E := 4 * n / 15) (n := 0) (by omega)

private lemma range_4_base_exp {n : ℕ} (hn : 945 ≤ n) :
    n * (2 ^ n * 4 ^ (2 * n / 5)) < 4 ^ n := by
  simpa using
    base_two_pow_exp (b := 2) (D := 2 * (n / 128 + 1)) (E := 2 * n / 5)
      (self_le_two_pow_two_mul_div_one_twenty_eight_add_one (by omega : 512 ≤ n))
      (by omega)

private lemma range_8_base_exp {n : ℕ} (hn : 945 ≤ n) :
    n * (2 ^ n * 4 ^ (3 * n / 4)) < 8 ^ n := by
  simpa using
    base_two_pow_exp (b := 3) (D := 2 * (n / 128 + 1)) (E := 3 * n / 4)
      (self_le_two_pow_two_mul_div_one_twenty_eight_add_one (by omega : 512 ≤ n))
      (by omega)

private lemma range_16_base_exp {n : ℕ} (hn : 945 ≤ n) :
    n * (2 ^ n * 4 ^ n) < 16 ^ n := by
  simpa using
    base_two_pow_exp (b := 4) (D := 2 * (n / 128 + 1)) (E := n)
      (self_le_two_pow_two_mul_div_one_twenty_eight_add_one (by omega : 512 ≤ n))
      (by omega)

private lemma range_64_base_exp {n : ℕ} (hn : 945 ≤ n) :
    n * (2 ^ n * 4 ^ (9 * n / 4)) < 64 ^ n := by
  simpa using
    base_two_pow_exp (b := 6) (D := 2 * (n / 128 + 1)) (E := 9 * n / 4)
      (self_le_two_pow_two_mul_div_one_twenty_eight_add_one (by omega : 512 ≤ n))
      (by omega)

private lemma range_512_base_exp (n : ℕ) :
    n * (2 ^ n * 4 ^ (3 * n)) < 512 ^ n := by
  have hn4 : n < 4 ^ n :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) n)
  have h4 : 4 ^ n = 2 ^ (2 * n) :=
    four_pow_eq_two_pow_two_mul n
  have h43 : 4 ^ (3 * n) = 2 ^ (2 * (3 * n)) :=
    four_pow_eq_two_pow_two_mul (3 * n)
  have h512 : 512 ^ n = 2 ^ (9 * n) := by
    rw [show 512 = 2 ^ 9 by norm_num, ← pow_mul]
  calc
    n * (2 ^ n * 4 ^ (3 * n))
        < 4 ^ n * (2 ^ n * 4 ^ (3 * n)) :=
          Nat.mul_lt_mul_of_pos_right hn4 (by positivity)
    _ = 512 ^ n := by
          rw [h4, h43, h512]
          rw [← pow_add, ← pow_add]
          congr 1
          ring


private lemma sqrt_le_self_of_le_sq_add_self {n N : ℕ} (hNhi : N ≤ n ^ 2 + n) :
    Nat.sqrt N ≤ n := by
  calc
    Nat.sqrt N ≤ Nat.sqrt (n ^ 2 + n) := Nat.sqrt_le_sqrt hNhi
    _ = n := Nat.sqrt_add_eq' n (by omega)

private lemma pow_six_step_of_ten_le {s : ℕ} (hs : 10 ≤ s) :
    (s + 2) ^ 6 ≤ 4 * (s + 1) ^ 6 := by
  have hcube : (s + 2) ^ 3 ≤ 2 * (s + 1) ^ 3 := by
    nlinarith [hs, sq_nonneg (s : ℤ)]
  have hsquare := Nat.pow_le_pow_left hcube 2
  calc
    (s + 2) ^ 6 = ((s + 2) ^ 3) ^ 2 := by ring
    _ ≤ (2 * (s + 1) ^ 3) ^ 2 := hsquare
    _ = 4 * (s + 1) ^ 6 := by ring

private lemma sqrt_succ_pow_six_le_two_pow_two_mul_add_one {s : ℕ} (hs : 10 ≤ s) :
    (s + 1) ^ 6 ≤ 2 ^ (2 * s + 1) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
      calc
        (s + 1 + 1) ^ 6 = (s + 2) ^ 6 := by ring
        _ ≤ 4 * (s + 1) ^ 6 := pow_six_step_of_ten_le hs
        _ ≤ 4 * 2 ^ (2 * s + 1) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (s + 1) + 1) := by
          rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]
          congr 1
          ring

private lemma log_two_le_two_mul_sqrt_nthRoot_three {N : ℕ}
    (hc : 100 ≤ Nat.nthRoot 3 N) :
    Nat.log 2 N ≤ 2 * Nat.sqrt (Nat.nthRoot 3 N) := by
  let c := Nat.nthRoot 3 N
  let s := Nat.sqrt c
  have hs10 : 10 ≤ s := by
    dsimp [s]
    rw [Nat.le_sqrt]
    omega
  have hNlt : N < (c + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by norm_num) N
  have hc_succ : c + 1 ≤ (s + 1) ^ 2 := by
    dsimp [s]
    exact Nat.succ_le_succ_sqrt' c
  have hcube : (c + 1) ^ 3 ≤ (s + 1) ^ 6 := by
    calc
      (c + 1) ^ 3 ≤ ((s + 1) ^ 2) ^ 3 := Nat.pow_le_pow_left hc_succ 3
      _ = (s + 1) ^ 6 := by ring
  have hpow : (c + 1) ^ 3 ≤ 2 ^ (2 * s + 1) :=
    hcube.trans (sqrt_succ_pow_six_le_two_pow_two_mul_add_one hs10)
  have hloglt : Nat.log 2 N < 2 * s + 1 :=
    Nat.log_lt_of_lt_pow' (by omega) (hNlt.trans_le hpow)
  dsimp [c, s] at hloglt ⊢
  omega

private lemma log_two_le_of_nthRoot_lt {N A e : ℕ}
    (hroot : Nat.nthRoot 3 N < A) (hpow : A ^ 3 ≤ 2 ^ e) (he : e ≠ 0) :
    Nat.log 2 N ≤ e - 1 := by
  have hNlt := (Nat.nthRoot_lt_iff (by norm_num : 3 ≠ 0)).mp hroot
  exact Nat.le_sub_one_of_lt (Nat.log_lt_of_lt_pow' he (hNlt.trans_le hpow))

private lemma nthRoot_three_mul_log_le_of_nthRoot_lt {N A e M : ℕ}
    (hroot : Nat.nthRoot 3 N < A) (hpow : A ^ 3 ≤ 2 ^ e) (he : e ≠ 0)
    (hbound : (A - 1) * (e - 1) ≤ M) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ M := by
  exact (Nat.mul_le_mul (Nat.le_sub_one_of_lt hroot)
    (log_two_le_of_nthRoot_lt hroot hpow he)).trans hbound

private lemma nthRoot_three_pow_le_of_le {N M : ℕ} (hNM : N ≤ M) :
    (Nat.nthRoot 3 N) ^ 3 ≤ M :=
  (Nat.pow_nthRoot_le (Or.inl (by norm_num : 3 ≠ 0))).trans hNM

private lemma first_residual_large_root_log_le_two_mul_self {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ n ^ 2 + n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 2 * n := by
  let c := Nat.nthRoot 3 N
  let s := Nat.sqrt c
  have hc3n : c ^ 3 ≤ n ^ 2 + n := by
    simpa [c] using nthRoot_three_pow_le_of_le hNhi
  by_cases hc100lt : c < 100
  · simpa [c] using
      nthRoot_three_mul_log_le_of_nthRoot_lt
        (N := N) (A := 100) (e := 20) (M := 2 * n)
        (by simpa [c] using hc100lt) (by norm_num) (by norm_num) (by omega)
  · have hc100 : 100 ≤ c := by omega
    have hlog : Nat.log 2 N ≤ 2 * s := by
      dsimp [s, c]
      exact log_two_le_two_mul_sqrt_nthRoot_three (N := N) (by simpa [c] using hc100)
    have hs2 : s ^ 2 ≤ c := by
      dsimp [s]
      exact Nat.sqrt_le' c
    have hcs_sq : (c * s) ^ 2 ≤ n ^ 2 + n := by
      calc
        (c * s) ^ 2 = c ^ 2 * s ^ 2 := by ring
        _ ≤ c ^ 2 * c := Nat.mul_le_mul_left (c ^ 2) hs2
        _ = c ^ 3 := by ring
        _ ≤ n ^ 2 + n := hc3n
    have hcsn : c * s ≤ n := by
      simpa [Nat.sqrt_eq'] using
        sqrt_le_self_of_le_sq_add_self (n := n) (N := (c * s) ^ 2) hcs_sq
    calc
      c * Nat.log 2 N ≤ c * (2 * s) := Nat.mul_le_mul_left c hlog
      _ = 2 * (c * s) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hcsn

private lemma first_residual_large_exponent_le_three_mul_self {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ n ^ 2 + n) :
    Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n := by
  have hsqrt : Nat.sqrt N ≤ n := sqrt_le_self_of_le_sq_add_self hNhi
  have hroot_log : Nat.nthRoot 3 N * Nat.log 2 N ≤ 2 * n :=
    first_residual_large_root_log_le_two_mul_self hn hNhi
  omega

private lemma sqrt_le_div_of_sq_mul_le {a M n N : ℕ} (ha : 0 < a)
    (hpoly : a ^ 2 * M ≤ n ^ 2) (hNhi : N ≤ M) :
    Nat.sqrt N ≤ n / a := by
  rw [Nat.le_div_iff_mul_le ha, Nat.mul_comm]
  apply (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp
  rw [Nat.mul_pow]
  exact (Nat.mul_le_mul_left _ ((Nat.sqrt_le' N).trans hNhi)).trans hpoly

/-- **Square root bound on a linear range.** Let $n$ and $N$ be natural numbers with
$900 \le n$ and $N \le 4n$. Then $\lfloor \sqrt{N} \rfloor \le \lfloor n/15 \rfloor$. -/
lemma sqrt_le_div_fifteen_of_le_four_mul {n N : ℕ} (hn : 900 ≤ n)
    (hNhi : N ≤ 4 * n) :
    Nat.sqrt N ≤ n / 15 := by
  exact sqrt_le_div_of_sq_mul_le (a := 15) (M := 4 * n) (by norm_num)
    (by nlinarith [hn]) hNhi

private lemma mul_le_div_of_sq_cube {a b c k l m n : ℕ} (hk : 0 < k) (hb : 0 < b)
    (hl : l ≤ m) (hquad : k * b * m ≤ a * c ^ 2) (hcube : c ^ 3 ≤ k * n) :
    c * l ≤ a * n / b := by
  refine (Nat.mul_le_mul_left c hl).trans ?_
  rw [Nat.le_div_iff_mul_le hb]
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    k * (c * m * b) = k * b * m * c := by ring
    _ ≤ a * c ^ 2 * c := Nat.mul_le_mul_right c hquad
    _ = a * c ^ 3 := by ring
    _ ≤ a * (k * n) := Nat.mul_le_mul_left a hcube
    _ = k * (a * n) := by ring

private lemma nthRoot_three_mul_log_le_one_fifth_of_lt {n N A e m : ℕ}
    (hroot : Nat.nthRoot 3 N < A) (hpow : A ^ 3 ≤ 2 ^ e) (he : e ≠ 0)
    (hpred : e - 1 ≤ m)
    (hquad : 20 * m ≤ (Nat.nthRoot 3 N) ^ 2)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 4 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ n / 5 := by
  have hlog := (log_two_le_of_nthRoot_lt hroot hpow he).trans hpred
  simpa only [one_mul] using mul_le_div_of_sq_cube (a := 1) (by norm_num : 0 < 4)
    (by norm_num : 0 < 5) hlog (by simpa only [one_mul] using hquad) hc3n

private lemma nthRoot_three_mul_log_le_one_fifth_of_nthRoot_ge
    {n N : ℕ} (hroot : 100 ≤ Nat.nthRoot 3 N)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 4 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ n / 5 := by
  let c := Nat.nthRoot 3 N
  let s := Nat.sqrt c
  have hlog := log_two_le_two_mul_sqrt_nthRoot_three hroot
  have h40 : 40 * s ≤ c ^ 2 := by
    calc
      40 * s ≤ c * s := Nat.mul_le_mul_right s (by omega)
      _ ≤ c * c := Nat.mul_le_mul_left c (Nat.sqrt_le_self c)
      _ = c ^ 2 := by ring
  dsimp [s, c] at h40
  simpa only [one_mul] using mul_le_div_of_sq_cube (a := 1) (by norm_num : 0 < 4)
    (by norm_num : 0 < 5) hlog (by omega) hc3n

private lemma nthRoot_three_mul_log_le_one_fifth_of_ge_sixteen
    {n N : ℕ} (hroot16 : 16 ≤ Nat.nthRoot 3 N)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 4 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ n / 5 := by
  let c := Nat.nthRoot 3 N
  have hc16 : 16 ≤ c := by simpa [c] using hroot16
  by_cases hc20lt : c < 20
  · simpa [c] using
      nthRoot_three_mul_log_le_one_fifth_of_lt
        (N := N) (A := 20) (e := 13) (m := 12)
        (by simpa [c] using hc20lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [hc16]) (by simpa [c] using hc3n)
  by_cases hc32lt : c < 32
  · simpa [c] using
      nthRoot_three_mul_log_le_one_fifth_of_lt
        (N := N) (A := 32) (e := 15) (m := 14)
        (by simpa [c] using hc32lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [Nat.le_of_not_gt hc20lt]) (by simpa [c] using hc3n)
  by_cases hc64lt : c < 64
  · simpa [c] using
      nthRoot_three_mul_log_le_one_fifth_of_lt
        (N := N) (A := 64) (e := 18) (m := 17)
        (by simpa [c] using hc64lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [Nat.le_of_not_gt hc32lt]) (by simpa [c] using hc3n)
  by_cases hc100lt : c < 100
  · simpa [c] using
      nthRoot_three_mul_log_le_one_fifth_of_lt
        (N := N) (A := 100) (e := 20) (m := 19)
        (by simpa [c] using hc100lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [Nat.le_of_not_gt hc64lt]) (by simpa [c] using hc3n)
  have hc100 : 100 ≤ c := by omega
  simpa [c] using
    nthRoot_three_mul_log_le_one_fifth_of_nthRoot_ge
      (N := N) (n := n) (by simpa [c] using hc100) (by simpa [c] using hc3n)

/-- **Cube root times logarithm on a linear range.** Let $n$ and $N$ be natural numbers with
$945 \le n$ and $N \le 4n$. Then $\lfloor N^{1/3} \rfloor \cdot \lfloor \log_2 N \rfloor \le
\lfloor n/5 \rfloor$, where $\lfloor \log_2 N \rfloor$ is read as $0$ when $N = 0$. -/
lemma nthRoot_three_mul_log_le_one_fifth_of_le_four_mul {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ 4 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ n / 5 := by
  let c := Nat.nthRoot 3 N
  have hc3n : c ^ 3 ≤ 4 * n := by
    simpa [c] using nthRoot_three_pow_le_of_le hNhi
  by_cases hc16lt : c < 16
  · simpa [c] using
      nthRoot_three_mul_log_le_of_nthRoot_lt
        (N := N) (A := 16) (e := 12) (M := n / 5)
        (by simpa [c] using hc16lt) (by norm_num) (by norm_num) (by omega)
  exact nthRoot_three_mul_log_le_one_fifth_of_ge_sixteen
    (by simpa [c] using Nat.le_of_not_gt hc16lt) (by simpa [c] using hc3n)

private lemma first_residual_large_exponent_le_four_fifteenths {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ 4 * n) :
    Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N ≤ 4 * n / 15 := by
  have hsqrt : Nat.sqrt N ≤ n / 15 :=
    sqrt_le_div_fifteen_of_le_four_mul (by omega : 900 ≤ n) hNhi
  have hroot_log : Nat.nthRoot 3 N * Nat.log 2 N ≤ n / 5 :=
    nthRoot_three_mul_log_le_one_fifth_of_le_four_mul hn hNhi
  omega


private lemma sqrt_le_div_ten_of_le_eight_mul {n N : ℕ} (hn : 800 ≤ n)
    (hNhi : N ≤ 8 * n) :
    Nat.sqrt N ≤ n / 10 := by
  exact sqrt_le_div_of_sq_mul_le (a := 10) (M := 8 * n) (by norm_num)
    (by nlinarith [hn]) hNhi

private lemma cube_succ_le_two_pow_three_mul_div_four_add_one {c : ℕ} (hc : 15 ≤ c) :
    (c + 1) ^ 3 ≤ 2 ^ (3 * c / 4 + 1) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    by_cases hsmall : c < 19
    · interval_cases c <;> norm_num
    · have hc19 : 19 ≤ c := by omega
      have hprev15 : 15 ≤ c - 4 := by omega
      have hprev := ih (c - 4) (by omega) hprev15
      have hpoly : (c + 1) ^ 3 ≤ 8 * ((c - 4) + 1) ^ 3 := by
        have hsub : (c - 4) + 1 = c - 3 := by omega
        calc
          (c + 1) ^ 3 ≤ (2 * (c - 3)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 8 * (c - 3) ^ 3 := by ring
          _ = 8 * ((c - 4) + 1) ^ 3 := by rw [hsub]
      have hpow : 8 * 2 ^ (3 * (c - 4) / 4 + 1) = 2 ^ (3 * c / 4 + 1) := by
        have hdiv : 3 * c / 4 = 3 * (c - 4) / 4 + 3 := by omega
        rw [hdiv, show 8 = 2 ^ 3 by norm_num, ← pow_add]
        congr 1
        ring
      exact hpoly.trans (by simpa [hpow] using Nat.mul_le_mul_left 8 hprev)

private lemma log_two_le_three_mul_nthRoot_three_div_four {N : ℕ}
    (hc : 15 ≤ Nat.nthRoot 3 N) :
    Nat.log 2 N ≤ 3 * Nat.nthRoot 3 N / 4 := by
  let c := Nat.nthRoot 3 N
  have hNlt : N < (c + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by norm_num) N
  have hcube : (c + 1) ^ 3 ≤ 2 ^ (3 * c / 4 + 1) :=
    cube_succ_le_two_pow_three_mul_div_four_add_one (by simpa [c] using hc)
  have hloglt : Nat.log 2 N < 3 * c / 4 + 1 :=
    Nat.log_lt_of_lt_pow' (by omega) (hNlt.trans_le hcube)
  dsimp [c] at hloglt ⊢
  omega

private lemma mul_three_mul_div_four_le_mul_div_of_scaled_sq {a b c n : ℕ}
    (hb : 0 < b) (hsq : 3 * b * c ^ 2 ≤ 4 * (a * n)) :
    c * (3 * c / 4) ≤ a * n / b := by
  have hdivmul : 4 * (3 * c / 4) ≤ 3 * c := Nat.mul_div_le _ _
  rw [Nat.le_div_iff_mul_le hb]
  apply Nat.le_of_mul_le_mul_left (c := 4)
  · calc
      4 * (c * (3 * c / 4) * b) = b * c * (4 * (3 * c / 4)) := by ring
      _ ≤ b * c * (3 * c) := Nat.mul_le_mul_left (b * c) hdivmul
      _ = 3 * b * c ^ 2 := by ring
      _ ≤ 4 * (a * n) := hsq
  · norm_num

private lemma nthRoot_three_mul_log_le_mul_div_of_scaled_sq {a b n N : ℕ}
    (hroot : 15 ≤ Nat.nthRoot 3 N) (hb : 0 < b)
    (hsq : 3 * b * (Nat.nthRoot 3 N) ^ 2 ≤ 4 * (a * n)) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ a * n / b := by
  let c := Nat.nthRoot 3 N
  have hlog : Nat.log 2 N ≤ 3 * c / 4 := by
    dsimp [c]
    exact log_two_le_three_mul_nthRoot_three_div_four (N := N) (by simpa [c] using hroot)
  calc
    c * Nat.log 2 N ≤ c * (3 * c / 4) := Nat.mul_le_mul_left c hlog
    _ ≤ a * n / b := mul_three_mul_div_four_le_mul_div_of_scaled_sq
      (a := a) (b := b) hb (by simpa [c] using hsq)

private lemma mul_sq_le_of_cube_le {c k M : ℕ} (hk : k ≤ c) (hc : c ^ 3 ≤ M) :
    k * c ^ 2 ≤ M := by
  calc
    k * c ^ 2 ≤ c * c ^ 2 := Nat.mul_le_mul_right _ hk
    _ = c ^ 3 := Nat.pow_succ'.symm
    _ ≤ M := hc

private lemma root_log_le_three_mul_div_of_mul_le {b n N : ℕ}
    (hn : 945 ≤ n) (hb : 0 < b) (hb10 : b ≤ 10) (hN : b * N ≤ 80 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / b := by
  by_cases hc : Nat.nthRoot 3 N < 20
  · exact nthRoot_three_mul_log_le_of_nthRoot_lt (e := 13) hc (by norm_num) (by norm_num)
      ((Nat.le_div_iff_mul_le hb).2 (by omega))
  have hsq := mul_sq_le_of_cube_le (Nat.le_of_not_gt hc) (nthRoot_three_pow_le_of_le le_rfl)
  have hscaled := (Nat.mul_le_mul_left b hsq).trans hN
  rw [Nat.mul_left_comm] at hscaled
  apply nthRoot_three_mul_log_le_mul_div_of_scaled_sq (by omega) hb
  rw [Nat.mul_assoc 3]
  omega

private lemma first_residual_large_exponent_le_two_fifths {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ 8 * n) :
    Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N ≤ 2 * n / 5 := by
  have hsqrt : Nat.sqrt N ≤ n / 10 :=
    sqrt_le_div_ten_of_le_eight_mul (by omega : 800 ≤ n) hNhi
  have hroot_log : Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 10 :=
    root_log_le_three_mul_div_of_mul_le hn (by norm_num) le_rfl (by omega)
  omega


private lemma sqrt_le_div_seven_of_le_sixteen_mul {n N : ℕ} (hn : 784 ≤ n)
    (hNhi : N ≤ 16 * n) :
    Nat.sqrt N ≤ n / 7 := by
  exact sqrt_le_div_of_sq_mul_le (a := 7) (M := 16 * n) (by norm_num)
    (by nlinarith [hn]) hNhi

private lemma first_residual_large_exponent_le_three_fourths {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ 16 * n) :
    Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 4 := by
  have hsqrt : Nat.sqrt N ≤ n / 7 :=
    sqrt_le_div_seven_of_le_sixteen_mul (by omega : 784 ≤ n) hNhi
  have hroot_log : Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 5 :=
    root_log_le_three_mul_div_of_mul_le hn (by norm_num) (by norm_num) (by omega)
  omega


private lemma sqrt_le_div_three_of_le_sixty_four_mul {n N : ℕ} (hn : 576 ≤ n)
    (hNhi : N ≤ 64 * n) :
    Nat.sqrt N ≤ n / 3 := by
  exact sqrt_le_div_of_sq_mul_le (a := 3) (M := 64 * n) (by norm_num)
    (by nlinarith [hn]) hNhi

private lemma nthRoot_three_mul_log_le_two_thirds_of_lt {n N A e m : ℕ}
    (hroot : Nat.nthRoot 3 N < A) (hpow : A ^ 3 ≤ 2 ^ e) (he : e ≠ 0)
    (hpred : e - 1 ≤ m)
    (hquad : 96 * m ≤ (Nat.nthRoot 3 N) ^ 2)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 64 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 2 * n / 3 := by
  have hlog := (log_two_le_of_nthRoot_lt hroot hpow he).trans hpred
  exact mul_le_div_of_sq_cube (by norm_num : 0 < 64) (by norm_num) hlog (by omega) hc3n

private lemma nthRoot_three_mul_log_le_two_thirds_of_nthRoot_ge
    {n N : ℕ} (hroot : 72 ≤ Nat.nthRoot 3 N)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 64 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 2 * n / 3 := by
  have hsq := mul_sq_le_of_cube_le hroot hc3n
  exact nthRoot_three_mul_log_le_mul_div_of_scaled_sq (a := 2) (b := 3)
    (by omega) (by norm_num) (by omega)

private lemma first_residual_large_root_log_le_two_thirds_of_le_sixty_four_mul {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ 64 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 2 * n / 3 := by
  let c := Nat.nthRoot 3 N
  have hc3n : c ^ 3 ≤ 64 * n := by
    simpa [c] using nthRoot_three_pow_le_of_le hNhi
  by_cases hc40lt : c < 40
  · simpa [c] using
      nthRoot_three_mul_log_le_of_nthRoot_lt
        (N := N) (A := 40) (e := 16) (M := 2 * n / 3)
        (by simpa [c] using hc40lt) (by norm_num) (by norm_num) (by omega)
  by_cases hc42lt : c < 42
  · simpa [c] using
      nthRoot_three_mul_log_le_two_thirds_of_lt
        (N := N) (A := 42) (e := 17) (m := 16)
        (by simpa [c] using hc42lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [Nat.le_of_not_gt hc40lt]) (by simpa [c] using hc3n)
  by_cases hc72lt : c < 72
  · simpa [c] using
      nthRoot_three_mul_log_le_two_thirds_of_lt
        (N := N) (A := 72) (e := 19) (m := 18)
        (by simpa [c] using hc72lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [Nat.le_of_not_gt hc42lt]) (by simpa [c] using hc3n)
  · have hc72 : 72 ≤ c := by omega
    simpa [c] using
      nthRoot_three_mul_log_le_two_thirds_of_nthRoot_ge
        (N := N) (n := n) (by simpa [c] using hc72) (by simpa [c] using hc3n)

private lemma first_residual_large_exponent_le_self {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ 64 * n) :
    Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N ≤ n := by
  have hsqrt : Nat.sqrt N ≤ n / 3 :=
    sqrt_le_div_three_of_le_sixty_four_mul (by omega : 576 ≤ n) hNhi
  have hroot_log : Nat.nthRoot 3 N * Nat.log 2 N ≤ 2 * n / 3 :=
    first_residual_large_root_log_le_two_thirds_of_le_sixty_four_mul hn hNhi
  omega


private lemma sqrt_le_three_mul_div_four_of_le_five_twelve_mul {n N : ℕ} (hn : 911 ≤ n)
    (hNhi : N ≤ 512 * n) :
    Nat.sqrt N ≤ 3 * n / 4 := by
  exact sqrt_le_div_of_sq_mul_le (a := 4) (M := 512 * n) (by norm_num)
    (by nlinarith [hn]) hNhi

private lemma nthRoot_three_mul_log_le_three_halves_of_lt {n N A e m : ℕ}
    (hroot : Nat.nthRoot 3 N < A) (hpow : A ^ 3 ≤ 2 ^ e) (he : e ≠ 0)
    (hpred : e - 1 ≤ m)
    (hquad : 1024 * m ≤ 3 * (Nat.nthRoot 3 N) ^ 2)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 512 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 2 := by
  have hlog := (log_two_le_of_nthRoot_lt hroot hpow he).trans hpred
  exact mul_le_div_of_sq_cube (by norm_num : 0 < 512) (by norm_num) hlog hquad hc3n

private lemma nthRoot_three_sq_le_two_mul_of_ge_two_fifty_six
    {n N : ℕ} (hroot : 256 ≤ Nat.nthRoot 3 N)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 512 * n) :
    (Nat.nthRoot 3 N) ^ 2 ≤ 2 * n := by
  have hsq := mul_sq_le_of_cube_le hroot hc3n
  omega

private lemma nthRoot_three_mul_log_le_three_halves_of_sq_le
    {n N : ℕ} (hroot : 15 ≤ Nat.nthRoot 3 N)
    (hsq : (Nat.nthRoot 3 N) ^ 2 ≤ 2 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 2 := by
  exact nthRoot_three_mul_log_le_mul_div_of_scaled_sq (a := 3) (b := 2) (n := n)
    (N := N) hroot (by norm_num) (by nlinarith [hsq])

private lemma nthRoot_three_mul_log_le_three_halves_of_lt_eighty_one
    {n N : ℕ} (hroot79 : 79 ≤ Nat.nthRoot 3 N)
    (hroot81 : Nat.nthRoot 3 N < 81)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 512 * n) (hNhi : N ≤ 512 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 2 := by
  let c := Nat.nthRoot 3 N
  by_cases hNpow19 : N < 2 ^ 19
  · have hloglt : Nat.log 2 N < 19 := Nat.log_lt_of_lt_pow' (by norm_num) hNpow19
    have hLle : Nat.log 2 N ≤ 18 := by omega
    exact mul_le_div_of_sq_cube (by norm_num : 0 < 512) (by norm_num) hLle
      (by nlinarith [hroot79]) hc3n
  · have hn1024 : 1024 ≤ n := by nlinarith [Nat.le_of_not_gt hNpow19, hNhi]
    simpa [c] using
      nthRoot_three_mul_log_le_of_nthRoot_lt
        (N := N) (A := 81) (e := 20) (M := 3 * n / 2)
        (by simpa [c] using hroot81) (by norm_num) (by norm_num) (by omega)

private lemma nthRoot_three_mul_log_le_three_halves_of_ge_seventy_nine
    {n N : ℕ} (hroot79 : 79 ≤ Nat.nthRoot 3 N)
    (hc3n : (Nat.nthRoot 3 N) ^ 3 ≤ 512 * n) (hNhi : N ≤ 512 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 2 := by
  let c := Nat.nthRoot 3 N
  have hc79 : 79 ≤ c := by simpa [c] using hroot79
  by_cases hc81lt : c < 81
  · simpa [c] using
      nthRoot_three_mul_log_le_three_halves_of_lt_eighty_one
        (N := N) (n := n) (by simpa [c] using hc79)
        (by simpa [c] using hc81lt) (by simpa [c] using hc3n) hNhi
  by_cases hc91lt : c < 91
  · simpa [c] using
      nthRoot_three_mul_log_le_three_halves_of_lt
        (N := N) (A := 91) (e := 20) (m := 19)
        (by simpa [c] using hc91lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [Nat.le_of_not_gt hc81lt]) (by simpa [c] using hc3n)
  by_cases hc128lt : c < 128
  · simpa [c] using
      nthRoot_three_mul_log_le_three_halves_of_lt
        (N := N) (A := 128) (e := 21) (m := 20)
        (by simpa [c] using hc128lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [Nat.le_of_not_gt hc91lt]) (by simpa [c] using hc3n)
  by_cases hc256lt : c < 256
  · simpa [c] using
      nthRoot_three_mul_log_le_three_halves_of_lt
        (N := N) (A := 256) (e := 24) (m := 23)
        (by simpa [c] using hc256lt) (by norm_num) (by norm_num) (by omega)
        (by nlinarith [Nat.le_of_not_gt hc128lt]) (by simpa [c] using hc3n)
  have hc256 : 256 ≤ c := by omega
  simpa [c] using
    nthRoot_three_mul_log_le_three_halves_of_sq_le
      (N := N) (n := n) (by simpa [c] using (by omega : 15 ≤ c))
      (nthRoot_three_sq_le_two_mul_of_ge_two_fifty_six
        (N := N) (n := n) (by simpa [c] using hc256) (by simpa [c] using hc3n))

private lemma first_residual_large_root_log_le_three_halves_of_le_five_twelve_mul
    {n N : ℕ} (hn : 945 ≤ n) (hNhi : N ≤ 512 * n) :
    Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 2 := by
  let c := Nat.nthRoot 3 N
  have hc3n : c ^ 3 ≤ 512 * n := by
    simpa [c] using nthRoot_three_pow_le_of_le hNhi
  by_cases hc79lt : c < 79
  · simpa [c] using
      nthRoot_three_mul_log_le_of_nthRoot_lt
        (N := N) (A := 79) (e := 19) (M := 3 * n / 2)
        (by simpa [c] using hc79lt) (by norm_num) (by norm_num) (by omega)
  exact nthRoot_three_mul_log_le_three_halves_of_ge_seventy_nine
    (by simpa [c] using Nat.le_of_not_gt hc79lt) (by simpa [c] using hc3n) hNhi

private lemma first_residual_large_exponent_le_nine_fourths {n N : ℕ}
    (hn : 945 ≤ n) (hNhi : N ≤ 512 * n) :
    Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N ≤ 9 * n / 4 := by
  have hsqrt : Nat.sqrt N ≤ 3 * n / 4 :=
    sqrt_le_three_mul_div_four_of_le_five_twelve_mul (by omega : 911 ≤ n) hNhi
  have hroot_log : Nat.nthRoot 3 N * Nat.log 2 N ≤ 3 * n / 2 :=
    first_residual_large_root_log_le_three_halves_of_le_five_twelve_mul hn hNhi
  omega

/-! ### Range dispatch -/

private lemma first_residual_large_cancelled_bound_range_3_4 {n N : ℕ}
    (hn : 945 ≤ n) (hNlo : 3 * n ≤ N) (hNhi : N ≤ 4 * n) :
    n * (2 ^ n * (n ^ n *
      4 ^ (Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N))) < N ^ n := by
  exact cancelled_bound_of_base_pow_exponent_cap_le (B := 3) (E := 4 * n / 15)
    (by omega) hNlo (first_residual_large_exponent_le_four_fifteenths hn hNhi)
    (range_3_base_exp hn)

private lemma first_residual_large_cancelled_bound_range_4_8 {n N : ℕ}
    (hn : 945 ≤ n) (hNlo : 4 * n < N) (hNhi : N ≤ 8 * n) :
    n * (2 ^ n * (n ^ n *
      4 ^ (Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N))) < N ^ n := by
  exact cancelled_bound_of_base_pow_exponent_cap_le (B := 4) (E := 2 * n / 5) (by omega)
    hNlo.le (first_residual_large_exponent_le_two_fifths hn hNhi) (range_4_base_exp hn)

private lemma first_residual_large_cancelled_bound_range_8_16 {n N : ℕ}
    (hn : 945 ≤ n) (hNlo : 8 * n < N) (hNhi : N ≤ 16 * n) :
    n * (2 ^ n * (n ^ n *
      4 ^ (Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N))) < N ^ n := by
  exact cancelled_bound_of_base_pow_exponent_cap_le (B := 8) (E := 3 * n / 4) (by omega)
    hNlo.le (first_residual_large_exponent_le_three_fourths hn hNhi) (range_8_base_exp hn)

private lemma first_residual_large_cancelled_bound_range_16_64 {n N : ℕ}
    (hn : 945 ≤ n) (hNlo : 16 * n < N) (hNhi : N ≤ 64 * n) :
    n * (2 ^ n * (n ^ n *
      4 ^ (Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N))) < N ^ n := by
  exact cancelled_bound_of_base_pow_exponent_cap_le (B := 16) (E := n) (by omega)
    hNlo.le (first_residual_large_exponent_le_self hn hNhi) (range_16_base_exp hn)

private lemma first_residual_large_cancelled_bound_range_64_512 {n N : ℕ}
    (hn : 945 ≤ n) (hNlo : 64 * n < N) (hNhi : N ≤ 512 * n) :
    n * (2 ^ n * (n ^ n *
      4 ^ (Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N))) < N ^ n := by
  exact cancelled_bound_of_base_pow_exponent_cap_le (B := 64) (E := 9 * n / 4) (by omega)
    hNlo.le (first_residual_large_exponent_le_nine_fourths hn hNhi) (range_64_base_exp hn)

private lemma first_residual_large_cancelled_bound_range_512 {n N : ℕ}
    (hn : 945 ≤ n) (hNlo : 512 * n < N) (hNhi : N ≤ n ^ 2 + n) :
    n * (2 ^ n * (n ^ n *
      4 ^ (Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N))) < N ^ n := by
  exact cancelled_bound_of_base_pow_exponent_cap_le (B := 512) (E := 3 * n) (by omega)
    hNlo.le (first_residual_large_exponent_le_three_mul_self hn hNhi) (range_512_base_exp n)

private lemma first_residual_large_cancelled_bound {n N : ℕ}
    (hn : 945 ≤ n) (hNlo : 3 * n ≤ N) (hNhi : N ≤ n ^ 2 + n) :
    n * (2 ^ n * (n ^ n *
      4 ^ (Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N))) < N ^ n := by
  by_cases hN4 : N ≤ 4 * n
  · exact first_residual_large_cancelled_bound_range_3_4 hn hNlo hN4
  by_cases hN8 : N ≤ 8 * n
  · exact first_residual_large_cancelled_bound_range_4_8 hn (by omega) hN8
  by_cases hN16 : N ≤ 16 * n
  · exact first_residual_large_cancelled_bound_range_8_16 hn (by omega) hN16
  by_cases hN64 : N ≤ 64 * n
  · exact first_residual_large_cancelled_bound_range_16_64 hn (by omega) hN64
  by_cases hN512 : N ≤ 512 * n
  · exact first_residual_large_cancelled_bound_range_64_512 hn (by omega) hN512
  exact first_residual_large_cancelled_bound_range_512 hn (by omega) hNhi

/-- **Scaled ternary bound for the first residual estimate.** Let $n$ and $N$ be natural numbers
with $945 \le n$ and $3n \le N \le n^2 + n$. Then
$$
n \cdot 2^{n} \cdot (3n)^{n} \cdot 4^{n + \lfloor \sqrt{N} \rfloor + \lfloor N^{1/3} \rfloor
\lfloor \log_2 N \rfloor} < 3^{n} \cdot 4^{n} \cdot N^{n}.
$$
-/
lemma first_residual_large_scaled_ternary_bound {n N : ℕ}
    (hn : 945 ≤ n) (hNlo : 3 * n ≤ N) (hNhi : N ≤ n ^ 2 + n) :
    n * (2 ^ n * ((3 * n) ^ n *
      4 ^ (n + Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N))) <
      3 ^ n * 4 ^ n * N ^ n := by
  simpa [Nat.add_assoc] using
    scaled_ternary_bound_of_cancelled (n := n) (N := N)
      (A := Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N)
      (first_residual_large_cancelled_bound hn hNlo hNhi)

end Internal
end Nat.SylvesterSchur
