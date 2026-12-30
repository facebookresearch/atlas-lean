/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

private theorem touchard_catalan_rec (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := Nat.succ_mul_centralBinom_succ n
  have h3 := succ_mul_catalan_eq_centralBinom n
  have key : (n + 1) * ((n + 2) * catalan (n + 1))
      = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    linear_combination h2 + (n + 1) * h1 - 2 * (2 * n + 1) * h3
  exact mul_left_cancel₀ (by omega : n + 1 ≠ 0) key

private theorem catalan_step_Q (k : ℕ) :
    (catalan (k + 1) : ℚ) = (2 * (k : ℚ) + 1) / (k + 2) * 2 * catalan k := by
  have h : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * catalan k := by
    exact_mod_cast touchard_catalan_rec k
  field_simp
  linear_combination h

-- The ratio of consecutive binomial coefficients, over `ℚ` so that `k ≤ n` is not needed.
private theorem touchard_choose_succ (n k : ℕ) :
    (n.choose (k + 1) : ℚ) * (k + 1) = n.choose k * (n - k) := by
  rcases le_or_gt k n with h | h
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq n k
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans k.lt_succ_self)]

-- The Touchard sum over any range that contains its support, proved by creative telescoping.
open Finset in
private theorem touchard_div_pow (k n : ℕ) (hkn : k ≤ n) :
    (catalan (k + 1) : ℚ) / 2 ^ k =
      ∑ j ∈ range (n / 2 + 1), (k.choose (2 * j) : ℚ) * (catalan j : ℚ) / 2 ^ (2 * j) := by
  induction k with
  | zero => simp [sum_range_succ', mul_add_one]
  | succ k ih =>
    set F : ℕ → ℕ → ℚ := fun m j => (m.choose (2 * j) : ℚ) * (catalan j : ℚ) / 2 ^ (2 * j) with hF
    have hDown (j : ℕ) : ((k : ℚ) + 1) * F k j = (k + 1 - 2 * j) * F (k + 1) j := by
      have h1 := touchard_choose_succ k (2 * j)
      have h2 : ((k + 1).choose (2 * j + 1) : ℚ) * (2 * j + 1) = (k + 1) * k.choose (2 * j) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq k (2 * j)).symm
      have h3 := touchard_choose_succ (k + 1) (2 * j)
      push_cast at h3
      simp only [hF]
      linear_combination (catalan j : ℚ) / 2 ^ (2 * j) * (h3 - h2)
    have hUp (j : ℕ) : 4 * ((j : ℚ) + 1) * (j + 2) * F (k + 1) (j + 1) =
        (k + 1 - 2 * j) * (k - 2 * j) * F (k + 1) j := by
      have h1 := touchard_choose_succ (k + 1) (2 * j)
      have h2 := touchard_choose_succ (k + 1) (2 * j + 1)
      have h3 : ((j : ℚ) + 2) * catalan (j + 1) = 2 * (2 * j + 1) * catalan j := by
        exact_mod_cast touchard_catalan_rec j
      push_cast at h1 h2
      simp only [hF, mul_add_one, pow_add]
      field_simp
      linear_combination 4 * ((j : ℚ) + 1) * (k + 1).choose (2 * j + 2) * h3 +
        4 * (catalan j : ℚ) * ((2 * j + 1) * h2 + (k - 2 * j) * h1)
    have hsum : ((k : ℚ) + 1) * ((k + 3) * ∑ j ∈ range (n / 2 + 1), F (k + 1) j -
        (2 * k + 3) * ∑ j ∈ range (n / 2 + 1), F k j) = 0 := by
      have h := sum_range_sub (fun j : ℕ => -4 * (j : ℚ) * (j + 1) * F (k + 1) j) (n / 2 + 1)
      have hlast : F (k + 1) (n / 2 + 1) = 0 := by
        simp [hF, Nat.choose_eq_zero_of_lt (by omega : k + 1 < 2 * (n / 2 + 1))]
      simp only [hlast, Nat.cast_zero, mul_zero, zero_mul, sub_zero] at h
      rw [← h, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      linear_combination hUp j - (2 * (k : ℚ) + 3) * hDown j
    have hrec := (mul_eq_zero.mp hsum).resolve_left (by positivity)
    rw [← ih (by omega)] at hrec
    refine mul_left_cancel₀ (by positivity : (k : ℚ) + 3 ≠ 0) ?_
    rw [sub_eq_zero.mp hrec, catalan_step_Q (k + 1), pow_succ]
    push_cast
    field_simp
    ring

/-- **Touchard's Catalan identity.** For every natural number $n$, writing
$C_k = \binom{2k}{k}/(k+1)$ for the $k$-th Catalan number,
$$C_{n+1} = \sum_{i=0}^{\lfloor n/2 \rfloor} \binom{n}{2i} 2^{n-2i} C_i.$$

Proves `Wanted` entry `touchard_catalan_identity`.

Source: https://cs.uwaterloo.ca/journals/JIS/VOL20/Dershowitz/dersh3.tex, lines 274-277.
Grounded record `jis_grounded_8d6801e19f84ccd671cecd8e`, concept
`jis_dep_66a308b917e737cb196c1412`. File SHA-256
`f34deece6b6101298cf0abee4c3e12577a8a7db55afe76325aef6447839e0646`, exact span SHA-256
`ba2f60f14652718c971cd41bf7b6a3f069a5e835bad930bd72a403a07d400f25`. A second JIS source
prints the finite upper bound as `floor(n/2)`.
-/
theorem touchard_catalan_identity (n : Nat) :
    catalan (n + 1) =
      (Finset.range (n / 2 + 1)).sum
        (fun i => catalan i * 2 ^ (n - 2 * i) * Nat.choose n (2 * i)) := by
  have h := touchard_div_pow n n le_rfl
  rw [div_eq_iff (by positivity), Finset.sum_mul] at h
  have h' : (catalan (n + 1) : ℚ) = ((Finset.range (n / 2 + 1)).sum
      (fun i => catalan i * 2 ^ (n - 2 * i) * Nat.choose n (2 * i)) : ℕ) := by
    rw [h, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : 2 * i ≤ n := by have := Finset.mem_range.mp hi; omega
    push_cast
    rw [pow_sub₀ _ (by norm_num : (2 : ℚ) ≠ 0) hle]
    field_simp
  exact_mod_cast h'

open Finset in
private theorem catalan_binomial_column (n s : ℕ) (hs : s ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * k.choose s =
      (n.choose s : ℚ) * 2 ^ (n - s) := by
  rw [show n + 1 = s + (n - s + 1) by omega, sum_range_add]
  have zeroPart : ∑ k ∈ range s, (n.choose k : ℚ) * k.choose s = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk), Nat.cast_zero, mul_zero]
  rw [zeroPart, zero_add]
  have hsum : ∑ k ∈ range (n - s + 1), ((n - s).choose k : ℚ) = 2 ^ (n - s) := by
    exact_mod_cast Nat.sum_range_choose (n - s)
  rw [← hsum, mul_sum]
  apply sum_congr rfl
  intro k _
  have h := Nat.choose_mul (n := n) (k := s + k) (s := s) (by omega)
  rw [show s + k - s = k by omega] at h
  exact_mod_cast h

open Finset in
/-- **Binomial transform of weighted Catalan numbers.** Write $C_m = \binom{2m}{m}/(m+1)$ for the
$m$-th Catalan number. For every natural number $n$,
$$\sum_{k=0}^{n} \binom{n}{k} \frac{2k+1}{k+2} \cdot \frac{2}{2^k} C_k =
\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{2^n}{2^{4k}} C_k.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 5 (`integers-2026-A19-prop-5`). -/
public theorem sum_choose_two_mul_add_one_div_catalan (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (2 * k + 1) / (k + 2) * 2 / 2 ^ k * catalan k =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * 2 ^ n / 2 ^ (4 * k) * catalan k := by
  calc
    _ = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * ((catalan (k + 1) : ℚ) / 2 ^ k) := by
      apply sum_congr rfl
      intro k _
      rw [catalan_step_Q]
      ring
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n / 2 + 1),
        ((n.choose k : ℚ) * k.choose (2 * j)) * ((catalan j : ℚ) / 2 ^ (2 * j)) := by
      apply sum_congr rfl
      intro k hk
      rw [touchard_div_pow k n (by simpa using hk), mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have hle : 2 * j ≤ n := by have := mem_range.mp hj; omega
      rw [← sum_mul, catalan_binomial_column n (2 * j) hle,
        pow_sub₀ _ (by norm_num : (2 : ℚ) ≠ 0) hle,
        show 4 * j = 2 * j + 2 * j by omega, pow_add]
      field_simp

open Finset in
private def weightedBinomial (x : ℚ) (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℚ) * x ^ (n - k) * a k

open Finset in
private theorem weightedBinomial_comp (x y : ℚ) (a : ℕ → ℚ) (n : ℕ) :
    weightedBinomial x (weightedBinomial y a) n = weightedBinomial (x + y) a n := by
  -- Swap the two sums over `i ≤ k ≤ n` so that the inner sum is a binomial expansion.
  simp only [weightedBinomial, mul_sum]
  have hswap := sum_Ico_Ico_comm 0 (n + 1) (fun i k =>
    (n.choose k : ℚ) * x ^ (n - k) * ((k.choose i : ℚ) * y ^ (k - i) * a i))
  simp only [Nat.Ico_zero_eq_range] at hswap
  rw [← hswap]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by simpa using mem_range.mp hi
  rw [sum_Ico_eq_sum_range, show n + 1 - i = n - i + 1 by omega, add_comm x y,
    add_pow, mul_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hchoose : (n.choose (i + j) : ℚ) * ((i + j).choose i : ℚ) =
      (n.choose i : ℚ) * ((n - i).choose j : ℚ) := by
    exact_mod_cast (Nat.choose_mul (n := n) (Nat.le_add_right i j)).trans
      (by rw [Nat.add_sub_cancel_left])
  rw [show n - (i + j) = n - i - j by omega, Nat.add_sub_cancel_left]
  linear_combination (x ^ (n - i - j) * y ^ j * a i) * hchoose

private def evenCatalan (k : ℕ) : ℚ := if k % 2 = 0 then catalan (k / 2) else 0

open Finset in
private theorem weightedBinomial_evenCatalan (x : ℚ) (n : ℕ) :
    weightedBinomial x evenCatalan n =
      ∑ i ∈ range (n / 2 + 1), (n.choose (2 * i) : ℚ) * x ^ (n - 2 * i) * catalan i := by
  simp only [weightedBinomial, evenCatalan, mul_ite, mul_zero, ← sum_filter]
  symm
  refine sum_nbij' (fun i => 2 * i) (fun k => k / 2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range, mem_filter] at hi ⊢
    exact ⟨by omega, by omega⟩
  · intro k hk
    simp only [mem_range, mem_filter] at hk ⊢
    omega
  · intro i _
    omega
  · intro k hk
    simp only [mem_filter] at hk
    omega
  · intro i _
    rw [show 2 * i / 2 = i by omega]

open Finset in
/-- **Alternating sum of $\binom{n}{k} \frac{2(2k+1)}{k+2} C_k$.** Let
$C_k = \frac{1}{k+1}\binom{2k}{k}$ denote the $k$-th Catalan number. For every natural number
$n$, the following identity holds in $\mathbb{Q}$:
$$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} \frac{2(2k+1)}{k+2}\, C_k
= \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} C_k.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 6 (`integers-2026-A19-prop-6`). -/
theorem sum_neg_one_pow_sub_choose_catalan (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (2 * (2 * k + 1)) / (k + 2) *
        catalan k =
      ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k) : ℚ) * catalan k := by
  have hTouchard (k : ℕ) : (catalan (k + 1) : ℚ) = weightedBinomial 2 evenCatalan k := by
    rw [weightedBinomial_evenCatalan]
    push_cast [touchard_catalan_identity k]
    exact sum_congr rfl fun i _ => by ring
  calc
    _ = weightedBinomial (-1) (weightedBinomial 2 evenCatalan) n := by
      change _ = ∑ k ∈ range (n + 1),
        (n.choose k : ℚ) * (-1 : ℚ) ^ (n - k) * weightedBinomial 2 evenCatalan k
      refine sum_congr rfl fun k _ => ?_
      rw [← hTouchard, catalan_step_Q]
      ring
    _ = weightedBinomial 1 evenCatalan n := by rw [weightedBinomial_comp]; norm_num
    _ = _ := by rw [weightedBinomial_evenCatalan]; simp

open Finset

/-- **Even-index binomial sum of weighted central binomial coefficients.** Write
$C_m = \binom{2m}{m}/(m+1)$ for the $m$-th Catalan number. For every natural number $n$,
$$\sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} \frac{1}{(k+1) 2^{2k}} \binom{2k}{k} =
\frac{2}{2^n (n+2)} (2n+1) C_n.$$

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 4 (`integers-2026-A19-prop-4`). -/
theorem sum_choose_even_centralBinom_div_succ (n : ℕ) :
    ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) : ℚ) / (k + 1) / 2 ^ (2 * k) * ((2 * k).choose k : ℚ) =
      2 / 2 ^ n / (n + 2) * (2 * n + 1) * catalan n := by
  have hcentral (k : ℕ) : ((2 * k).choose k : ℚ) = ((k : ℚ) + 1) * catalan k := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom k).symm
  calc
    _ = (catalan (n + 1) : ℚ) / 2 ^ n := by
      rw [touchard_div_pow n n le_rfl]
      refine sum_congr rfl fun k _ => ?_
      rw [hcentral]
      field_simp
    _ = _ := by
      rw [catalan_step_Q]
      ring

end MetaMathlibExt
