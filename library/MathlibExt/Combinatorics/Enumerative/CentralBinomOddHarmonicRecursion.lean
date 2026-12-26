/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
public import MathlibExt.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence for central binomial sums with odd harmonic numbers

Proves `MetaMathlibExt.centralBinomPowSum_oddHarmonic_recursion` from [K. Adegoke and
R. Frontczak, *Three Classes of Combinatorial Sums Involving Central Binomial Coefficients and
Harmonic Numbers* (§2, Theorem 1, p. 4, Eq. (11))][adegokeFrontczak2026centralBinom].
-/

namespace MetaMathlibExt

open Finset

namespace centralBinomOddHarmonicRecursionAux

private def weight (k : ℕ) : ℚ := (k.centralBinom : ℚ) / 4 ^ k

private theorem weight_succ_mul (k : ℕ) :
    (2 * (k : ℚ) + 1) * weight k = 2 * ((k + 1 : ℕ) : ℚ) * weight (k + 1) := by
  have h : ((k : ℚ) + 1) * (k + 1).centralBinom = 2 * (2 * (k : ℚ) + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  simp only [weight, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination -2 * h

private def boundaryO (k : ℕ) : ℚ := weight k * ((2 * (k : ℚ) + 1) * oddHarmonic k + 1)

private theorem boundaryO_eq_next (k : ℕ) :
    boundaryO k = 2 * ((k + 1 : ℕ) : ℚ) * weight (k + 1) * oddHarmonic (k + 1) := by
  have hodd : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  unfold boundaryO
  rw [oddHarmonic_succ, mul_add, ← weight_succ_mul k]
  field_simp

private theorem oddHarmonicSum_zero_exp (n : ℕ) :
    centralBinomPowSum oddHarmonic 0 n = weight n * ((2 * n + 1) * oddHarmonic n - 2 * n) := by
  induction n with
  | zero => norm_num [centralBinomPowSum_zero, weight]
  | succ n ih =>
    have hodd : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    rw [centralBinomPowSum_succ, ih]
    simp only [pow_zero, mul_one]
    change weight n * ((2 * (n : ℚ) + 1) * oddHarmonic n - 2 * n) +
        weight (n + 1) * oddHarmonic (n + 1) =
      weight (n + 1) * ((2 * ((n + 1 : ℕ) : ℚ) + 1) * oddHarmonic (n + 1) -
        2 * ((n + 1 : ℕ) : ℚ))
    have hw := weight_succ_mul n
    have ho := oddHarmonic_succ n
    push_cast at hw ⊢
    have hwn : weight n = 2 * ((n : ℚ) + 1) * weight (n + 1) / (2 * n + 1) := by
      rw [eq_div_iff hodd, mul_comm]
      exact hw
    rw [hwn, ho]
    field_simp
    ring

private theorem weighted_boundaryO_succ_sub (r k : ℕ) :
    let x : ℚ := (k + 1 : ℕ)
    ((x ^ r + 2 * x * (x ^ r - (x - 1) ^ r)) * oddHarmonic (k + 1) + x ^ r) * weight (k + 1) =
      x ^ r * boundaryO (k + 1) - (k : ℚ) ^ r * boundaryO k := by
  dsimp only
  have hx : ((k + 1 : ℕ) : ℚ) - 1 = (k : ℚ) := by push_cast; ring
  rw [hx, boundaryO_eq_next k]
  unfold boundaryO
  push_cast
  ring

private theorem weighted_telescopeO (n r : ℕ) (hr : 1 ≤ r) :
    (∑ k ∈ range (n + 1),
      (((k : ℚ) ^ r + 2 * k * ((k : ℚ) ^ r - ((k : ℚ) - 1) ^ r)) * oddHarmonic k +
        (k : ℚ) ^ r) * weight k) =
      (n : ℚ) ^ r * boundaryO n := by
  induction n with
  | zero =>
    have hr₀ : r ≠ 0 := by omega
    simp [weight, zero_pow hr₀]
  | succ n ih =>
    rw [sum_range_succ, ih, weighted_boundaryO_succ_sub]
    ring

private theorem harmonicKernel (x : ℚ) (r : ℕ) (hr : 1 ≤ r) :
    x ^ r + 2 * x * (x ^ r - (x - 1) ^ r) = (2 * (r : ℚ) + 1) * x ^ r -
      2 * ∑ j ∈ Icc 1 (r - 1), (r.choose (j + 1) : ℚ) * (-1) ^ (j + 1) * x ^ (r - j) := by
  cases r with
  | zero => omega
  | succ r =>
    let f : ℕ → ℚ := fun j => ((r + 1).choose j : ℚ) * (-1) ^ j * x ^ (r + 1 - j)
    have hex : (x - 1) ^ (r + 1) = ∑ j ∈ range (r + 1 + 1), f j := by
      rw [show x - 1 = -1 + x by ring, add_pow]
      exact sum_congr rfl fun j _ => by dsimp [f]; ring
    rw [hex, sum_range_succ' f, sum_range_succ' (fun j => f (j + 1))]
    have hIcc : Icc 1 r = Ico 1 (r + 1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    have htail : x * (∑ j ∈ range r, f (j + 1 + 1)) =
        ∑ j ∈ Icc 1 r, ((r + 1).choose (j + 1) : ℚ) * (-1) ^ (j + 1) * x ^ (r + 1 - j) := by
      rw [hIcc, sum_Ico_eq_sum_range, mul_sum, Nat.add_sub_cancel]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      dsimp [f]
      rw [show j + 1 + 1 = 1 + j + 1 by omega,
        show r + 1 - (1 + j) = (r + 1 - (1 + j + 1)) + 1 by omega,
        pow_succ x (r + 1 - (1 + j + 1))]
      ring
    simp only [show r.succ - 1 = r from Nat.succ_sub_one r, Nat.cast_succ]
    rw [← htail]
    simp only [f, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero,
      Nat.add_sub_cancel, pow_zero, pow_one, Nat.cast_one, Nat.cast_add, one_mul, mul_one]
    ring

private theorem sum_weighted_pow (a : ℕ → ℚ) (n : ℕ) (s : Finset ℕ) (b : ℕ → ℚ) (e : ℕ → ℕ) :
    (∑ k ∈ range (n + 1), weight k * ((∑ j ∈ s, b j * (k : ℚ) ^ e j) * a k)) =
      ∑ j ∈ s, b j * centralBinomPowSum a (e j) n := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  simp only [centralBinomPowSum, weight, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring


end centralBinomOddHarmonicRecursionAux

open centralBinomOddHarmonicRecursionAux

@[expose] public section

/-- **Recurrence for central binomial sums with odd harmonic numbers.** For a natural number $n$,
let $O_m = \sum_{i=1}^{m} 1/(2i-1)$ be the odd harmonic numbers, $c_n = \binom{2n}{n}/4^n$, and
for natural $r$ let $S_r(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r$ and
$S_r^O(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r O_k$, with $0^0 = 1$. Then
$$S_0^O(n) = c_n \big((2n+1) O_n - 2n\big),$$
and for every $r \ge 1$
$$(2r+1) S_r^O(n) = n^r c_n \big((2n+1) O_n + 1\big) - S_r(n) +
2 \sum_{j=1}^{r-1} \binom{r}{j+1} (-1)^{j+1} S_{r-j}^O(n).$$

Source: [K. Adegoke and R. Frontczak, *Three Classes of Combinatorial Sums Involving Central
Binomial Coefficients and Harmonic Numbers* (*INTEGERS* 26 (2026), A109, §2, Theorem 1, p. 4,
Eq. (11))][adegokeFrontczak2026centralBinom]. -/
public theorem centralBinomPowSum_oddHarmonic_recursion (n : ℕ) :
    centralBinomPowSum oddHarmonic 0 n =
        (n.centralBinom : ℚ) / 4 ^ n * ((2 * n + 1) * oddHarmonic n - 2 * n) ∧
      ∀ r : ℕ, 1 ≤ r →
        (2 * r + 1) * centralBinomPowSum oddHarmonic r n =
          (n : ℚ) ^ r * ((n.centralBinom : ℚ) / 4 ^ n) * ((2 * n + 1) * oddHarmonic n + 1) -
            centralBinomPowSum 1 r n +
            2 * ∑ j ∈ Icc 1 (r - 1),
              ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
                centralBinomPowSum oddHarmonic (r - j) n := by
  refine ⟨oddHarmonicSum_zero_exp n, ?_⟩
  intro r hr
  let b : ℕ → ℚ := fun j => (r.choose (j + 1) : ℚ) * (-1) ^ (j + 1)
  have he (k : ℕ) :
      (((k : ℚ) ^ r + 2 * k * ((k : ℚ) ^ r - ((k : ℚ) - 1) ^ r)) * oddHarmonic k +
        (k : ℚ) ^ r) * weight k =
      (2 * (r : ℚ) + 1) * (weight k * (k : ℚ) ^ r * oddHarmonic k) -
        2 * (weight k * ((∑ j ∈ Icc 1 (r - 1), b j * (k : ℚ) ^ (r - j)) * oddHarmonic k)) +
        weight k * (k : ℚ) ^ r * (1 : ℕ → ℚ) k := by
    rw [harmonicKernel _ r hr]
    dsimp only [b, Pi.one_apply]
    ring
  have ht := weighted_telescopeO n r hr
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_weighted_pow] at ht
  change (2 * (r : ℚ) + 1) * centralBinomPowSum oddHarmonic r n -
      2 * (∑ j ∈ Icc 1 (r - 1), b j * centralBinomPowSum oddHarmonic (r - j) n) +
      centralBinomPowSum 1 r n = (n : ℚ) ^ r * boundaryO n at ht
  dsimp only [boundaryO, weight, b] at ht
  linear_combination ht


end

end MetaMathlibExt
