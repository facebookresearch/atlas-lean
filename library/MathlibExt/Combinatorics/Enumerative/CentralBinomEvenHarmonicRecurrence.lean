/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recurrence for central binomial sums with harmonic numbers of even index

For every natural number `n`, we give closed forms for the zeroth and first moments of
`harmonic (2 * k)` with weight $\binom{2k}{k}/4^k$, and a recurrence for all powers `r ≥ 1`.
We telescope a corrected weighted boundary directly using the two harmonic increments, rather
than combining the ordinary and odd harmonic recurrences as in the source.

## References

* Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving Central
  Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109, pp. 1–16,
  Theorem 3, pp. 8–9. https://math.colgate.edu/~integers/aa109/aa109.pdf
* `MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicRecurrence`: the backward binomial
  expansion here, with its removal of the top term and sign reindexing, adapts the proof of
  `shifted_pow_sub`.
-/

namespace MetaMathlibExt

open Finset

local notation "weight" => (fun k : ℕ => (Nat.centralBinom k : ℚ) / 4 ^ k)
local notation "evenH" => (fun k : ℕ => harmonic (2 * k))

-- The factors on `f` at adjacent indices absorb the ratio of the consecutive weights.
private theorem sum_weighted_antidifference (f g : ℕ → ℚ) (n : ℕ)
    (step : ∀ k : ℕ, (2 * ((k + 1 : ℕ) : ℚ) + 1) * f (k + 1) -
      2 * ((k + 1 : ℕ) : ℚ) * f k = g (k + 1)) :
    (∑ k ∈ range (n + 1), weight k * g k) =
      weight n * ((2 * (n : ℚ) + 1) * f n) + (g 0 - f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, ← step n]
    have h : ((n : ℚ) + 1) * ((n + 1).centralBinom : ℚ) =
        2 * (2 * (n : ℚ) + 1) * (n.centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    simp only [Nat.cast_succ, pow_succ]
    field_simp
    linear_combination -2 * f n * h

private theorem plain_moments_zero_one (n : ℕ) :
    centralBinomPowSum 1 0 n = weight n * (2 * (n : ℚ) + 1) ∧
    centralBinomPowSum 1 1 n = weight n * ((2 * (n : ℚ) + 1) * n / 3) := by
  have h₀ := sum_weighted_antidifference (fun _ => 1) (fun _ => 1) n (by intro k; ring)
  have h₁ := sum_weighted_antidifference (fun k => (k : ℚ) / 3) (fun k => (k : ℚ)) n
    (by intro k; push_cast; ring)
  refine ⟨?_, ?_⟩
  · simpa [centralBinomPowSum] using h₀
  · simp only [centralBinomPowSum, Pi.one_apply, pow_one, mul_one]
    linear_combination h₁

-- Adding `weight k * k^r * (k + 3/2)` to the boundary turns the two harmonic
-- increments into a polynomial difference. At zero this difference uses rational `0 - 1`.
private theorem even_telescope (n r : ℕ) :
    (∑ k ∈ range (n + 1), weight k *
      (((k : ℚ) ^ r + 2 * k * ((k : ℚ) ^ r - ((k : ℚ) - 1) ^ r)) * evenH k +
        3 / 2 * (k : ℚ) ^ r + ((k : ℚ) ^ (r + 1) - ((k : ℚ) - 1) ^ (r + 1)))) =
      (n : ℚ) ^ r * weight n * ((2 * n + 1) * evenH n + n + 3 / 2) + (-1) ^ r := by
  let f : ℕ → ℚ := fun k => (k : ℚ) ^ r * (evenH k + (k + 3 / 2) / (2 * (k : ℚ) + 1))
  let g : ℕ → ℚ := fun k =>
    ((k : ℚ) ^ r + 2 * k * ((k : ℚ) ^ r - ((k : ℚ) - 1) ^ r)) * evenH k +
      3 / 2 * (k : ℚ) ^ r + ((k : ℚ) ^ (r + 1) - ((k : ℚ) - 1) ^ (r + 1))
  have step (k : ℕ) : (2 * ((k + 1 : ℕ) : ℚ) + 1) * f (k + 1) -
      2 * ((k + 1 : ℕ) : ℚ) * f k = g (k + 1) := by
    dsimp only [f, g]
    simp only [Nat.cast_succ, add_sub_cancel_right]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, harmonic_succ (2 * k + 1),
      harmonic_succ (2 * k), pow_succ (k : ℚ), pow_succ ((k : ℚ) + 1)]
    push_cast
    field_simp
    ring
  have h := sum_weighted_antidifference f g n step
  change (∑ k ∈ range (n + 1), weight k * g k) = _
  rw [h]
  dsimp only [f, g]
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_sub, harmonic_zero, mul_zero,
    zero_add, div_one, pow_succ (0 : ℚ), pow_succ (-1 : ℚ)]
  field_simp
  ring

-- Expand the backward difference before collecting the moments of the sequence `a`.
private theorem sum_backward_diff (a : ℕ → ℚ) (n d r : ℕ) :
    (∑ k ∈ range (n + 1), weight k * (k : ℚ) ^ d * a k *
      ((k : ℚ) ^ (r + 1) - ((k : ℚ) - 1) ^ (r + 1))) =
      ∑ j ∈ range (r + 1), ((r + 1).choose j : ℚ) * (-1) ^ (r - j) *
        centralBinomPowSum a (d + j) n := by
  simp only [centralBinomPowSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sub_eq_add_neg (k : ℚ) 1, add_pow, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  rw [show ∀ a b : ℚ, a - (b + a) = -b by intros; ring, ← sum_neg_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [show r + 1 - j = (r - j) + 1 by have := mem_range.mp hj; omega, pow_succ (-1 : ℚ),
    pow_add (k : ℚ)]
  ring

-- Reflect the harmonic moment indices and separate the leading moment (index `p + 1`).
private theorem reflected_harmonic_moments (n p : ℕ) :
    (∑ j ∈ range (p + 1), ((p + 1).choose j : ℚ) * (-1) ^ (p - j) *
      centralBinomPowSum evenH (1 + j) n) =
      (p + 1 : ℚ) * centralBinomPowSum evenH (p + 1) n -
        ∑ j ∈ Icc 1 p, ((p + 1).choose (j + 1) : ℚ) * (-1) ^ (j + 1) *
          centralBinomPowSum evenH (p + 1 - j) n := by
  let F (j : ℕ) : ℚ := ((p + 1).choose j : ℚ) * (-1) ^ (p - j) *
    centralBinomPowSum evenH (1 + j) n
  calc
    (∑ j ∈ range (p + 1), F j) = ∑ j ∈ range (p + 1), F (p - j) := by
      simpa only [Nat.add_sub_cancel] using (sum_range_reflect F (p + 1)).symm
    _ = F p + ∑ j ∈ Icc 1 p, F (p - j) := by
      rw [sum_range_eq_add_Ico (fun j => F (p - j)) (Nat.succ_pos p), Nat.succ_eq_add_one,
        Ico_add_one_right_eq_Icc, Nat.sub_zero]
    _ = _ := by
      have htop : F p = (p + 1 : ℚ) * centralBinomPowSum evenH (p + 1) n := by
        simp [F, Nat.add_comm 1 p]
      rw [htop, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj' := (mem_Icc.mp hj).2
      dsimp only [F]
      rw [show p - (p - j) = j by omega, show 1 + (p - j) = p + 1 - j by omega,
        show p - j = p + 1 - (j + 1) by omega, Nat.choose_symm (by omega : j + 1 ≤ p + 1),
        pow_succ (-1 : ℚ)]
      ring

/-- **Recurrence for central binomial sums with harmonic numbers of even index.** For a natural
number $n$, let $H_m = \sum_{i=1}^{m} 1/i$ be the harmonic numbers, $c_n = \binom{2n}{n}/4^n$,
and for natural $r$ let $S_r(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r$ and
$S_r^{2H}(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r H_{2k}$, with $0^0 = 1$. Then
$$S_0^{2H}(n) = c_n \big((2n+1) H_{2n} - (4n+1)\big) + 1;$$
for every $r \ge 1$
$$(2r+1) S_r^{2H}(n) = n^r c_n \Big((2n+1) H_{2n} + n + \frac{3}{2}\Big) + (-1)^r -
\frac{3}{2} S_r(n) + 2 \sum_{j=1}^{r-1} \binom{r}{j+1} (-1)^{j+1} S_{r-j}^{2H}(n) -
\sum_{j=0}^{r} \binom{r+1}{j} (-1)^{r-j} S_j(n);$$
and
$$S_1^{2H}(n) = \frac{1}{9} c_n \big(3n(2n+1) H_{2n} - 4n^2 + 7n + 3\big) - \frac{1}{3}.$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 3 (`integers-2026-A109-thm-3`). -/
public theorem centralBinomPowSum_harmonic_two_mul_recursion (n : ℕ) :
    centralBinomPowSum (fun k => harmonic (2 * k)) 0 n =
        (n.centralBinom : ℚ) / 4 ^ n * ((2 * n + 1) * harmonic (2 * n) - (4 * n + 1)) + 1 ∧
      (∀ r : ℕ, 1 ≤ r →
        (2 * r + 1) * centralBinomPowSum (fun k => harmonic (2 * k)) r n =
          (n : ℚ) ^ r * ((n.centralBinom : ℚ) / 4 ^ n) *
                ((2 * n + 1) * harmonic (2 * n) + n + 3 / 2) +
              (-1) ^ r - 3 / 2 * centralBinomPowSum 1 r n +
            2 * ∑ j ∈ Icc 1 (r - 1),
              ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
                centralBinomPowSum (fun k => harmonic (2 * k)) (r - j) n -
            ∑ j ∈ range (r + 1),
              (((r + 1).choose j : ℕ) : ℚ) * (-1) ^ (r - j) * centralBinomPowSum 1 j n) ∧
      centralBinomPowSum (fun k => harmonic (2 * k)) 1 n =
        1 / 9 * ((n.centralBinom : ℚ) / 4 ^ n) *
            (3 * n * (2 * n + 1) * harmonic (2 * n) - 4 * n ^ 2 + 7 * n + 3) - 1 / 3 := by
  have ⟨h₀, h₁⟩ := plain_moments_zero_one n
  have hzero :
      centralBinomPowSum evenH 0 n =
        weight n * ((2 * n + 1) * evenH n - (4 * n + 1)) + 1 := by
    have ht := even_telescope n 0
    simp only [pow_zero, sub_self, mul_zero, add_zero, one_mul, mul_one, zero_add, pow_one,
      show ∀ x : ℚ, x - (x - 1) = 1 by intro; ring] at ht
    simp_rw [show ∀ c h : ℚ, c * (h + 3 / 2 + 1) = c * h + 5 / 2 * c by intros; ring,
      sum_add_distrib, ← mul_sum] at ht
    simp only [centralBinomPowSum, pow_zero, mul_one, Pi.one_apply] at h₀ ⊢
    rw [h₀] at ht
    linear_combination ht
  refine ⟨hzero, (fun hrec => ⟨hrec, ?first_power⟩) ?_⟩
  case first_power =>
    have ht := hrec 1 le_rfl
    norm_num [sum_range_succ, Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)] at ht
    rw [h₀, h₁] at ht
    linear_combination ht / 3
  intro r hr
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hh := sum_backward_diff evenH n 1 p
  rw [reflected_harmonic_moments] at hh
  have hc := sum_backward_diff (1 : ℕ → ℚ) n 0 (p + 1)
  simp only [pow_zero, Pi.one_apply, mul_one, zero_add] at hc
  have ht := even_telescope n (p + 1)
  have split (k : ℕ) : weight k *
      (((k : ℚ) ^ (p + 1) + 2 * k * ((k : ℚ) ^ (p + 1) - ((k : ℚ) - 1) ^ (p + 1))) *
        evenH k + 3 / 2 * (k : ℚ) ^ (p + 1) +
        ((k : ℚ) ^ (p + 1 + 1) - ((k : ℚ) - 1) ^ (p + 1 + 1))) =
      weight k * (k : ℚ) ^ (p + 1) * evenH k +
        2 * (weight k * (k : ℚ) ^ 1 * evenH k *
          ((k : ℚ) ^ (p + 1) - ((k : ℚ) - 1) ^ (p + 1))) +
        3 / 2 * (weight k * (k : ℚ) ^ (p + 1) * (1 : ℕ → ℚ) k) +
        weight k * ((k : ℚ) ^ (p + 1 + 1) - ((k : ℚ) - 1) ^ (p + 1 + 1)) := by
    simp only [pow_one, Pi.one_apply, mul_one]
    ring
  simp_rw [split, sum_add_distrib, ← mul_sum, hh, hc] at ht
  change centralBinomPowSum evenH (p + 1) n + _ +
      3 / 2 * centralBinomPowSum 1 (p + 1) n + _ = _ at ht
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination ht

end MetaMathlibExt
