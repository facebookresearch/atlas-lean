/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Convolution of the Fibonacci and pentanacci numbers

For the Fibonacci and pentanacci numbers (the Fibonacci `m`-step numbers for `m = 2` and `m = 5`),
the identity `(1 - X) (F⁽⁵⁾ - F⁽²⁾) = X² (1 - X³) F⁽²⁾ F⁽⁵⁾` of their generating functions holds in
`FibStepConvolution`. Dividing by `1 - X` and extracting a coefficient shows that three consecutive
convolution values add up to `F⁽⁵⁾ₙ₊₄ - F⁽²⁾ₙ₊₄`. The closed form follows by induction, since the
pentanacci numbers satisfy a five-term recurrence.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollary 9,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

private lemma one_sub_X_ne_zero : (1 - X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
  simp at this

/-- The generating-function identity for orders `2` and `5` after cancelling `1 - X`. -/
private lemma fibStepGF_sub_five :
    fibStepGF (2 + 3) - fibStepGF 2 =
      X ^ 2 * (1 + X + X ^ 2) * (fibStepGF 2 * fibStepGF (2 + 3)) := by
  apply mul_left_cancel₀ one_sub_X_ne_zero
  have h := fibStepGF_sub_scaled 2 3
  linear_combination h

/-- The coefficient of a product of two Fibonacci step generating functions. -/
private lemma coeff_fibStepGF_mul (m q t : ℕ) :
    coeff t (fibStepGF m * fibStepGF q) =
      ∑ j ∈ Finset.range (t + 1), (fibStep m j : ℚ) * (fibStep q (t - j) : ℚ) := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, fibStepGF, coeff_mk]

private lemma coeff_fibStepGF (m n : ℕ) : coeff n (fibStepGF m) = (fibStep m n : ℚ) :=
  coeff_mk ..

/-- The Fibonacci `m`-step numbers satisfy their defining recurrence. -/
private lemma fibStep_add_two (m n : ℕ) :
    fibStep m (n + 2) = ∑ j ∈ Finset.Icc 1 m, fibStep m (n + 2 - j) := by
  have h := congrArg (coeff (n + 2) (R := ℚ)) (one_sub_sum_X_pow_mul_fibStepGF m)
  rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum] at h
  simp only [coeff_X_pow_mul_fibStepGF, coeff_fibStepGF, coeff_X] at h
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  simpa [sub_eq_zero] using h

/-- Three consecutive values of the convolution add up to a difference of pentanacci and
Fibonacci numbers. -/
private lemma conv_add_three (t : ℕ) :
    ∑ j ∈ Finset.range (t + 3), fibStep 2 j * fibStep 5 (t + 2 - j) +
        ∑ j ∈ Finset.range (t + 2), fibStep 2 j * fibStep 5 (t + 1 - j) +
        ∑ j ∈ Finset.range (t + 1), fibStep 2 j * fibStep 5 (t - j) =
      fibStep 5 (t + 4) - fibStep 2 (t + 4) := by
  have hc := congrArg (coeff (t + 4) (R := ℚ)) fibStepGF_sub_five
  have h2 : 2 ≤ t + 4 := by omega
  have h2' : 2 ≤ t + 2 := by omega
  rw [mul_assoc, coeff_X_pow_mul', add_mul, add_mul, one_mul, map_sub, coeff_fibStepGF,
    coeff_fibStepGF, show t + 4 - 2 = t + 2 by omega] at hc
  simp only [h2, ↓reduceIte, map_add, coeff_succ_X_mul, coeff_X_pow_mul', h2',
    show t + 2 - 2 = t by omega, coeff_fibStepGF_mul] at hc
  have hc' : (↑(fibStep 5 (t + 4)) : ℚ) - ↑(fibStep 2 (t + 4)) =
      ∑ j ∈ Finset.range (t + 3), (fibStep 2 j : ℚ) * (fibStep 5 (t + 2 - j) : ℚ) +
        ∑ j ∈ Finset.range (t + 2), (fibStep 2 j : ℚ) * (fibStep 5 (t + 1 - j) : ℚ) +
          ∑ j ∈ Finset.range (t + 1), (fibStep 2 j : ℚ) * (fibStep 5 (t - j) : ℚ) := hc
  refine Int.cast_injective (α := ℚ) ?_
  push_cast
  exact hc'.symm

/-- The pentanacci numbers satisfy a five-term recurrence. -/
private lemma penta_rec (n : ℕ) :
    fibStep 5 (n + 5) = fibStep 5 (n + 4) + fibStep 5 (n + 3) + fibStep 5 (n + 2) +
      fibStep 5 (n + 1) + fibStep 5 n := by
  have h := fibStep_add_two 5 (n + 3)
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide] at h
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.add_one_sub_one, Nat.reduceEqDiff,
    add_tsub_cancel_right, Nat.reduceSubDiff, Finset.sum_singleton] at h
  linear_combination h

/-- The pentanacci recurrence with a truncated index, valid at every `n`. -/
private lemma penta_rec' (n : ℕ) :
    fibStep 5 (n + 4) = fibStep 5 (n + 3) + fibStep 5 (n + 2) + fibStep 5 (n + 1) +
      fibStep 5 n + fibStep 5 (n - 1) := by
  rcases n with _ | n
  · decide
  · have := penta_rec n
    rw [show n + 1 - 1 = n by omega]
    linear_combination this

/-- The Fibonacci numbers satisfy a two-term recurrence. -/
private lemma fib_rec (n : ℕ) : fibStep 2 (n + 2) = fibStep 2 (n + 1) + fibStep 2 n := by
  have h := fibStep_add_two 2 n
  rw [show Finset.Icc 1 2 = {1, 2} by decide] at h
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
    Nat.add_one_sub_one, Finset.sum_singleton, add_tsub_cancel_right] at h
  exact h

/-- **Convolution of the Fibonacci and pentanacci numbers.** Write $F_n$ for the Fibonacci numbers
and $P_n$ for the pentanacci numbers (the Fibonacci $m$-step numbers $F^{(m)}_n$ with $m = 2$ and
$m = 5$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} F_j P_{n-j} = P_{n+2} + P_{n-1} - F_{n+2}$, where $P_{n-1}$ is read as
$P_0 = 0$ when $n = 0$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 9. -/
public theorem two_mul_sum_fib_mul_penta (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        fibStep 2 j * fibStep 5 (n - j) =
      fibStep 5 (n + 2) + fibStep 5 (n - 1) - fibStep 2 (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih1 ih2 =>
    have hs := conv_add_three n
    have c0 : 2 * ∑ j ∈ Finset.range (n + 1), fibStep 2 j * fibStep 5 (n - j) =
        fibStep 5 (n + 2) + fibStep 5 (n - 1) - fibStep 2 (n + 2) := ih1
    have c1 : 2 * ∑ j ∈ Finset.range (n + 1 + 1), fibStep 2 j * fibStep 5 (n + 1 - j) =
        fibStep 5 (n + 3) + fibStep 5 n - fibStep 2 (n + 3) := by
      have := ih2
      rwa [show n + 1 - 1 = n by omega] at this
    have c2 : ∑ j ∈ Finset.range (n + 1 + 1 + 1), fibStep 2 j * fibStep 5 (n + 1 + 1 - j) +
        ∑ j ∈ Finset.range (n + 1 + 1), fibStep 2 j * fibStep 5 (n + 1 - j) +
        ∑ j ∈ Finset.range (n + 1), fibStep 2 j * fibStep 5 (n - j) =
        fibStep 5 (n + 4) - fibStep 2 (n + 4) := hs
    have r2 := fib_rec (n + 2)
    change 2 * ∑ j ∈ Finset.range (n + 1 + 1 + 1), fibStep 2 j * fibStep 5 (n + 1 + 1 - j) =
      fibStep 5 (n + 4) + fibStep 5 (n + 2 - 1) - fibStep 2 (n + 4)
    rw [show n + 2 - 1 = n + 1 by omega]
    have r5 := penta_rec' n
    linear_combination 2 * c2 - c1 - c0 + r5 - r2

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
