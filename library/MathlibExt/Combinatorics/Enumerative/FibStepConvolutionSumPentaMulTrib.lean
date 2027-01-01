/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution
import Mathlib.Tactic.LinearCombination

/-!
# Convolution of the pentanacci and tribonacci numbers

For the tribonacci and pentanacci numbers (the Fibonacci `m`-step numbers for `m = 3` and `m = 5`),
the identity `(1 - X) (F⁽⁵⁾ - F⁽³⁾) = X³ (1 - X²) F⁽³⁾ F⁽⁵⁾` of their generating functions holds in
`FibStepConvolution`. Dividing by `1 - X` and extracting a coefficient shows that consecutive
convolution values add up to `F⁽⁵⁾ₙ₊₄ - F⁽³⁾ₙ₊₄`. The closed form follows by induction, since the
pentanacci numbers satisfy a five-term recurrence and the tribonacci numbers a three-term one.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollary 9,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- The tribonacci numbers satisfy a three-term recurrence. -/
private lemma trib_rec (n : ℕ) :
    fibStep 3 (n + 4) = fibStep 3 (n + 3) + fibStep 3 (n + 2) + fibStep 3 (n + 1) := by
  have h := fibStep_add_two 3 (n + 2)
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at h
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.add_one_sub_one, Nat.reduceEqDiff,
    add_tsub_cancel_right, Nat.reduceSubDiff, Finset.sum_singleton] at h
  linear_combination h

/-- **Convolution of the pentanacci and tribonacci numbers.** Write $P_n$ for the pentanacci
numbers and $T_n$ for the tribonacci numbers (the Fibonacci $m$-step numbers $F^{(m)}_n$ with
$m = 5$ and $m = 3$). For every integer $n \ge 0$,
$2 \sum_{j=0}^{n} P_j T_{n-j} = P_{n+3} + P_{n+1} + P_{n-1} - T_{n+3} - T_{n+1}$, where
$P_{n-1}$ is read as $P_0 = 0$ when $n = 0$.

The source prints this identity with a factor $1/2$; it is stated here multiplied by $2$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 9. -/
public theorem two_mul_sum_penta_mul_trib (n : ℕ) :
    2 * ∑ j ∈ Finset.range (n + 1),
        fibStep 5 j * fibStep 3 (n - j) =
      fibStep 5 (n + 3) + fibStep 5 (n + 1) + fibStep 5 (n - 1) -
        fibStep 3 (n + 3) - fibStep 3 (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hs := fibStep_convolution_succ_add 3 n (mul_comm _ _)
    have c0 : 2 * ∑ j ∈ Finset.range (n + 1), fibStep 5 j * fibStep 3 (n - j) =
        fibStep 5 (n + 3) + fibStep 5 (n + 1) + fibStep 5 (n - 1) -
          fibStep 3 (n + 3) - fibStep 3 (n + 1) := ih
    have c1 : ∑ j ∈ Finset.range (n + 1 + 1), fibStep 5 j * fibStep 3 (n + 1 - j) +
        ∑ j ∈ Finset.range (n + 1), fibStep 5 j * fibStep 3 (n - j) =
        fibStep 5 (n + 4) - fibStep 3 (n + 4) := hs
    have r5 := fibStep_five_add_four n
    have r3 := trib_rec n
    change 2 * ∑ j ∈ Finset.range (n + 1 + 1), fibStep 5 j * fibStep 3 (n + 1 - j) =
      fibStep 5 (n + 4) + fibStep 5 (n + 2) + fibStep 5 (n + 1 - 1) -
        fibStep 3 (n + 4) - fibStep 3 (n + 2)
    rw [show n + 1 - 1 = n by omega]
    linear_combination 2 * c1 - c0 + r5 - r3

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
