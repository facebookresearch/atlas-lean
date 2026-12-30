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
# Convolution of the Fibonacci and tetranacci numbers

For the Fibonacci and tetranacci numbers (the Fibonacci `m`-step numbers for `m = 2` and `m = 4`),
the identity `(1 - X) (F⁽⁴⁾ - F⁽²⁾) = X² (1 - X²) F⁽²⁾ F⁽⁴⁾` of their generating functions holds in
`FibStepConvolution`. Dividing by `1 - X` and extracting a coefficient shows that consecutive
convolution values add up to `F⁽⁴⁾ₙ₊₃ - F⁽²⁾ₙ₊₃`. The closed form follows by induction, since the
tetranacci numbers satisfy a four-term recurrence.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollaries 9 and 16,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- The tetranacci numbers satisfy a four-term recurrence. -/
private lemma tetra_rec (n : ℕ) :
    fibStep 4 (n + 4) =
      fibStep 4 (n + 3) + fibStep 4 (n + 2) + fibStep 4 (n + 1) + fibStep 4 n := by
  have h := fibStep_add_two 4 (n + 2)
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide] at h
  simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Nat.add_one_sub_one, Nat.reduceEqDiff,
    add_tsub_cancel_right, Nat.reduceSubDiff, Finset.sum_singleton] at h
  linear_combination h

/-- **Convolution of the Fibonacci and tetranacci numbers.** Write $F_n$ and $Q_n$ for the
Fibonacci and tetranacci numbers, that is, the Fibonacci $m$-step numbers $F^{(m)}_n$ for
$m = 2, 4$ ($F^{(m)}_0 = 0$, $F^{(m)}_1 = 1$, and each later term is the sum of the $m$ terms
before it, terms at negative indices being $0$). For every natural number $n$,
$$\sum_{j=0}^{n} F_j Q_{n-j} = Q_{n+1} + Q_{n-1} - F_{n+1},$$
where for $n = 0$ the term $Q_{n-1}$ is $Q_0 = 0$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollaries 9 and 16. -/
public theorem sum_fib_mul_tetra (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), fibStep 2 j * fibStep 4 (n - j) =
      fibStep 4 (n + 1) + fibStep 4 (n - 1) - fibStep 2 (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih1 ih2 =>
    have hs := fibStep_convolution_succ_add 2 (n + 1) rfl
    have c1 : ∑ j ∈ Finset.range (n + 1 + 1), fibStep 2 j * fibStep 4 (n + 1 - j) =
        fibStep 4 (n + 2) + fibStep 4 n - fibStep 2 (n + 2) := by
      have := ih2
      rwa [show n + 1 - 1 = n by omega] at this
    have c2 : ∑ j ∈ Finset.range (n + 1 + 1 + 1), fibStep 2 j * fibStep 4 (n + 1 + 1 - j) +
        ∑ j ∈ Finset.range (n + 1 + 1), fibStep 2 j * fibStep 4 (n + 1 - j) =
        fibStep 4 (n + 4) - fibStep 2 (n + 4) := hs
    have r4 := tetra_rec n
    have r2 := fibStep_two_add_two (n + 2)
    have e : n + 2 - 1 = n + 1 := by omega
    rw [e]
    change ∑ j ∈ Finset.range (n + 1 + 1 + 1), fibStep 2 j * fibStep 4 (n + 1 + 1 - j) =
      fibStep 4 (n + 3) + fibStep 4 (n + 1) - fibStep 2 (n + 3)
    linear_combination c2 - c1 + r4 - r2

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
