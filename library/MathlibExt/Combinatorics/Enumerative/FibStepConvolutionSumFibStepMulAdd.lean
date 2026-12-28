/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolution

/-!
# Convolution with consecutive sums of Fibonacci step numbers

For Fibonacci step numbers of orders `m` and `m + 2`, the identity
`(1 - X) (F⁽ᵐ⁺²⁾ - F⁽ᵐ⁾) = Xᵐ (1 - X²) F⁽ᵐ⁾ F⁽ᵐ⁺²⁾` of their generating functions holds in
`FibStepConvolution`. Dividing by `1 - X` replaces `1 - X²` by `1 + X`, and the coefficient at `n`
of `Xᵐ (1 + X) F⁽ᵐ⁾ F⁽ᵐ⁺²⁾` is the convolution with consecutive sums of the order `m + 2` numbers.

## References

* Robert Frontczak and Karol Gryszka, *General Convolution Sums Involving Fibonacci m-Step
  Numbers*, Journal of Integer Sequences 27 (2024), Article 24.8.8, Corollary 4,
  <https://cs.uwaterloo.ca/journals/JIS/VOL27/Gryszka/gryszka12.html>.
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

open PowerSeries

/-- **Convolution of the $m$-step Fibonacci numbers with consecutive sums of the
$(m+2)$-step ones.** Write $F^{(m)}_n$ for the Fibonacci $m$-step numbers ($F^{(m)}_0 = 0$,
$F^{(m)}_1 = 1$, and each later term is the sum of the $m$ terms before it, terms at negative
indices being $0$). For all natural numbers $m$ and $n$ with $n \ge m$ (at $m = 0$, $F^{(0)}_0 = 0$,
$F^{(0)}_1 = 1$, and $F^{(0)}_j = 0$ for $j \ge 2$),
$$\sum_{j=0}^{n-m-1} F^{(m)}_j \bigl(F^{(m+2)}_{n-m-j} + F^{(m+2)}_{n-m-j-1}\bigr) =
F^{(m+2)}_n - F^{(m)}_n.$$

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 4.
The source assumes $m \ge 1$; the case $m = 0$ is derived here. -/
public theorem sum_fibStep_mul_add (m n : ℕ)
    (hn : m ≤ n) :
    ∑ j ∈ Finset.range (n - m), fibStep m j *
        (fibStep (m + 2) (n - m - j) +
          fibStep (m + 2) (n - m - j - 1)) =
      fibStep (m + 2) n - fibStep m n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0' : fibStep (m + 2) 0 = 0 := rfl
  rw [Nat.add_sub_cancel]
  cases t with
  | zero =>
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_sub, ← coeff_fibStepGF, ← coeff_fibStepGF, ← map_sub, fibStepGF_add_two_sub,
      mul_assoc, coeff_X_pow_mul, add_mul, one_mul, map_add, coeff_zero_X_mul]
    simp [coeff_fibStepGF_mul, h0']
  | succ t =>
    rw [← fibStep_convolution_succ_add m t rfl, Finset.sum_range_succ _ (t + 1)]
    simp only [mul_add, Finset.sum_add_distrib, Nat.sub_self, h0', mul_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show t + 1 - j - 1 = t - j by omega]

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
