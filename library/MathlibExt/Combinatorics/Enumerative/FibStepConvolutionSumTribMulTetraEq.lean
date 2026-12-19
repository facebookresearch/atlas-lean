/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionSumFibStepPredMul

/-!
# Tribonacci–tetranacci convolution as a sum weighted by powers of two

Write $T_n$ and $Q_n$ for the Fibonacci $3$-step and $4$-step numbers. The identity
$\sum_{j=0}^{n+2} T_j Q_{n+2-j} = \sum_{j=0}^{n} 2^j (T_{n+1-j} - Q_{n-j})$ is the case $m = 4$,
with $n + 2$ in place of $n$, of the convolution of the Fibonacci $(m-1)$-step and $m$-step
numbers against powers of two (`sum_fibStep_pred_mul`).
-/

namespace MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted

/-- **Convolution of the Fibonacci 3-step and 4-step numbers as a sum weighted by powers of 2.**
Let $T_j$ and $Q_j$ be the Fibonacci $3$-step and $4$-step numbers, where the Fibonacci $k$-step
numbers start $0, 1$ and each later term is the sum of the $k$ terms before it (terms of negative
index being $0$). For every natural number $n$,

$$\sum_{j=0}^{n+2} T_j \, Q_{n+2-j} = \sum_{j=0}^{n} 2^j \bigl(T_{n+1-j} - Q_{n-j}\bigr).$$

This is the case $m = 4$ of the paper's Theorem 12 with $n$ replaced by $n + 2$. The paper prints
$Q_{n-j}$ in place of $Q_{n+2-j}$ on the left; as printed, the identity fails at $n = 0$, where
the left side is $0$ and the right side is $1$.

Source: Robert Frontczak and Karol Gryszka, "General
Convolution Sums Involving Fibonacci `m`-Step Numbers",
Corollary 13. -/
public theorem sum_trib_mul_tetra_eq (n : ℕ) :
    ∑ j ∈ Finset.range (n + 3), fibStep 3 j * fibStep 4 (n + 2 - j) =
      ∑ j ∈ Finset.range (n + 1), 2 ^ j *
        (fibStep 3 (n + 1 - j) - fibStep 4 (n - j)) :=
  sum_fibStep_pred_mul 4 (n + 2) (by norm_num) (by omega)

end MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted
