/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.MatrixMultiplicationDirectSum
public import CSLibExt.TheoryOfComputation.CoppersmithWinogradBorderRank

/-!
# Schönhage's asymptotic sum inequality

The target concerns a direct sum of $p$ matrix multiplication tensors over a field, with
natural-number dimensions and polynomial border rank at most a natural number $r > p$.
The exponent is the tensor-rank exponent over the same field, not a circuit exponent.
-/

@[expose] public section

namespace Cslib.Complexity.Algebraic.AsymptoticSpectrum

open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent
open Cslib.CoppersmithWinogradBorderRankWanted (HasTensorBorderRankAtMost)

universe u

/-- **Schönhage's asymptotic sum inequality.** Let $F$ be a field and $p,r$ natural numbers
with $p < r$. For each $0 \le i < p$, let $n_i,m_i,k_i$ be natural numbers. Suppose the block
direct sum of the matrix multiplication tensors $\langle n_i,m_i,k_i\rangle$ over $F$ has
border rank at most $r$ in the formal polynomial model. Write $\omega(F)$ for the infimum
of the admissible rank exponents for square matrix multiplication over $F$, finite by
`matrixMultiplicationExponent_ne_top`. Then, with the empty sum taken as zero,

$$
\sum_{0 \le i < p} (n_i m_i k_i)^{\omega(F)/3} \le r.
$$

Source: ATLAS, *Schönhage's asymptotic sum inequality* (statement), citing A. Schönhage,
*Partial and total matrix multiplication*, SIAM Journal on Computing 10 (1981),
434–455 (not read; unverified). -/
theorem_wanted schonhage_asymptotic_sum_inequality :
    ∀ (F : Type u) [inst : Field F] (p r : ℕ) (n m k : Fin p → ℕ),
      p < r → HasTensorBorderRankAtMost (matrixMultiplicationDirectSum F n m k).value r →
        ∑ i, ((n i * m i * k i : ℕ) : ℝ) ^ ((matrixMultiplicationExponent F).toReal / 3) ≤
          (r : ℝ)

end Cslib.Complexity.Algebraic.AsymptoticSpectrum
