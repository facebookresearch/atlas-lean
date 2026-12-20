/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorEvenPartsDivisorSum
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorDistinctPartCountSeries
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartsDivisorSum
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartitionParts
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorResidueParts
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorDistinctTotalPartsGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaOddEqSumNColorPartsDiffMulDistinct
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaOddEqSumNColorDistinctTotalPartsMulSigned
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNegOnePowMulSigmaOddEqSumNColorOddPartsDiff

/-!
# Stanley's and Elder's theorems on parts of partitions

The remaining target counts parts in all `n`-color partitions, splitting the total by parity
of the number of parts. Its two identities are stated as identities of formal power series
in `ℚ⟦X⟧`, with `q = X`, infinite sums and products taken in the coefficientwise
(`PowerSeries.WithPiTopology`) topology and `(1 ∓ q^k)⁻¹` the power-series inverse.

In `MathlibExt.Combinatorics.Enumerative.Partition`, the module
`StanleyElderPartsSigmaOddEqSumNColorPartsDiffMulDistinct` proves both divisor-sum identities
`sigmaOdd_eq_sum_nColor_partsDiff_mul_distinct` and `sigma_eq_sum_nColor_distinctPartsDiff`.
`StanleyElderPartsNColorDistinctTotalPartsGeneratingFunction` proves
`nColor_distinctTotalParts_generatingFunction`.
`StanleyElderPartsSigmaOddEqSumNColorDistinctTotalPartsMulSigned` proves
`sigmaOdd_eq_sum_nColor_distinctTotalParts_mul_signed`.
`StanleyElderPartsNegOnePowMulSigmaOddEqSumNColorOddPartsDiff` proves
`neg_one_pow_mul_sigmaOdd_eq_sum_nColor_oddPartsDiff`.
`StanleyElderPartsNColorOddPartitionPartsByParityGeneratingFunction` proves
`nColor_oddPartitionParts_byParity_generatingFunction`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

/-- **Generating functions for the total number of parts of $n$-color partitions.** For
$m \ge 0$ let $T_o(m)$ (resp. $T_e(m)$) be the total number of parts, counted with
multiplicity, over the $n$-color partitions of $m$ having an odd (resp. even) number of parts.
Then, as formal power series in $q$ with rational coefficients,
$$\sum_{m \ge 1} \frac{m q^m}{1 - q^m} =
\prod_{m \ge 1} (1 - q^m)^m \sum_{m \ge 0} \bigl(T_o(m) + T_e(m)\bigr) q^m$$
and
$$\sum_{m \ge 1} \frac{m q^m}{1 + q^m} =
\prod_{m \ge 1} (1 + q^m)^m \sum_{m \ge 0} \bigl(T_o(m) - T_e(m)\bigr) q^m.$$

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 3 (`integers-2025-A94-thm-3`). -/
public theorem_wanted nColor_totalParts_generatingFunction :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 - X ^ (m + 1))⁻¹ =
        (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) +
              ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)) ∧
      ∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 + X ^ (m + 1))⁻¹ =
        (∏' m : ℕ, (1 + X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) -
              ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)

end

end MetaMathlibExt
