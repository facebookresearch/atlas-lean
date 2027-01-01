/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.CoalescentFStatistics
import Mathlib.Tactic.NormNum

/-!
# Checks for the locus-averaged `F_ST` spectral target

Test the ingredients directly: the test libraries do not import wanted declarations. With two
individuals in two populations and one locus with genotypes `1` and `0`, the pooled frequency is
`1/2`, `H_T = 1/2` and `H_S = 0`, so `F_ST = 1`; the squared Hilbert–Schmidt norms of the centred,
between-population and within-population matrices, written as the target's parenthesized sums,
are `1/2`, `1/2` and `0`.
-/

open MathlibExt.Biology.PopulationGenetics.FStatistics (meanFreq hetSub hetTotal)
open MathlibExt.Biology.PopulationGenetics.CoalescentFStatistics (centered colMean)

namespace DomainsTest.Biology.PopulationGenetics.SpectralFSTWanted

-- Population `k` has frequency `1 - k` (so `1` and `0`) and sample fraction `1/2`: the pooled
-- frequency is `1/2`, `H_T = 1/2` and `H_S = 0`, so `F_ST = (H_T - H_S) / H_T = 1`.
example : meanFreq (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k => 1 - k.val) = 1 / 2 ∧
    (hetTotal (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k => 1 - k.val) -
        hetSub (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k => 1 - k.val)) /
      hetTotal (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun k => 1 - k.val) = 1 := by
  norm_num [meanFreq, hetTotal, hetSub, Fin.sum_univ_two]

-- With individual `i` carrying genotype `1 - i` at the one locus, the centred matrix has entries
-- `1/2` and `-1/2`; it equals the between-population matrix and the within-population matrix is
-- `0`, so the parenthesized sums of the norm identity give `1/2 = 1/2 + 0`.
example : (∑ i, ∑ ℓ, centered (fun (i : Fin 2) (_ : Fin 1) => (1 - i.val : ℝ)) i ℓ ^ 2) =
    (∑ i : Fin 2, ∑ _ℓ : Fin 1, ((1 - i.val : ℝ) - 1 / 2) ^ 2) +
      ∑ _i : Fin 2, ∑ _ℓ : Fin 1, (0 : ℝ) ^ 2 := by
  norm_num [centered, colMean, Fin.sum_univ_two]

end DomainsTest.Biology.PopulationGenetics.SpectralFSTWanted
