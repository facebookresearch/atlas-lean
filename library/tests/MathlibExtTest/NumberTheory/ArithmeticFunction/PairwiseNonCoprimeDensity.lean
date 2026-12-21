/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.PairwiseNonCoprimeDensity

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.PairwiseNonCoprimeDensity

-- With two vertices the empty graph and the single edge contribute with opposite signs.
example : (∑' n : Fin 2 → ℕ,
      (∑ d ∈ Fintype.piFinset (fun i => Nat.divisors (n i + 1)),
          (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (if coprimePairCount (fun i => (n i + 1) / d i) = 0 then 1 else 0)) /
        ∏ i, ((n i : ℝ) + 1)) =
    1 - coprimalityDensity ({(0, 1)} : Finset (Fin 2 × Fin 2)) := by
  rw [pairwise_non_coprime_density_eq_tsum_moebius_conv le_rfl]
  have h : (univ.filter fun e : Fin 2 × Fin 2 => e.1 < e.2) = {(0, 1)} := by decide
  have h₁ : powersetCard 1 ({(0, 1)} : Finset (Fin 2 × Fin 2)) = {{(0, 1)}} := by decide
  rw [h, show 2 * (2 - 1) / 2 = 1 by decide, sum_range_succ, h₁]
  simp [coprimalityDensity_empty, sub_eq_add_neg]

end MathlibExtTest.NumberTheory.ArithmeticFunction.PairwiseNonCoprimeDensity
