/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.RankedHypergeometric
import Mathlib.Tactic.NormNum

/-! # Checks of the ranked hypergeometric enrichment test

The prefix p-value is the page's displayed sum, and a universe of four genes `{1, 2, 3, 4}` with the
pathway `{1, 2}` and the ranked list `[1, 3, 2]` has prefix counts `1, 1, 2`. -/

open Finset Domains.Biology.Omics.RankedHypergeometric

-- The prefix p-value is the page's sum `∑_{x = kₙ}^{min(n, K)} C(K, x) C(N - K, n - x) / C(N, n)`
-- for every prefix length `n ≤ N`.
example {Gene : Type*} [DecidableEq Gene] (U S : Finset Gene) (l : List Gene) (hS : S ⊆ U)
    (hl : l.Nodup) (hlU : ∀ g ∈ l, g ∈ U) (n : ℕ) (hn : n ≤ U.card) :
    prefixPValue U S l hS hl hlU n =
      ∑ x ∈ Icc (prefixPathwayCount U S l hS hl hlU n) (min n S.card),
        ((S.card.choose x : ℝ) * ((U.card - S.card).choose (n - x) : ℝ)) / U.card.choose n := by
  rw [prefixPValue, Domains.Biology.Omics.MinimumHypergeometric.hypergeometricUpperTail_eq
    (card_le_card hS) hn, min_comm]

-- The prefix counts of the list `[1, 3, 2]` against the pathway `{1, 2}`.
example :
    prefixPathwayCount ({1, 2, 3, 4} : Finset ℕ) {1, 2} [1, 3, 2] (by decide) (by decide)
        (by decide) 1 = 1 ∧
      prefixPathwayCount ({1, 2, 3, 4} : Finset ℕ) {1, 2} [1, 3, 2] (by decide) (by decide)
        (by decide) 2 = 1 ∧
      prefixPathwayCount ({1, 2, 3, 4} : Finset ℕ) {1, 2} [1, 3, 2] (by decide) (by decide)
        (by decide) 3 = 2 := by
  decide
