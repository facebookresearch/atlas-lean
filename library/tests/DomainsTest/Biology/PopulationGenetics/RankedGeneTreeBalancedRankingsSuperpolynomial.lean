/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.RankedGeneTreeBalancedRankingsSuperpolynomial

/-! # Tests for superpolynomial growth of balanced rankings -/

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeBalancedRankingsSuperpolynomial

open Domains.Biology.PopulationGenetics.RankedGeneTree
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset

private def pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : LineagePair n := ⟨{a, b}, card_pair h⟩

private def quartet : RankedHistory (2 ^ 2)
  | ⟨0, _⟩ => pair (n := 4) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 3) 1 2 (by decide)
  | ⟨2, _⟩ => pair (n := 2) 0 1 (by decide)

/-- Each leaf of the balanced quartet lies in two internal clades. The two cherry
mergers can be performed in either order. -/
example :
    (∀ a : Fin (2 ^ 2), ((topology quartet).filter fun B => a ∈ B ∧ 1 < B.card).card = 2) ∧
    (rankings (2 ^ 2) (topology quartet)).card = 2 := by decide +kernel

/-- Eventually the count exceeds the sum of two consecutive powers of the sample size. -/
example (d : ℕ) : ∃ k₀, ∀ k ≥ k₀, ∀ G : RankedHistory (2 ^ k),
    (∀ a : Fin (2 ^ k), ((topology G).filter fun B => a ∈ B ∧ 1 < B.card).card = k) →
    (2 ^ k) ^ d + (2 ^ k) ^ (d + 1) < (rankings (2 ^ k) (topology G)).card := by
  obtain ⟨k₀, hk₀⟩ := balanced_rankings_superpolynomial 2 (d + 1)
  refine ⟨k₀, fun k hk G hG => ?_⟩
  have hle : (2 ^ k) ^ d ≤ (2 ^ k) ^ (d + 1) :=
    Nat.pow_le_pow_right (pow_pos (by decide) _) (Nat.le_succ _)
  exact (by simpa only [two_mul] using Nat.add_le_add_right hle ((2 ^ k) ^ (d + 1)) :
    (2 ^ k) ^ d + (2 ^ k) ^ (d + 1) ≤ 2 * (2 ^ k) ^ (d + 1)).trans_lt (hk₀ k hk G hG)

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeBalancedRankingsSuperpolynomial
