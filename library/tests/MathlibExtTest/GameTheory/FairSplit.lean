/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairSplit
import Mathlib.Tactic

open MathlibExt.GameTheory.FairSplit Finset
open scoped BigOperators

namespace MathlibExtTest.FairSplit

-- Include the empty and one-bidder splits, outside the quarter-bound hypothesis.
example : smaller 0 = 0 ∧ smaller 1 = 0 := by
  constructor
  · simp [smaller]
  · norm_num [exact_smaller 1 (by decide)]

-- Odd and even pairs agree after normalization, not in their unnormalized counts.
example : smaller 4 = 5 / 4 ∧ smaller 5 = 25 / 16 ∧ smaller 6 = 33 / 16 := by
  norm_num [exact_smaller 4 (by decide), exact_smaller 5 (by decide), exact_smaller 6 (by decide),
    Nat.choose]

-- If both targets are paid at a balanced partition, receipts can exceed the smaller count.
-- For two marked bidders exactly two of four equiprobable partitions are balanced.
private def bothPaid (S : Finset (Fin 2)) : ℝ := if S.card = 1 then 2 else 0

example : (𝔼 S : Finset (Fin 2), bothPaid S) = 1 ∧ smaller 2 = 1 / 2 := by
  constructor
  · have group := sum_powerset_apply_card (x := (univ : Finset (Fin 2)))
        (fun i => if i = 1 then (2 : ℝ) else 0)
    rw [expect_eq_sum_div_card]; simp only [powerset_univ, card_univ, Fintype.card_fin] at group
    unfold bothPaid; rw [group]; norm_num [sum_range_succ, Nat.choose]
  · norm_num [exact_smaller 2 (by decide)]

example (p : ℝ) (hp : 0 ≤ p) (A B rev : Finset (Fin 4) → ℝ)
    (hA : ∀ S, p * S.card ≤ A S) (hB : ∀ S, p * (4 - S.card : ℕ) ≤ B S)
    (hrev : ∀ S, min (A S) (B S) ≤ rev S) : p * (5 / 4) ≤ 𝔼 S, rev S := by
  have h := (sample_target_bound 4 (by decide) p hp A B rev hA hB hrev).2
  norm_num [exact_smaller 4 (by decide), Nat.choose] at h ⊢
  exact h

end MathlibExtTest.FairSplit
