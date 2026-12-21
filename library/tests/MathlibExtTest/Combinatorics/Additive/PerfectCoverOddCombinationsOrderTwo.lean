/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.PerfectCoverOddCombinationsOrderTwo

open MetaMathlibExt MetaMathlibExt.PerfectSubsetSumCover

-- The empty part of the cover `{1, 2}` has no order-two odd combination.
example : ¬ ∃ h : ZMod 4, h ∈ oddCombinations ∅ ∧ addOrderOf h = 2 := by
  simp [oddCombinations_empty]

-- Dropping the hypothesis on the entries matters: `{2}` has exactly one order-two combination.
example : ∃! h : ZMod 4, h ∈ oddCombinations {2} ∧ addOrderOf h = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : addOrderOf (2 : ZMod 4) = 2 := addOrderOf_eq_prime (by decide) (by decide)
  refine ⟨2, ⟨mem_oddCombinations_of_mem (Finset.mem_singleton_self 2), hord⟩, ?_⟩
  rintro y ⟨-, hy⟩
  have hy' : (2 : ℕ) • y = 0 := hy ▸ addOrderOf_nsmul_eq_zero y
  rcases (by decide : ∀ y : ZMod 4, (2 : ℕ) • y = 0 → y = 0 ∨ y = 2) y hy' with rfl | heq
  · simp at hy
  · exact heq

-- Apply the public theorem to the empty part of the concrete perfect cover of `ZMod 4`.
example : ¬ ∃! h : ZMod 4, h ∈ oddCombinations ∅ ∧ addOrderOf h = 2 :=
  not_existsUnique_addOrderOf_two_mem_oddCombinations (n := 2) (ZMod.card 4)
    isPerfectCover_zmod_four.1 (Finset.empty_subset _) (by simp)

private def coverFourTwo : Finset (ZMod (2 ^ 2) × ZMod (2 ^ 1)) :=
  {(1, 0), (2, 0), (0, 1)}

private theorem coverFourTwo_perfect : IsPerfectCover coverFourTwo := by
  decide +kernel

-- The subset-sum multiplicity at a mixed coordinate is exactly one.
example : coverCount (fun x : coverFourTwo => (x : ZMod (2 ^ 2) × ZMod (2 ^ 1))) (3, 1) = 1 := by
  decide +kernel

example : ∃ x ∈ coverFourTwo, addOrderOf x = 2 :=
  exists_addOrderOf_eq_two_of_isPerfectCover (m := 2) (n := 1) (by decide) coverFourTwo_perfect

-- A trivial first factor is included; the product itself must be nontrivial.
private def coverCyclicFour : Finset (ZMod (2 ^ 0) × ZMod (2 ^ 2)) := {(0, 1), (0, 2)}

private theorem coverCyclicFour_perfect : IsPerfectCover coverCyclicFour := by
  decide +kernel

example : ∃ x ∈ coverCyclicFour, addOrderOf x = 2 :=
  exists_addOrderOf_eq_two_of_isPerfectCover (m := 0) (n := 2) (by decide) coverCyclicFour_perfect
