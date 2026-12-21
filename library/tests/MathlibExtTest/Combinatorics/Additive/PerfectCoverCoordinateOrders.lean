/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Additive.PerfectCoverCoordinateOrders
import MathlibExt.Combinatorics.Additive.PerfectCoverUniqueSubsetSums

open MetaMathlibExt MetaMathlibExt.PerfectSubsetSumCover

private def basis : Fin 3 → ZMod 2 × ZMod (2 ^ 2) := ![(1, 0), (0, 1), (0, 2)]

-- Each of the eight residues of the product has exactly one representation.
private theorem basis_perfect : IsPerfectMCover 1 basis := by
  simp only [isPerfectMCover_iff_coverCount, coverCount_eq_one_iff, ExistsUnique]
  decide

private def cover : Fin 4 → ZMod 2 × ZMod (2 ^ 2) := Fin.cons (1, 0) basis

-- The repeated entry makes this a 2-cover, not a set enumerated without repetition.
private theorem cover_perfect : IsPerfectMCover 2 cover := by
  rw [isPerfectMCover_iff_coverCount]
  intro x
  have hcount := (isPerfectMCover_iff_coverCount _ _).mp basis_perfect
  rw [cover, coverCount_cons, hcount x, hcount (x - (1, 0))]

example : ∃ i, addOrderOf (cover i).2 = 2 :=
  exists_snd_addOrderOf_of_isPerfectMCover (r := 1) (by decide) cover_perfect 1 (by decide) (by decide)

example : ∃ i, addOrderOf (cover i).2 = 4 :=
  exists_snd_addOrderOf_of_isPerfectMCover (r := 1) (by decide) cover_perfect 2 (by decide) (by decide)

-- At n = 0 the range of requested orders is empty, even for an empty family.
example : ∀ j : ℕ, 1 ≤ j → j ≤ 0 → ∃ _i : Fin 0, addOrderOf (0 : ZMod (2 ^ 0)) = 2 ^ j := by
  let s : Fin 0 → ZMod 1 × ZMod (2 ^ 0) := fun _ => (0, 0)
  have hs : IsPerfectMCover 1 s := by
    simp only [isPerfectMCover_iff_coverCount, coverCount_eq_one_iff, ExistsUnique]
    decide
  exact exists_snd_addOrderOf_of_isPerfectMCover (r := 0) (n := 0) (by decide) hs

private def family : Fin 3 → ZMod (2 ^ 2) := fun i => (basis i).2

-- Projecting the checked product cover to the second factor gives the 2-cover [0, 1, 2].
private theorem family_perfect : IsPerfectMCover 2 family :=
  (isPerfectMCover_fst_snd (m := 1) (n := 2) (by decide) (by decide) basis_perfect).2

-- Independently of the cover counts, the entries 2 and 1 have orders 2 and 4.
private theorem family_orders : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∃ i, addOrderOf (family i) = 2 ^ j := by
  intro j hj hj'
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · exact ⟨2, addOrderOf_eq_prime (p := 2) (by decide) (by decide)⟩
  · exact ⟨1, addOrderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)⟩

example : ∃ m, IsPerfectMCover m family :=
  (exists_isPerfectMCover_zmod_iff family).mpr family_orders

example : ∃ i, addOrderOf (family i) = 4 :=
  (exists_isPerfectMCover_zmod_iff family).mp ⟨2, family_perfect⟩ 2 (by decide) (by decide)
