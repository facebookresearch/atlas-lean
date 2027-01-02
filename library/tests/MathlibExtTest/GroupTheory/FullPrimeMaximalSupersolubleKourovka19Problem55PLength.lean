/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55PLength
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

open MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted
open Equiv Equiv.Perm

-- A group whose order is prime to `p` has `p`-length at most one.
example : PLengthLEOne (Perm (Fin 4)) 5 := by
  refine ⟨⊤, ⊤, inferInstance, inferInstance, le_rfl, ?_, ⟨0, by simp⟩, by simp⟩
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]
  decide

private theorem mem_of_coprime_index {G : Type*} [Group G] (L : Subgroup G) [L.Normal] {x : G}
    (h : L.index.Coprime (orderOf x)) : x ∈ L := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime h
  exact hm ▸ L.pow_mem (L.pow_index_mem x) m

-- The symmetric group on four letters does not have `2`-length at most one: `M` would contain
-- every transposition, and `N` every three-cycle, although `(0 1 2)(0 1 3)` has order two.
private theorem not_pLengthLEOne_perm_fin_four : ¬ PLengthLEOne (Perm (Fin 4)) 2 := by
  rintro ⟨N, M, _, _, -, hcard, ⟨k, hk⟩, hidx⟩
  obtain rfl : M = ⊤ := by
    rw [eq_top_iff, ← closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, rfl⟩
    refine mem_of_coprime_index M ?_
    rw [orderOf_eq_prime (p := 2) (by rw [sq, swap_mul_self]) (swap_eq_one_iff.not.mpr hij)]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hidx).symm
  rw [Subgroup.relIndex_top_right] at hk
  have h3 (x : Perm (Fin 4)) (hx : orderOf x = 3) : x ∈ N :=
    mem_of_coprime_index N (by rw [hk, hx]; exact Nat.Coprime.pow_left k (by decide))
  have h := N.mul_mem (h3 c[0, 1, 2] (orderOf_eq_prime (by decide) (by decide)))
    (h3 c[0, 1, 3] (orderOf_eq_prime (by decide) (by decide)))
  have h2 : orderOf (c[0, 1, 2] * c[0, 1, 3] : Perm (Fin 4)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  exact hcard (h2 ▸ N.orderOf_dvd_natCard h)

-- So the symmetric group on four letters, which is soluble, fails Monakhov's condition.
example : ¬ MaximalFullPrimeSupersoluble (Perm (Fin 4)) := fun h ↦
  not_pLengthLEOne_perm_fin_four
    (pLengthAtMostOne_holds _ (Equiv.Perm.isSolvable (by simp)) h 2 Nat.prime_two)
