/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SumFreeAbelianGroupsLargestSumFreeCardUnivEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace MetaMathlibExt

example : largestSumFreeCard (Set.univ : Set (ZMod 5)) = 2 := by
  have htype : IsTypeOneGroup (ZMod 5) 5 := by
    refine ⟨by decide, rfl, by simp, fun q hq _ hd => ?_⟩
    rw [ZMod.card] at hd
    exact ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd).ge
  have h := (largestSumFreeCard_univ_eq (G := ZMod 5)).1 5 htype
  norm_num [ZMod.card] at h
  exact_mod_cast h

example : largestSumFreeCard (Set.univ : Set (ZMod 3 × ZMod 3)) = 3 := by
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = 3 * 3 := by
    simp [Fintype.card_prod, ZMod.card]
  have hn (q : ℕ) (hq : q.Prime) (hm : q % 3 = 2) (hd : q ∣ 3 * 3) : False := by
    have hd' : q ∣ 3 := (hq.dvd_mul.mp hd).elim id id
    have he := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd'
    omega
  have h := (largestSumFreeCard_univ_eq (G := ZMod 3 × ZMod 3)).2.1
  rw [hcard] at h
  have he := h hn (by decide)
  norm_num at he
  exact_mod_cast he

example : largestSumFreeCard (Set.univ : Set (ZMod 7 × ZMod 7)) = 14 := by
  have hcard : Fintype.card (ZMod 7 × ZMod 7) = 7 * 7 := by
    simp [Fintype.card_prod, ZMod.card]
  have hn (q : ℕ) (hq : q.Prime) (hm : q % 3 = 2) (hd : q ∣ 7 * 7) : False := by
    have hd' : q ∣ 7 := (hq.dvd_mul.mp hd).elim id id
    have he := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd'
    omega
  have h := (largestSumFreeCard_univ_eq (G := ZMod 7 × ZMod 7)).2.2
  rw [hcard, AddMonoid.exponent_prod, ZMod.exponent, lcm_eq_nat_lcm, Nat.lcm_self] at h
  have he := h hn (by decide)
  norm_num at he
  exact_mod_cast he

end MetaMathlibExt
