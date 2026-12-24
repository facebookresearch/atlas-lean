/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.MaximalDisjointPrime

/-!
# Tests for ideals maximal among those disjoint from a multiplicative subset
-/

-- The zero ideal of `ℤ` misses the powers of `2`, so some ideal is maximal among those missing
-- them, and it is prime.
example : ∃ 𝔟 : Ideal ℤ, 𝔟.IsPrime ∧ Disjoint (𝔟 : Set ℤ) (Submonoid.powers (2 : ℤ)) := by
  have h : Disjoint ((⊥ : Ideal ℤ) : Set ℤ) (Submonoid.powers (2 : ℤ)) := by
    refine Set.disjoint_left.mpr fun x hx hxS => ?_
    obtain ⟨n, rfl⟩ := hxS
    simp at hx
  obtain ⟨⟨𝔟, h𝔟⟩, hprime⟩ := Ideal.exists_maximal_disjoint_and_isPrime _ ⊥ h
  exact ⟨𝔟, hprime 𝔟 h𝔟, h𝔟.1.2⟩

-- With the multiplicative subset `{1}`, a maximal element containing a proper ideal is prime.
example {R : Type*} [CommRing R] (𝔞 : Ideal R) (h𝔞 : Disjoint (𝔞 : Set R) (⊥ : Submonoid R))
    (𝔟 : Ideal R) (h𝔟 : Maximal (fun 𝔟 : Ideal R => 𝔞 ≤ 𝔟 ∧ Disjoint (𝔟 : Set R)
      (⊥ : Submonoid R)) 𝔟) : 𝔟.IsPrime :=
  (Ideal.exists_maximal_disjoint_and_isPrime ⊥ 𝔞 h𝔞).2 𝔟 h𝔟
