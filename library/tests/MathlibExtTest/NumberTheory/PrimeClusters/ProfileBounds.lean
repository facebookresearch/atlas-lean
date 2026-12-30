/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.ProfileBounds

open MathlibExt.NumberTheory.PrimeClusters Finset Filter

-- Remove the prime factors of a nonsquarefree modulus and the specified prime.
example : 5 ∈ sievePrimes 12 7 11 ∧ 2 ∉ sievePrimes 12 7 11 ∧ 7 ∉ sievePrimes 12 7 11 := by
  simp only [sievePrimes, mem_erase, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primeFactors]
  decide

-- Omitting an already absent prime leaves the other primes intact.
example : 7 ∈ sievePrimes 12 3 7 := by
  simp only [sievePrimes, mem_erase, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primeFactors]
  decide

-- The quantitative gain holds uniformly in a moving omitted prime.
example : ∃ D : ℕ, ∀ W : ℕ, 0 < W →
    (∀ p : ℕ, p.Prime → p ≤ D → p ∣ W) →
    ∀ᶠ Y : ℕ in Filter.atTop, ∀ e : ℕ, e.Prime →
      0 < profileMoment (sievePrimes W e (Y ^ (2 ^ 1))) (sieveRadius 1 Y) Y 1
        ({0} : Finset (Fin (2 ^ 1))) := by
  obtain ⟨c,hc,h⟩ := profile_gain
  obtain ⟨D,hD⟩ := h 1 one_pos
  refine ⟨D,fun W hW hw ↦ ?_⟩
  filter_upwards [hD W hW hw, Filter.eventually_gt_atTop 1] with Y hY hy
  intro e he
  obtain ⟨J,hj,_,hl⟩ := hY e he
  have ht := Nat.totient_pos.mpr hW
  have hlog := Real.log_pos (show (1 : ℝ) < Y by exact_mod_cast hy)
  exact lt_of_lt_of_le (by positivity) (hl 0)
