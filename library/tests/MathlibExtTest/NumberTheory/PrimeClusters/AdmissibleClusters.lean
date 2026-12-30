/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.AdmissibleClusters

open MathlibExt.NumberTheory.PrimeClusters Finset

open MetaMathlibExt

-- Distinct shifts give a pair of positive primes, even when the shifts are negative.
example : ∃ k : ℕ, ∀ H : Finset ℤ, IsAdmissibleFinset H → k ≤ H.card →
    {n : ℤ | ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ (n + x).toNat.Prime ∧ (n + y).toNat.Prime}.Infinite := by
  obtain ⟨k,hk⟩ := maynard_tao_admissible_tuples 2 le_rfl
  refine ⟨k,fun H hH hc ↦ Set.Infinite.mono ?_ (hk H hH hc)⟩
  intro n hn
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hn
  exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,hxy,
    (mem_filter.mp hx).2,(mem_filter.mp hy).2⟩

-- Force the translates into the class -1 modulo four.
example : ∃ k : ℕ, ∀ H : Finset ℤ, IsAdmissibleFinset H → k ≤ H.card →
    (∀ t ∈ H, (t : ZMod 4) = 0) →
    {n : ℤ | (n : ZMod 4) = -1 ∧ 3 ≤ (H.filter (fun t ↦ (n + t).toNat.Prime)).card}.Infinite := by
  obtain ⟨k,hk⟩ := maynard_tao_admissible_tuples_mod 3 (by decide)
  refine ⟨k,fun H hH hc ht ↦ hk H hH hc 4 (by decide) (-1) ?_⟩
  intro t h
  rw [ht t h,add_zero]
  exact isUnit_one.neg
