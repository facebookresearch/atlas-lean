/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PGroupOrderDividesAutKourovka12Problem77

open MathlibExt.GroupTheory.PGroupOrderDividesAutKourovka12Problem77Wanted

private lemma counterexample (p : ℕ) (hp : p.Prime) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P ∧ ¬ IsCyclic P ∧
      p ^ 2 < Nat.card P ∧ ¬ Nat.card P ∣ Nat.card (MulAut P) := by
  by_contra h
  apply pGroupOrderDividesAutOrder_refuted
  refine ⟨p, hp, fun P g f hP hc hs ↦ ?_⟩
  exact of_not_not fun hd ↦ h ⟨P, g, f, hP, hc, hs, hd⟩

-- For the smallest prime, the group order is at least eight.
example : ∃ (P : Type) (_ : Group P) (_ : Finite P) (k : ℕ),
    3 ≤ k ∧ Nat.card P = 2 ^ k ∧ ¬ IsCyclic P ∧ ¬ 2 ^ k ∣ Nat.card (MulAut P) := by
  obtain ⟨P, g, f, hp, hc, hs, hd⟩ := counterexample 2 Nat.prime_two
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
  rw [hk] at hs hd
  refine ⟨P, g, f, k, ?_, hk, hc, hd⟩
  exact Nat.lt_of_not_ge fun h ↦ hs.not_ge (Nat.pow_le_pow_right (by decide) h)
