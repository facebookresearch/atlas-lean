/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FiniteAbelian.CyclicOfTorsionPrime

#check @isAddCyclic_of_natCard_torsionBy_prime_le

/-- A group of order `p^m` whose `p`-torsion has at most `p` elements is cyclic: the abstract
statement, with the hypotheses as variables. -/
example {G : Type*} [AddCommGroup G] {p m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ m)
    (hpG : Nat.card (Submodule.torsionBy ℤ G (p : ℤ)) ≤ p) : IsAddCyclic G :=
  isAddCyclic_of_natCard_torsionBy_prime_le hp hG hpG

/-- Conversely, `ℤ/2 × ℤ/2` is not cyclic, so its `2`-torsion has more than `2` elements. -/
example (h : Nat.card (Submodule.torsionBy ℤ (ZMod 2 × ZMod 2) ((2 : ℕ) : ℤ)) ≤ 2) : False := by
  have hc := isAddCyclic_of_natCard_torsionBy_prime_le (G := ZMod 2 × ZMod 2) (m := 2)
    Nat.prime_two (by simp) h
  have := coprime_card_of_isAddCyclic_prod (ZMod 2) (ZMod 2)
  simp at this
