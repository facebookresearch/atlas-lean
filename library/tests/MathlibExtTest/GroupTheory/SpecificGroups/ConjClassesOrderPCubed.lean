/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecificGroups.ConjClassesOrderPCubed

/-- A nonabelian group of order `8` has `5` conjugacy classes. -/
example {G : Type*} [Group G] (hG : Nat.card G = 8) (hnc : ¬ IsMulCommutative G) :
    Nat.card (ConjClasses G) = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := (IsPGroup.card_conjClasses_of_card_eq_prime_pow_three (p := 2)
    (by rw [hG]; norm_num) hnc).1
  rw [h]
  norm_num

/-- In a nonabelian group of order `27`, every nontrivial conjugacy class has `3` elements. -/
example {G : Type*} [Group G] (hG : Nat.card G = 27) (hnc : ¬ IsMulCommutative G)
    (c : ConjClasses G) (hc : c ∈ ConjClasses.noncenter G) : Nat.card c.carrier = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (IsPGroup.card_conjClasses_of_card_eq_prime_pow_three (p := 3)
    (by rw [hG]; norm_num) hnc).2.2.2 c hc
