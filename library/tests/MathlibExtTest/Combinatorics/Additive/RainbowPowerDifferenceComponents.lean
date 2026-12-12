/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceComponents

open MetaMathlibExt

-- The boundary prime has no prime factors of p - 1 to check.
example : Nat.card (Quot fun a b : ZMod 2 => ∃ m n : ℕ, a ^ 2 ^ m = b ^ 2 ^ n) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply (card_powMap_components_eq_two_iff_of_even 2 2 ⟨1, rfl⟩ (by decide)).mpr
  intro q hq hdiv
  exact (hq.not_dvd_one hdiv).elim

-- Repeated factors are absorbed by iteration: 16 divides a power of 2, not 2 itself.
example : Nat.card (Quot fun a b : ZMod 17 => ∃ m n : ℕ, a ^ 2 ^ m = b ^ 2 ^ n) = 2 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply (card_powMap_components_eq_two_iff_of_even 17 2 ⟨1, rfl⟩ (by decide)).mpr
  intro q hq hdiv
  exact hq.dvd_of_dvd_pow (n := 4) hdiv

-- The factor 3 of 7 - 1 does not divide the exponent 2.
example : Nat.card (Quot fun a b : ZMod 7 => ∃ m n : ℕ, a ^ 2 ^ m = b ^ 2 ^ n) ≠ 2 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h
  exact (by decide : ¬ 3 ∣ 2)
    ((card_powMap_components_eq_two_iff_of_even 7 2 ⟨1, rfl⟩ (by decide)).mp h 3
      (by decide) (by decide))

-- The classification includes the prime 2, where there cannot be three components.
example : Nat.card (Quot fun a b : ZMod 2 => ∃ m n : ℕ, a ^ 3 ^ m = b ^ 3 ^ n) ≠ 3 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro h
  obtain ⟨m, hm, _⟩ := (card_powMap_components_eq_three_iff_of_odd 2 3 ⟨1, rfl⟩ (by decide)).mp h
  omega

-- Here (19 - 1) / 2 = 9 divides an iterate exponent, even though it does not divide 3.
example : Nat.card (Quot fun a b : ZMod 19 => ∃ m n : ℕ, a ^ 3 ^ m = b ^ 3 ^ n) = 3 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply (card_powMap_components_eq_three_iff_of_odd 19 3 ⟨1, rfl⟩ (by decide)).mpr
  refine ⟨9, rfl, fun q hq hdiv => ?_⟩
  exact hq.dvd_of_dvd_pow (n := 2) hdiv

-- Either 2 or an odd prime factor of (p - 1) / 2 can obstruct the criterion.
example : Nat.card (Quot fun a b : ZMod 5 => ∃ m n : ℕ, a ^ 3 ^ m = b ^ 3 ^ n) ≠ 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  obtain ⟨m, hm, hall⟩ :=
    (card_powMap_components_eq_three_iff_of_odd 5 3 ⟨1, rfl⟩ (by decide)).mp h
  have hm' : m = 2 := by omega
  exact (by decide : ¬ 2 ∣ 3) (hall 2 (by decide) (by simp [hm']))

example : Nat.card (Quot fun a b : ZMod 11 => ∃ m n : ℕ, a ^ 3 ^ m = b ^ 3 ^ n) ≠ 3 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro h
  obtain ⟨m, hm, hall⟩ :=
    (card_powMap_components_eq_three_iff_of_odd 11 3 ⟨1, rfl⟩ (by decide)).mp h
  have hm' : m = 5 := by omega
  exact (by decide : ¬ 5 ∣ 3) (hall 5 (by decide) (by simp [hm']))

-- In ZMod 3 an exact three-coloring is injective, so (0, 2, 1) is rainbow.
example (c : ZMod 3 → Fin 3) (hc : Function.Surjective c) :
    ∃ x y z : ZMod 3, x - y = z ^ 3 ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z := by
  have hinj : Function.Injective c :=
    ((Fintype.bijective_iff_surjective_and_card c).2 ⟨hc, by simp⟩).1
  exact ⟨0, 2, 1, by decide, hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩

-- In ZMod 5 the classes {0}, {1, 4}, and {2, 3} give a rainbow-free exact coloring.
private def cubeColor (a : ZMod 5) : Fin 3 :=
  if a = 0 then 0 else if a = 1 ∨ a = -1 then 1 else 2

example : Function.Surjective cubeColor := by decide

example : ∀ x y z : ZMod 5, x - y = z ^ 3 →
    ¬ (cubeColor x ≠ cubeColor y ∧ cubeColor y ≠ cubeColor z ∧ cubeColor x ≠ cubeColor z) := by
  decide

-- Among five residues taking four colors there is only one repeated pair. The triples
-- (3, 2, 1) and (0, 1, 4) share no pair, so at least one is rainbow.
private theorem one_rainbow_triple_of_surjective_on_five : ∀ a b c d e : Fin 4,
    (∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e) →
      (d ≠ c ∧ c ≠ b ∧ d ≠ b) ∨ (a ≠ b ∧ b ≠ e ∧ a ≠ e) := by
  decide

example (c : ZMod 5 → Fin 4) (hc : Function.Surjective c) :
    ∃ x y z : ZMod 5, x - y = z ^ 3 ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z := by
  have hcases : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  have h := one_rainbow_triple_of_surjective_on_five (c 0) (c 1) (c 2) (c 3) (c 4) (fun i => by
    obtain ⟨x, rfl⟩ := hc i
    rcases hcases x with rfl | rfl | rfl | rfl | rfl <;> simp)
  exact h.elim (fun h => ⟨3, 2, 1, by decide, h⟩) (fun h => ⟨0, 1, 4, by decide, h⟩)

example : sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod 3 → Fin r, Function.Surjective c →
    ∃ x y z : ZMod 3, x - y = z ^ 3 ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (rainbowNumber_powDiff_of_odd 3 3 (by decide) ⟨1, rfl⟩ (by decide)).1
    ⟨1, rfl, fun _ hq hd => (hq.not_dvd_one hd).elim⟩

example : sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod 5 → Fin r, Function.Surjective c →
    ∃ x y z : ZMod 5, x - y = z ^ 3 ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply (rainbowNumber_powDiff_of_odd 5 3 (by decide) ⟨1, rfl⟩ (by decide)).2
  rintro ⟨m, hm, hall⟩
  have : m = 2 := by omega
  exact (by decide : ¬ 2 ∣ 3) (hall 2 (by decide) (by simp [this]))
