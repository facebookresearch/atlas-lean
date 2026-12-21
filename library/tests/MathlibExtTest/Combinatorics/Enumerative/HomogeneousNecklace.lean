/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.HomogeneousNecklace
import MathlibExt.Combinatorics.Enumerative.IdentityProductNecklacePiCyclic

/-! # Tests for the homogeneous necklace count and cyclic adjacent differences -/

open MetaMathlibExt

private abbrev C₂ := Multiplicative (ZMod 2)

-- A one-entry tuple has no nontrivial adjacent difference.
example (x : Fin 1 → C₂) : (cyclicTupleDifference x).val 0 = 1 := by
  rw [cyclicTupleDifference_apply]
  simp

-- At the middle and last bead of (1, (0 1), (1 2)), composition is ordered and wraps to 1.
example :
    let x : Fin 3 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 1, Equiv.swap 1 2]
    (cyclicTupleDifference x).val 1 = Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (cyclicTupleDifference x).val 2 = Equiv.swap 1 2 := by
  dsimp only
  rw [cyclicTupleDifference_apply, cyclicTupleDifference_apply]
  decide

private abbrev necklaceOrbit {n : ℕ} (x : Fin n → C₂) : Set (Fin n → C₂) :=
  {y | ∃ (m : ℕ) (h : C₂), y = fun i => h * x ((finRotate n ^ m) i)}

-- With one coordinate, a single left multiplier sends any bead to any other bead.
example : (Set.ncard {O : Set (Fin 1 → C₂) | ∃ x, O = necklaceOrbit x} : ℚ) = 1 := by
  have h (x : Fin 1 → C₂) : necklaceOrbit x = Set.univ := by
    ext y
    refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨0, y 0 * (x 0)⁻¹, funext fun i => ?_⟩⟩
    rw [Subsingleton.elim i 0]
    simp
  simp only [h, exists_const, Set.ofPred_eq_eq_singleton, Set.ncard_singleton, Nat.cast_one]

-- For C₂ and length two, the two classes are the constant and the nonconstant tuples.
-- A permutation and a left multiplier preserve this distinction. Within either class,
-- a left multiplier alone suffices (verified by finite enumeration of the two colors).
private theorem necklaceOrbit_two_iff (x y : Fin 2 → C₂) :
    y ∈ necklaceOrbit x ↔ (x 0 = x 1 ↔ y 0 = y 1) := by
  constructor
  · rintro ⟨m, g, rfl⟩
    have h (σ : Equiv.Perm (Fin 2)) : x 0 = x 1 ↔ x (σ 0) = x (σ 1) := by
      have hx : ∀ a b : Fin 2, a ≠ b → (x 0 = x 1 ↔ x a = x b) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
      exact hx _ _ (σ.injective.ne (by decide))
    simpa only [mul_right_inj] using h (finRotate 2 ^ m)
  · have h : ∀ a b : Fin 2 → C₂,
        (a 0 = a 1 ↔ b 0 = b 1) → ∃ g : C₂, b = fun i => g * a i := by decide
    intro he
    obtain ⟨g, hg⟩ := h x y he
    exact ⟨0, g, by simpa using hg⟩

example : (Set.ncard {O : Set (Fin 2 → C₂) | ∃ x, O = necklaceOrbit x} : ℚ) = 2 := by
  let a : Fin 2 → C₂ := ![1, 1]
  let b : Fin 2 → C₂ := ![1, Multiplicative.ofAdd 1]
  have ha : a 0 = a 1 := by decide
  have hb : b 0 ≠ b 1 := by decide
  have hone : necklaceOrbit a ≠ necklaceOrbit b := by
    intro h
    have hm : a ∈ necklaceOrbit a := (necklaceOrbit_two_iff a a).2 Iff.rfl
    rw [h, necklaceOrbit_two_iff] at hm
    exact hb (hm.mpr ha)
  have hset : {O : Set (Fin 2 → C₂) | ∃ x, O = necklaceOrbit x} =
      {necklaceOrbit a, necklaceOrbit b} := by
    ext O
    constructor
    · rintro ⟨x, rfl⟩
      have horbit (y : Fin 2 → C₂) (h : x 0 = x 1 ↔ y 0 = y 1) :
          necklaceOrbit x = necklaceOrbit y := by
        ext z
        simp only [necklaceOrbit_two_iff, h]
      by_cases hx : x 0 = x 1
      · rw [horbit a (iff_of_true hx ha)]
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
          (horbit b (iff_of_false hx hb)))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro (rfl | rfl)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
  rw [hset, Set.ncard_pair hone]
  norm_num

-- Client: at length two the divisor formula also gives two orbits.
example : (Set.ncard {O : Set (Fin 2 → C₂) | ∃ x, O = necklaceOrbit x} : ℚ) = 2 := by
  rw [homogeneousNecklace_count C₂ 2 (by decide), show Nat.divisors 2 = {1, 2} from rfl]
  simp only [Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    card_pow_eq_one_zmod, Fintype.card_multiplicative, ZMod.card]
  norm_num [Nat.totient_prime Nat.prime_two]
