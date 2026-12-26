/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Hash.UniversalHashingGames
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.UniversalHashing.Tests

open Cslib.Algorithms.Lean.UniversalHashing (not_isUniversal_empty)
open Cslib.Crypto.BoundedUniversalHashing (IsBoundedUniversal)
open Cslib.Crypto.Framework (winProb winProb_le_one)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

local notation:max "Pairs" M:arg => {p : M × M // Prod.fst p ≠ Prod.snd p}

-- Integer outputs make the sign visible and also exercise the infinite output type.
-- At key false the hashes are (0, 0, 2); at key true they are (0, 1, 2).
private def hash (k : Bool) (m : Fin 3) : ℤ := if !k && m == 1 then 0 else m.val

private def p01 : Pairs (Fin 3) := ⟨(0, 1), by decide⟩
private def p02 : Pairs (Fin 3) := ⟨(0, 2), by decide⟩

open Classical in
private theorem collision_pure (p : Pairs (Fin 3)) :
    winProb (collisionGame hash (PMF.pure p)) =
      ((Finset.univ.filter fun k => hash k p.1.1 = hash k p.1.2).card : ℝ) / 2 := by
  have h := winProb_collisionGame_map hash (PMF.pure ()) (fun _ => p)
  simp only [PMF.pure_map, tsum_fintype, Fintype.sum_unique, PMF.pure_apply_self,
    ENNReal.toReal_one, one_mul, Fintype.card_bool, Nat.cast_ofNat] at h
  convert h using 3
  congr 1
  ext k
  simp

open Classical in
private theorem difference_pure (p : Pairs (Fin 3)) (δ : ℤ) :
    winProb (differenceGame hash (PMF.pure (p, δ))) =
      ((Finset.univ.filter fun k => hash k p.1.1 - hash k p.1.2 = δ).card : ℝ) / 2 := by
  simpa only [PMF.pure_map, tsum_fintype, Fintype.sum_unique, PMF.pure_apply_self,
    ENNReal.toReal_one, one_mul, Fintype.card_bool, Nat.cast_ofNat] using
    winProb_differenceGame_map hash (PMF.pure ()) (fun _ => (p, δ))

open Classical in
private theorem collision_keys_01 :
    (Finset.univ.filter fun k => hash k p01.1.1 = hash k p01.1.2) = {false} := by
  ext k
  cases k <;> norm_num [hash, p01]

open Classical in
private theorem collision_keys_02 :
    (Finset.univ.filter fun k => hash k p02.1.1 = hash k p02.1.2) = ∅ := by
  ext k
  cases k <;> norm_num [hash, p02]

private theorem collision_half : winProb (collisionGame hash (PMF.pure p01)) = 1 / 2 := by
  rw [collision_pure, collision_keys_01]
  simp

example : winProb (collisionGame hash (PMF.pure p02)) = 0 := by
  rw [collision_pure, collision_keys_02]
  simp

-- The only winning (coin, key) is (false, false), out of four equally likely outcomes.
example : winProb (collisionGame hash ((uniformOfFintype Bool).map
    fun b => if b then p02 else p01)) = 1 / 4 := by
  rw [winProb_collisionGame_map, tsum_fintype, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [collision_keys_01, collision_keys_02]
  norm_num [uniformOfFintype_apply]

open Classical in
private theorem difference_keys_01_zero :
    (Finset.univ.filter fun k => hash k p01.1.1 - hash k p01.1.2 = 0) = {false} := by
  ext k
  cases k <;> norm_num [hash, p01]

open Classical in
private theorem difference_keys_01_neg :
    (Finset.univ.filter fun k => hash k p01.1.1 - hash k p01.1.2 = -1) = {true} := by
  ext k
  cases k <;> norm_num [hash, p01]

open Classical in
private theorem difference_keys_01_pos :
    (Finset.univ.filter fun k => hash k p01.1.1 - hash k p01.1.2 = 1) = ∅ := by
  ext k
  cases k <;> norm_num [hash, p01]

example : winProb (differenceGame hash (PMF.pure (p01, 0))) = 1 / 2 := by
  rw [difference_pure, difference_keys_01_zero]
  simp

example : winProb (differenceGame hash (PMF.pure (p01, -1))) = 1 / 2 := by
  rw [difference_pure, difference_keys_01_neg]
  simp

example : winProb (differenceGame hash (PMF.pure (p01, 1))) = 0 := by
  rw [difference_pure, difference_keys_01_pos]
  simp

-- A fair coin guesses either -1 or the impossible difference +1 for the same pair.
example : winProb (differenceGame hash ((uniformOfFintype Bool).map
    fun b => (p01, if b then 1 else -1))) = 1 / 4 := by
  rw [winProb_differenceGame_map, tsum_fintype, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [difference_keys_01_neg, difference_keys_01_pos]
  norm_num [uniformOfFintype_apply]

-- Only false can be a colliding key on a distinct pair, since the true-key hash is injective.
open Classical in
private theorem collision_count_le_one (p : Pairs (Fin 3)) :
    (Finset.univ.filter fun k => hash k p.1.1 = hash k p.1.2).card ≤ 1 := by
  rw [← Finset.card_singleton false]
  apply Finset.card_le_card
  intro k hk
  cases k
  · exact Finset.mem_singleton_self false
  · have heq := (Finset.mem_filter.mp hk).2
    simp only [hash, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
      Int.natCast_inj] at heq
    exact (p.2 (Fin.ext heq)).elim

private theorem collision_le_half (μ : PMF (Pairs (Fin 3))) :
    winProb (collisionGame hash μ) ≤ 1 / 2 := by
  classical
  have hsum : (∑ p : Pairs (Fin 3), (μ p).toReal) = 1 := by
    rw [← ENNReal.toReal_one, ← μ.tsum_coe, ENNReal.tsum_toReal_eq μ.apply_ne_top, tsum_fintype]
  rw [← PMF.map_id μ, winProb_collisionGame_map, tsum_fintype]
  calc _ ≤ ∑ p : Pairs (Fin 3), (μ p).toReal * (1 / 2) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simp only [id_eq, Fintype.card_bool, Nat.cast_ofNat]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        have h := collision_count_le_one p
        exact_mod_cast h
    _ = 1 / 2 := by rw [← Finset.sum_mul, hsum, one_mul]

-- The maximizing collision success is exactly 1/2, whereas a bound of 1/3 is false.
example : winProb (collisionGame hash (PMF.pure p01)) = 1 / 2 ∧
    ∀ μ : PMF (Pairs (Fin 3)), winProb (collisionGame hash μ) ≤ 1 / 2 :=
  ⟨collision_half, collision_le_half⟩

example : ¬ IsBoundedUniversal hash (1 / 3) := by
  intro h
  have hwin := (universal_iff_collisionGame hash (by norm_num)).mp h (PMF.pure p01)
  rw [collision_half] at hwin
  norm_num at hwin

example : IsBoundedUniversal hash (1 / 2) :=
  (universal_iff_collisionGame hash (by norm_num)).mpr collision_le_half

open Classical in
private theorem difference_keys_02_neg_two :
    (Finset.univ.filter fun k => hash k p02.1.1 - hash k p02.1.2 = -2) = Finset.univ := by
  ext k
  cases k <;> norm_num [hash, p02]

private theorem difference_one : winProb (differenceGame hash (PMF.pure (p02, -2))) = 1 := by
  rw [difference_pure, difference_keys_02_neg_two, Finset.card_univ]
  norm_num

-- Reverse direction of the difference criterion: failure is visible in the two-key count.
example (h : ∀ μ : PMF (Pairs (Fin 3) × ℤ), winProb (differenceGame hash μ) ≤ 1 / 2) :
    False := by
  have hcount := (difference_universal_iff_differenceGame hash (by norm_num)).mpr h p02 (-2)
  have hwins (k : Bool) : hash k p02.1.1 - hash k p02.1.2 = -2 := by
    cases k <;> decide
  norm_num [hwins] at hcount

-- Both keys realize -2 on (0, 2), so the best difference attack is strictly better than
-- the best collision attack. Verify the difference maximum without the characterization.
example : winProb (differenceGame hash (PMF.pure (p02, -2))) = 1 ∧
    ∀ μ : PMF (Pairs (Fin 3) × ℤ), winProb (differenceGame hash μ) ≤ 1 :=
  ⟨difference_one, fun _ => winProb_le_one _⟩

-- Client: even with infinite output type, the maximizer is attained on a realized target.
example : ∃ (p : Pairs (Fin 3)) (δ : ℤ), (∃ k, hash k p.1.1 - hash k p.1.2 = δ) ∧
    winProb (differenceGame hash (PMF.pure (p, δ))) = 1 := by
  obtain ⟨p, δ, hrealized, hmax⟩ := exists_maximizing_difference_target hash
  refine ⟨p, δ, hrealized, le_antisymm (winProb_le_one _) ?_⟩
  simpa only [difference_one] using hmax (PMF.pure (p02, -2))

example : ∃ p : Pairs (Fin 3), winProb (collisionGame hash (PMF.pure p)) = 1 / 2 := by
  obtain ⟨p, hmax⟩ := exists_maximizing_collision_pair hash
  refine ⟨p, le_antisymm (collision_le_half _) ?_⟩
  simpa only [collision_half] using hmax (PMF.pure p01)

-- With one message there is no admissible adversary, even at the zero bound.
example : IsBoundedUniversal (fun (_ : Bool) (_ : Unit) => (0 : ℤ)) 0 := by
  apply (universal_iff_collisionGame _ le_rfl).mpr
  intro μ
  obtain ⟨p, _⟩ := μ.support_nonempty
  exact (p.2 (Subsingleton.elim _ _)).elim

-- The set-family bridge must not turn an empty family into a valid key distribution.
example : ¬ IsBoundedUniversal
    (fun f : (∅ : Finset (Bool → Fin 2)) => f.val) (1 / 2) :=
  mt (isUniversal_iff_isBoundedUniversal (by decide : 0 < (2 : ℕ)) ∅).mpr not_isUniversal_empty

end Cslib.Crypto.UniversalHashing.Tests
