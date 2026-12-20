/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.PKEWithCoins
import Mathlib.Tactic.NormNum

/-!
# Tests for public-key encryption with explicit coins

Two equally likely secret keys have different worst messages. The conditional error on a
worst message is one half (from one of the two coins), whether the failure is a rejection or a
wrong message. Checking both the attained threshold and a smaller one distinguishes averaging
keywise maxima from maximizing the averaged error for a fixed message.

A second example distinguishes injective encryption on two coins from a collision and checks
that spreadness does not constrain public keys outside key generation's support.
-/

namespace Cslib.Crypto.PublicKey.PKEWithCoinsTests

open Framework
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators

private def switchingEnc (_ : Unit) (m r : Bool) : Bool × Bool := (m, r)

private def switchingDec (sk : Bool) (c : Bool × Bool) : Option Bool :=
  if c.1 = sk ∧ c.2 = true then (if sk then some false else none) else some c.1

private noncomputable def switching : PKEWithCoins Bool Unit Bool (Bool × Bool) Bool :=
  ⟨uniformOfFintype (Unit × Bool), switchingEnc, switchingDec⟩

private theorem switching_error_fraction (sk m : Bool) :
    ((Finset.univ.filter fun r => switchingDec sk (switchingEnc () m r) ≠ some m).card : ℝ) /
      Fintype.card Bool = if sk = m then (1 / 2 : ℝ) else 0 := by
  have hc : (Finset.univ.filter fun r => switchingDec sk (switchingEnc () m r) ≠ some m).card =
      if sk = m then 1 else 0 := by
    cases sk <;> cases m <;> decide
  rw [hc, Fintype.card_bool]
  split <;> norm_num

private theorem switching_max (kp : Unit × Bool) :
    (Finset.univ.sup' Finset.univ_nonempty fun m =>
      ((Finset.univ.filter fun r =>
        switchingDec kp.2 (switchingEnc kp.1 m r) ≠ some m).card : ℝ) / Fintype.card Bool) =
      1 / 2 := by
  obtain ⟨⟨⟩, sk⟩ := kp
  apply le_antisymm
  · apply Finset.sup'_le
    intro m _
    rw [switching_error_fraction]
    split <;> norm_num
  · refine Finset.le_sup'_of_le _ (Finset.mem_univ sk) ?_
    simp only [switching_error_fraction, eq_self, ite_true, le_refl]

private theorem switching_correct_iff (δ : ℝ) : switching.DeltaCorrect δ ↔ 1 / 2 ≤ δ := by
  rw [PKEWithCoins.deltaCorrect_iff_coinCount, switching,
    PKEWithCoins.mk_gen, PKEWithCoins.mk_enc, PKEWithCoins.mk_dec]
  simp only [switching_max]
  simp only [uniformOfFintype_apply, tsum_fintype, Fintype.card_prod,
    Fintype.card_unit, Fintype.card_bool, Fintype.sum_prod_type, Fintype.sum_unique,
    Fintype.sum_bool]
  norm_num

example : switching.DeltaCorrect (1 / 2) := (switching_correct_iff _).2 le_rfl

example : ¬ switching.DeltaCorrect (1 / 4) := by
  rw [switching_correct_iff]
  norm_num

private def spreadEnc (pk : Bool) (_ : Unit) (r : Bool) : Bool := pk && r

private noncomputable def spreadToy (pk : Bool) : PKEWithCoins Unit Bool Unit Bool Bool :=
  ⟨PMF.pure (pk, ()), spreadEnc, fun _ _ => some ()⟩

private theorem spreadToy_fiber_fraction (k c : Bool) :
    ((Finset.univ.filter fun r => spreadEnc k () r = c).card : ℝ) / Fintype.card Bool =
      if k then (1 / 2 : ℝ) else if c then 0 else 1 := by
  have hc : (Finset.univ.filter fun r => spreadEnc k () r = c).card =
      if k then 1 else if c then 0 else 2 := by
    cases k <;> cases c <;> decide
  rw [hc, Fintype.card_bool]
  cases k <;> cases c <;> norm_num

private theorem spreadToy_spread_iff (pk : Bool) (γ : ℝ) :
    (spreadToy pk).GammaSpread γ ↔ (if pk then (1 / 2 : ℝ) else 1) ≤ (2 : ℝ) ^ (-γ) := by
  rw [PKEWithCoins.gammaSpread_iff_coinCount, spreadToy, PKEWithCoins.mk_gen, PKEWithCoins.mk_enc]
  simp only [PMF.support_pure, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    have hf := h () false
    rw [spreadToy_fiber_fraction] at hf
    simpa only [Bool.false_eq_true, ite_false] using hf
  · intro h m c
    cases m
    rw [spreadToy_fiber_fraction]
    cases pk <;> cases c <;> simp_all
    positivity

example : (spreadToy true).GammaSpread 1 := by
  rw [spreadToy_spread_iff]
  norm_num [Real.rpow_neg_one, one_div]

example : (spreadToy false).GammaSpread 0 := by
  rw [spreadToy_spread_iff]
  norm_num

example : ¬ (spreadToy false).GammaSpread 1 := by
  rw [spreadToy_spread_iff]
  norm_num [Real.rpow_neg_one]

private noncomputable def adversary : PubCPAAdversary Bool Unit (Bool × Bool) Unit where
  coins := PMF.pure ()
  choose _ _ := (false, true)
  guess _ c _ := c.1

-- Clients of the concrete experiment and the family-level security predicate.
example : pubCpaAdvantage switching.toPKEScheme adversary =
    advantage (pubCpaExp switching.toPKEScheme adversary true)
      (pubCpaExp switching.toPKEScheme adversary false) / 2 :=
  pubCpaAdvantage_eq _ _

example (S : ℕ → PKEWithCoins Bool Unit Bool (Bool × Bool) Bool)
    (Admissible : (ℕ → PubCPAAdversary Bool Unit (Bool × Bool) Unit) → Prop) : Prop :=
  PubCPASecure (fun n => (S n).toPKEScheme) (fun _ => Unit) Admissible

end Cslib.Crypto.PublicKey.PKEWithCoinsTests
