/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.OneWayAndUnpredictability
import CSLibExt.Crypto.Framework.Negligible
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-!
# Tests for one-way and unpredictable public-key encryption

On two equiprobable messages, a constant guess wins once out of two; an adversary that uses
both the public key and the ciphertext wins twice, and an adversary that abstains never wins.
For unpredictability, an honest key produces a fair bit. The strong tests compare two schemes
that return only errors at the honest key but differ at the malformed key. A third scheme emits
its only non-error ciphertext with positive, exponentially small probability at every size;
conditional on success, that ciphertext has probability one.
-/

namespace Cslib.Crypto.PublicKey.OneWayAndUnpredictabilityTests

open Framework (NegligibleAdv PKEScheme negligibleAdv_zero not_negligibleAdv_const)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators ENNReal

private noncomputable def toy (enc : Bool → Bool → Bool) : PKEScheme Bool Bool Unit Bool :=
  ⟨PMF.pure (true, ()), fun pk m => PMF.pure (enc pk m), fun _ _ => none⟩

-- Only `false` is a winning message for the fixed guess, so its success stays at `1/2`.
example : ¬ IsOneWay (fun _ => toy fun _ _ => false) (fun _ => True) := by
  rw [toy, isOneWay_pure_iff]
  intro h
  have hA := h (fun _ _ _ => PMF.pure (some false)) trivial
  norm_num [Fintype.sum_bool, Fintype.card_bool, PMF.pure_apply] at hA
  exact not_negligibleAdv_const (by norm_num : (0 : ℝ) < 1 / 2) hA

private def mask (pk m : Bool) : Bool := if pk then !m else m

-- Undoing the mask with the supplied key wins on both messages; decryption is never consulted.
example : ¬ IsOneWay (fun _ => toy mask) (fun _ => True) := by
  rw [toy, isOneWay_pure_iff]
  intro h
  have hA := h (fun _ pk c => PMF.pure (some (mask pk c))) trivial
  norm_num [Fintype.sum_bool, Fintype.card_bool, PMF.pure_apply, mask] at hA
  exact not_negligibleAdv_const zero_lt_one hA

-- The preceding successful adversary is excluded; the sole admitted adversary never guesses.
example : IsOneWay (fun _ => toy mask) (fun A => A = fun _ _ _ => PMF.pure none) := by
  rw [toy, isOneWay_pure_iff]
  rintro _ rfl
  simpa [Fintype.sum_bool, PMF.pure_apply] using negligibleAdv_zero

private noncomputable def encBit (pk m : Bool) : PMF Bool :=
  if pk then uniformOfFintype Bool else PMF.pure m

private noncomputable def honestBit : PKEScheme Bool Bool Unit Bool :=
  ⟨PMF.pure (true, ()), encBit, fun _ _ => none⟩

private theorem half_mass (c : Bool) : (uniformOfFintype Bool c).toReal = 1 / 2 := by
  simp [uniformOfFintype_apply, Fintype.card_bool, one_div]

-- Both ciphertexts have exactly one of the two outcomes' worth of mass at the honest key.
example : IsUnpredictable honestBit (1 / 2) := by
  rw [honestBit, isUnpredictable_pure_key_iff]
  intro m c
  simp [encBit]

example : ¬ IsUnpredictable honestBit (1 / 4) := by
  rw [honestBit, isUnpredictable_pure_key_iff]
  intro h
  have h' := h false false
  norm_num [encBit, half_mass] at h'

private noncomputable def encWithErrors (pk m : Bool) : PMF (Option Bool) :=
  PMF.pure (if pk then none else some m)

private noncomputable def errorScheme {C : Type*} (enc : Bool → Bool → PMF (Option C)) :
    PKEScheme Bool Bool Unit (Option C) :=
  ⟨PMF.pure (true, ()), enc, fun _ _ => none⟩

-- At the malformed key `false`, non-error probability 1 rules out a negligible bound.
example : ¬ IsStronglyUnpredictable (fun _ => errorScheme encWithErrors) := by
  rw [errorScheme, isStronglyUnpredictable_iff_worst_mass]
  intro h
  have hw : (⨆ x : Bool × Bool × Bool, encWithErrors x.1 x.2.1 (some x.2.2)) = 1 := by
    refine le_antisymm (iSup_le fun _ => PMF.coe_le_one _ _) ?_
    calc
      1 = encWithErrors false true (some true) := by simp [encWithErrors]
      _ ≤ ⨆ x : Bool × Bool × Bool, encWithErrors x.1 x.2.1 (some x.2.2) :=
        le_iSup (fun x => encWithErrors x.1 x.2.1 (some x.2.2)) (false, true, true)
  exact not_negligibleAdv_const zero_lt_one (by simpa only [hw, ENNReal.toReal_one] using h)

-- Mass 1 on the encryption error itself is allowed at every key and every size.
example : IsStronglyUnpredictable (fun _ => errorScheme fun _ _ => PMF.pure (none : Option Bool)) := by
  rw [errorScheme, isStronglyUnpredictable_iff_worst_mass]
  simpa [PMF.pure_apply] using negligibleAdv_zero

private noncomputable def rareMass (n : ℕ) : ℝ≥0∞ := (2⁻¹) ^ (n + 1)

private noncomputable def rareEnc (n : ℕ) : PMF (Option Unit) :=
  PMF.ofFintype (fun c => if c.isSome then rareMass n else 1 - rareMass n) (by
    rw [Fintype.sum_option, Fintype.sum_unique]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.isSome_some, ite_true]
    apply tsub_add_cancel_of_le
    exact pow_le_one₀ (by positivity) (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1))

private theorem rareEnc_mass (n : ℕ) : (rareEnc n (some ())).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
  simp [rareEnc, rareMass, ENNReal.toReal_pow, one_div]

-- On success the sole ciphertext has conditional mass 1, but its unconditioned mass is tiny.
example : IsStronglyUnpredictable (fun n => errorScheme fun _ _ => rareEnc n) ∧
    (∀ n, 0 < (rareEnc n (some ())).toReal ∧
      (rareEnc n (some ())).toReal / (∑ c : Unit, (rareEnc n (some c)).toReal) = 1) := by
  constructor
  · simp only [errorScheme, isStronglyUnpredictable_iff_worst_mass]
    have hw (n : ℕ) : (⨆ x : Bool × Bool × Unit, rareEnc n (some x.2.2)) = rareEnc n (some ()) := by
      simp only [Subsingleton.elim (_ : Unit) (), iSup_const]
    simp only [hw, rareEnc_mass]
    have h : NegligibleAdv (fun n => (1 / 2 : ℝ) ^ n) :=
      NegligibleAdv.of_superpolynomialDecay fun k =>
        tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num) (by norm_num)
    simpa only [pow_succ, mul_comm] using h.const_mul (a := (1 / 2 : ℝ)) (by norm_num)
  · intro n
    have hpos : 0 < (rareEnc n (some ())).toReal := by rw [rareEnc_mass]; positivity
    exact ⟨hpos, by rw [Fintype.sum_unique]; exact div_self hpos.ne'⟩

-- A second description of the honest-key threshold, by counting explicit coins.
private noncomputable def bitWithCoins : PKEWithCoins Bool Bool Unit Bool Bool :=
  ⟨PMF.pure (true, ()), fun pk m r => if pk then mask m r else m, fun _ _ => none⟩

example : IsUnpredictable bitWithCoins.toPKEScheme ((2 : ℝ) ^ (-(1 : ℝ))) := by
  rw [isUnpredictable_iff_gammaSpread, PKEWithCoins.gammaSpread_iff_coinCount,
    bitWithCoins, PKEWithCoins.mk_gen, PKEWithCoins.mk_enc]
  intro kp hkp m c
  rw [PMF.mem_support_pure_iff] at hkp
  subst kp
  have hcount : (Finset.univ.filter fun r : Bool => mask m r = c).card = 1 := by
    cases m <;> cases c <;> decide
  simp only [ite_true, hcount, Fintype.card_bool]
  norm_num [Real.rpow_neg_one, one_div]

end Cslib.Crypto.PublicKey.OneWayAndUnpredictabilityTests
