/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.DeterministicCPA
import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
import Mathlib.Tactic.NormNum

/-!
# Tests for the attack on deterministic ciphers

* **The one-time pad.** CSLib's one-time pad on `n`-bit strings (`otp n`, embedded with
  `SymmEncScheme.ofEncScheme`) is correct and deterministic, and its ciphertexts are `n`-bit
  strings. Both cases of `deterministic_reEncrypt_attack` apply to it, with `n₀ = 0`: for every
  `n > 0` the re-encryption adversary wins the CPA game with probability `1` and has
  distinguishing advantage `1`, and its guessing advantage is not negligible, so the one-time pad
  family is not `PolyQueryCPASecure`. The one-time pad is perfectly secret, so adversaries that
  make no query have advantage `0` against it (`PerfectSecrecyEavTests`); the re-encryption
  adversary makes one query.
* **The case `n = 0`.** With one message, `0⁰ = 1⁰`, and the adversary has advantage `0`.
* **Correctness is needed.** A scheme that encrypts every message to the same ciphertext is
  deterministic with no ciphertext expansion, but not correct, and the adversary has advantage
  `0` against it.
* **Determinism is needed for advantage `1`.** The one-time pad with a fresh uniform bit
  appended to every ciphertext is correct, but its encryption of `0ⁿ` is no point mass, and the
  distinguishing advantage of the adversary against it is `1/2` for `n > 0`.
-/

namespace Cslib.Crypto.FrameworkTests.DeterministicCPA

open Cslib.Crypto.Framework Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF

-- For a scheme encrypting by a function `f`, the experiment compares two encryptions.
private theorem cpaExp_reEncrypt_of_pure {M K C : Type*} [DecidableEq C]
    (S : SymmEncScheme M K C) (f : K → M → C) (hf : ∀ k m, S.enc k m = PMF.pure (f k m))
    (m₀ m₁ : M) (b : Bool) :
    cpaExp S (CPAAdversary.reEncrypt m₀ m₁) b =
      S.gen.bind fun k => PMF.pure (decide (f k (pick (m₀, m₁) b) ≠ f k m₀)) := by
  simp only [cpaExp, CPAAdversary.reEncrypt, OracleComp.done, OracleComp.query,
    FreeM.evalPMF_pure', FreeM.evalPMF_liftBind, PMF.pure_bind, hf]

/-! ## The one-time pad -/

private noncomputable abbrev pad (n : ℕ) : SymmEncScheme (BitVec n) (BitVec n) (BitVec n) :=
  SymmEncScheme.ofEncScheme (otp n)

private theorem pad_correct (n : ℕ) : (pad n).Correct := SymmEncScheme.correct_ofEncScheme _

private theorem pad_deterministic (n : ℕ) (m : BitVec n) :
    ∀ k ∈ (pad n).gen.support, ∃ c, (pad n).enc k m = PMF.pure c :=
  fun _ _ => ⟨_, rfl⟩

private theorem pad_card (n : ℕ) : Finite (BitVec n) ∧ Nat.card (BitVec n) ≤ 2 ^ n := by
  refine ⟨inferInstance, le_of_eq ?_⟩
  rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]

-- The adversary makes one query.
example (n : ℕ) :
    (CPAAdversary.reEncrypt (C := BitVec n) (0 : BitVec n) (BitVec.allOnes n)).QueryBounded 1 :=
  CPAAdversary.reEncrypt_queryBounded _ _

-- First case: the adversary wins with probability `1` for every `n > 0`.
example (n : ℕ) (hn : 0 < n) :
    cpaGame (pad n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) = PMF.pure true :=
  ((deterministic_reEncrypt_attack pad 0 fun n _ => pad_correct n).1
    (fun n _ => pad_deterministic n 0) n (Nat.zero_le n) hn).1

example (n : ℕ) (hn : 0 < n) :
    advantage (cpaExp (pad n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) true)
      (cpaExp (pad n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) false) = 1 :=
  ((deterministic_reEncrypt_attack pad 0 fun n _ => pad_correct n).1
    (fun n _ => pad_deterministic n 0) n (Nat.zero_le n) hn).2

-- On three-bit strings, the guessing advantage is `1/2`.
example : cpaAdvantage (pad 3) (CPAAdversary.reEncrypt 0 (BitVec.allOnes 3)) = 1 / 2 :=
  cpaAdvantage_reEncrypt _ (pad_correct 3) (by decide) (pad_deterministic 3 0)

-- Second case: there are `2 ^ n` ciphertexts of `n` bits.
example : ¬ NegligibleAdv fun n =>
    cpaAdvantage (pad n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) :=
  (deterministic_reEncrypt_attack pad 0 fun n _ => pad_correct n).2 fun n _ => pad_card n

example : ¬ PolyQueryCPASecure pad fun _ => Unit :=
  not_polyQueryCPASecure_of_card_le pad 0 (fun n _ => pad_correct n) (fun n _ => pad_card n) _

-- The zero-expansion lemma finds the permutation `k ^^^ ·` of the one-time pad.
example (n : ℕ) (k : BitVec n) (hk : k ∈ (pad n).gen.support) :
    ∃ e : BitVec n → BitVec n, Function.Bijective e ∧ ∀ m, (pad n).enc k m = PMF.pure (e m) :=
  (pad n).exists_bijective_of_card_le (pad_correct n) le_rfl k hk

/-! ## The case `n = 0` -/

example : cpaAdvantage (pad 0) (CPAAdversary.reEncrypt 0 (BitVec.allOnes 0)) = 0 := by
  have h (b : Bool) :
      cpaExp (pad 0) (CPAAdversary.reEncrypt 0 (BitVec.allOnes 0)) b = PMF.pure false := by
    rw [cpaExp_reEncrypt_of_pure (pad 0) (fun k m => k ^^^ m) (fun _ _ => rfl)]
    simp only [Subsingleton.elim (pick ((0 : BitVec 0), BitVec.allOnes 0) b) 0, ne_eq,
      not_true_eq_false, decide_false, PMF.bind_const]
  rw [cpaAdvantage_eq, h, h, advantage_self, zero_div]

/-! ## Correctness is needed -/

-- Every message is encrypted to `0ⁿ`, and decryption always fails.
private noncomputable def constScheme (n : ℕ) : SymmEncScheme (BitVec n) Unit (BitVec n) where
  gen := PMF.pure ()
  enc _ _ := PMF.pure 0
  dec _ _ := none

example (n : ℕ) : ¬ (constScheme n).Correct := fun h => by
  simpa [constScheme] using h () (by simp [constScheme]) 0 0 (by simp [constScheme])

example (n : ℕ) :
    cpaAdvantage (constScheme n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) = 0 := by
  have h (b : Bool) :
      cpaExp (constScheme n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) b =
        PMF.pure false := by
    rw [cpaExp_reEncrypt_of_pure (constScheme n) (fun _ _ => 0) (fun _ _ => rfl)]
    simp only [ne_eq, not_true_eq_false, decide_false, PMF.bind_const]
  rw [cpaAdvantage_eq, h, h, advantage_self, zero_div]

/-! ## Determinism is needed for advantage `1` -/

-- The one-time pad with a fresh uniform bit appended to every ciphertext.
private noncomputable def taggedPad (n : ℕ) :
    SymmEncScheme (BitVec n) (BitVec n) (BitVec n × Bool) where
  gen := uniformOfFintype (BitVec n)
  enc k m := (uniformOfFintype Bool).map fun t => (k ^^^ m, t)
  dec k c := some (k ^^^ c.1)

example (n : ℕ) : (taggedPad n).Correct := by
  intro k _ m c hc
  simp only [taggedPad, PMF.support_map, Set.mem_image] at hc
  obtain ⟨t, -, rfl⟩ := hc
  simp only [taggedPad, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

-- The encryption of `0ⁿ` is not a point mass.
example (n : ℕ) (k : BitVec n) (c : BitVec n × Bool) : (taggedPad n).enc k 0 ≠ PMF.pure c := by
  intro h
  have h₁ : (k ^^^ 0, !c.2) ∈ ((taggedPad n).enc k 0).support := by
    simp only [taggedPad, PMF.support_map, Set.mem_image]
    exact ⟨!c.2, by simp, rfl⟩
  rw [h, PMF.mem_support_pure_iff] at h₁
  exact Bool.not_ne_self c.2 (congrArg Prod.snd h₁)

private theorem cpaExp_taggedPad (n : ℕ) (b : Bool) :
    cpaExp (taggedPad n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) b =
      (uniformOfFintype Bool).bind fun t => (uniformOfFintype Bool).bind fun t' =>
        PMF.pure (decide ((pick (0, BitVec.allOnes n) b, t) ≠ ((0 : BitVec n), t'))) := by
  simp only [cpaExp, CPAAdversary.reEncrypt, OracleComp.done, OracleComp.query,
    FreeM.evalPMF_pure', FreeM.evalPMF_liftBind, PMF.pure_bind, taggedPad, PMF.bind_map,
    Function.comp_def]
  simp only [ne_eq, Prod.mk.injEq, BitVec.xor_right_inj, PMF.bind_const]

-- Under `b = 1` the guess is `1`; under `b = 0` it is `1` with probability `1/2`.
example (n : ℕ) (hn : 0 < n) :
    advantage (cpaExp (taggedPad n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) true)
      (cpaExp (taggedPad n) (CPAAdversary.reEncrypt 0 (BitVec.allOnes n)) false) = 1 / 2 := by
  have hne : BitVec.allOnes n ≠ 0 := fun h => hn.ne' (BitVec.allOnes_eq_zero_iff.mp h)
  rw [cpaExp_taggedPad, cpaExp_taggedPad]
  simp only [pick_true, pick_false, ne_eq, Prod.mk.injEq, hne, false_and, not_false_eq_true,
    decide_true, PMF.bind_const, true_and]
  simp only [advantage, winProb, PMF.pure_apply_self, ENNReal.toReal_one]
  simp [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, PMF.pure_apply]
  simp (disch := simp [ENNReal.add_ne_top, ENNReal.mul_eq_top]) only
    [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

end Cslib.Crypto.FrameworkTests.DeterministicCPA
