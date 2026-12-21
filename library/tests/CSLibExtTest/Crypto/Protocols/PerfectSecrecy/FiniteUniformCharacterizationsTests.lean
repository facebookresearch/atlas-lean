/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.PerfectSecrecy.FiniteUniformCharacterizations

/-!
# Tests for finite uniform-key perfect security

The one-bit XOR pad has one key per message–ciphertext pair and a fair ciphertext regardless of
the message. The identity cipher has two keys or none, reveals the message by a singleton
ciphertext event, and fails the joint-law test. These computations do not use the characterization.
-/

namespace Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme

open Cslib.Probability.PMF

private theorem xor_correct (k : Bool) : Function.LeftInverse (Bool.xor k) (Bool.xor k) := by
  intro m
  cases k <;> cases m <;> rfl

local notation "xorScheme" => ofPure (uniformOfFintype Bool) Bool.xor Bool.xor xor_correct
local notation "copyBit" => (fun (_ : Bool) (b : Bool) => b)
local notation "revealScheme" => ofPure (uniformOfFintype Bool) copyBit copyBit (fun _ _ => rfl)

private theorem xor_ciphertext (m : Bool) :
    (xorScheme).ciphertextDist m = uniformOfFintype Bool := by
  ext c
  change ((uniformOfFintype Bool).bind (fun k => PMF.pure (Bool.xor k m))) c = _
  rw [PMF.bind_apply, tsum_fintype, Fintype.univ_bool]
  cases m <;> cases c <;> simp [PMF.pure_apply]

private theorem reveal_ciphertext (m : Bool) : (revealScheme).ciphertextDist m = PMF.pure m :=
  PMF.bind_const _ _

-- Independently count the keys in each row of the two cipher tables.
example (m c : Bool) : (Finset.univ.filter fun k => Bool.xor k m = c).card = 1 := by
  cases m <;> cases c <;> decide

example : (Finset.univ.filter fun k => copyBit k false = false).card = 2 ∧
    (Finset.univ.filter fun k => copyBit k true = false).card = 0 := by
  decide

-- The same explicit probability law gives the same probability on every ciphertext event.
example (m m' : Bool) (s : Set Bool) :
    ((xorScheme).ciphertextDist m).toOuterMeasure s =
      ((xorScheme).ciphertextDist m').toOuterMeasure s := by
  rw [xor_ciphertext, xor_ciphertext]

example : ((revealScheme).ciphertextDist false).toOuterMeasure {false} = 1 ∧
    ((revealScheme).ciphertextDist true).toOuterMeasure {false} = 0 := by
  simp only [PMF.toOuterMeasure_apply_singleton, reveal_ciphertext]
  simp [PMF.pure_apply]

-- For any prior (not necessarily fair), the XOR pad has a fair ciphertext marginal.
example (p : PMF Bool) (m c : Bool) :
    (xorScheme).jointDist p (m, c) = p m * (xorScheme).marginalCiphertextDist p c := by
  have hm : (xorScheme).marginalCiphertextDist p = uniformOfFintype Bool := by
    change (p.bind fun m => (xorScheme).ciphertextDist m) = _
    simp_rw [xor_ciphertext]
    exact PMF.bind_const _ _
  rw [jointDist_eq, xor_ciphertext, hm]

-- With a fair prior, the revealing cipher never produces `(false, true)`, although both
-- marginals give positive mass to their coordinates.
example : let p := uniformOfFintype Bool
    (revealScheme).jointDist p (false, true) = 0 ∧
      p false * (revealScheme).marginalCiphertextDist p true ≠ 0 := by
  intro p
  have hm : (revealScheme).marginalCiphertextDist p = p := by
    change (p.bind fun m => (revealScheme).ciphertextDist m) = _
    simp [reveal_ciphertext]
  simp [jointDist_eq, reveal_ciphertext, PMF.pure_apply, hm, p]

-- Exhaust the XOR truth table to verify the unique key without the characterization.
private theorem xor_unique (m c : Bool) : ∃! k, Bool.xor k m = c := by
  have h (k : Bool) : Bool.xor k m = c ↔ k = Bool.xor c m := by
    cases m <;> cases c <;> cases k <;> decide
  exact ⟨_, (h _).mpr rfl, fun k hk => (h k).mp hk⟩

-- Client checks in both directions of the equal-cardinality characterization.
example : (xorScheme).CiphertextIndist :=
  ((uniform_shannon_cipher_characterizations Bool.xor Bool.xor xor_correct).2.2.2 rfl rfl).mpr
    xor_unique

example : ¬ (revealScheme).CiphertextIndist := by
  intro h
  obtain ⟨_, hk, _⟩ :=
    ((uniform_shannon_cipher_characterizations copyBit copyBit (fun _ _ => rfl)).2.2.2
      rfl rfl).mp h true false
  cases hk

-- Even with a nonempty key space, the message and ciphertext spaces may both be empty.
example : (ofPure (uniformOfFintype Bool) (fun _ (m : Empty) => m) (fun _ (c : Empty) => c)
    (fun _ _ => rfl)).CiphertextIndist := by
  intro m
  exact m.elim

end Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme
