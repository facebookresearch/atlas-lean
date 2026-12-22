/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.SymbolicProtocols.BANLogic
import Mathlib.Data.Set.Basic

/-!
# Tests for the BAN logic with freshness through secret combinations

The examples use natural-number principals and atoms and Boolean keys; the private key matching
the public key `false` is `true`. They derive a message-meaning conclusion from a two-formula
context, freshness of secret combinations (a rule `Cslib.Security.SymbolicProtocols.BAN.Derives`
lacks), and a protocol analysis from initial beliefs and one idealized message. Every derivation
of `Derives` is a derivation here. The empty context derives nothing, and two postulate-closed
invariants show that the originator and cleartext side conditions are enforced: own ciphertexts
give no message meaning or decryption, and a fresh encrypted utterance gives no nonce
verification, while these rules apply when the side conditions hold.
-/

namespace Cslib.Security.SymbolicProtocols.BANWanted.Tests

open Cslib.Security.SymbolicProtocols.BAN Formula

local notation "F" => Formula Nat Bool Nat
local notation "a₀" => (Formula.atom 0 : F)
local notation "a₁" => (Formula.atom 1 : F)
local notation "L" => banLogic Nat Bool Nat Bool.not

-- One message-meaning step from a two-formula context: principal `0` believes that the key
-- `false` is good for it and principal `1`, and sees `a₀` encrypted under it by principal `2`.
example : believes 0 (.onceSaid 1 a₀) ∈ (L).derives
    {f | f = believes 0 (.goodSharedKey 1 0 false) ∨ f = sees 0 (.encryptFrom a₀ false 2)} :=
  ((L).postulates _).messageMeaningSharedKey 0 1 2 a₀ false ((L).hypotheses _ (Or.inl rfl))
    ((L).hypotheses _ (Or.inr rfl)) (by decide)

-- The public-key variant decrypts with the private key `true` matching the public key `false`.
example : sees 0 a₀ ∈ (L).derives
    {f | f = believes 0 (.publicKey 1 false) ∨ f = sees 0 (.encryptFrom a₀ true 2)} :=
  ((L).postulates _).seesInverseKey 0 1 2 a₀ false ((L).hypotheses _ (Or.inl rfl))
    ((L).hypotheses _ (Or.inr rfl)) (by decide)

-- Freshness of `a₀` passes to the secret combinations with `a₀` as payload and as secret.
example : believes 0 (.fresh (.combineWithSecret a₀ a₁)) ∈
      (L).derives {f | f = believes 0 (.fresh a₀)} ∧
    believes 0 (.fresh (.combineWithSecret a₁ a₀)) ∈
      (L).derives {f | f = believes 0 (.fresh a₀)} :=
  ((L).postulates _).freshCombined 0 a₀ a₁ ((L).hypotheses _ rfl)

-- Every derivation of `Derives` is a derivation here: each of its rules is a postulate, the
-- right projections after replacement by the commuted conjunction.
example (Γ : Set F) (f : F) (h : Derives Bool.not Γ f) : f ∈ (L).derives Γ := by
  have P := (L).postulates Γ
  induction h with
  | hyp hf => exact (L).hypotheses Γ hf
  | congr _ he ih => exact P.congr _ _ he ih
  | messageMeaningSharedKey _ _ hne ih₁ ih₂ =>
    exact P.messageMeaningSharedKey _ _ _ _ _ ih₁ ih₂ hne
  | messageMeaningPublicKey _ _ hne ih₁ ih₂ =>
    exact P.messageMeaningPublicKey _ _ _ _ _ ih₁ ih₂ hne
  | messageMeaningSharedSecret _ _ ih₁ ih₂ => exact P.messageMeaningSharedSecret _ _ _ _ ih₁ ih₂
  | nonceVerification _ _ hc ih₁ ih₂ => exact P.nonceVerification _ _ _ ih₁ ih₂ hc
  | jurisdiction _ _ ih₁ ih₂ => exact P.jurisdiction _ _ _ ih₁ ih₂
  | believesConj _ _ ih₁ ih₂ => exact P.believesConj _ _ _ ih₁ ih₂
  | believesConjLeft _ ih => exact (P.believesConjParts _ _ _ ih).1
  | believesBelievesConjLeft _ ih => exact (P.believesBelievesConjParts _ _ _ _ ih).1
  | believesOnceSaidConjLeft _ ih => exact (P.believesOnceSaidConjParts _ _ _ _ ih).1
  | seesConjLeft _ ih => exact (P.seesConj _ _ _ ih).1
  | seesConjRight _ ih => exact (P.seesConj _ _ _ ih).2
  | seesCombined _ ih => exact P.seesCombined _ _ _ ih
  | seesSharedKey _ _ hne ih₁ ih₂ => exact P.seesSharedKey _ _ _ _ _ ih₁ ih₂ hne
  | seesOwnPublicKey _ _ hne ih₁ ih₂ => exact P.seesOwnPublicKey _ _ _ _ ih₁ ih₂ hne
  | seesInverseKey _ _ hne ih₁ ih₂ => exact P.seesInverseKey _ _ _ _ _ ih₁ ih₂ hne
  | freshConjLeft _ ih => exact (P.freshConj _ _ _ ih).1
  | freshConjRight _ ih => exact (P.freshConj _ _ _ ih).2
  | freshEncryptFrom _ ih => exact P.freshEncryptFrom _ _ _ _ ih

-- Analysis from initial beliefs and one idealized message: principal `0` trusts the key `false`
-- shared with principal `1`, believes `a₀` is fresh and that principal `1` has jurisdiction over
-- it, and receives message `7`, idealized as `a₀` encrypted under `false` by principal `2`.
-- Message meaning, nonce verification and jurisdiction give its final belief in `a₀`.
private def initial : Set (Nat × F) :=
  {q | q = (0, .goodSharedKey 1 0 false) ∨ q = (0, .fresh a₀) ∨ q = (0, .controls 1 a₀)}

private def received : List (Nat × F) :=
  IdealizedMessages (fun _ : Nat => (.encryptFrom a₀ false 2 : F)) [(0, 7)]

example : (L).analyses initial received {q | q = (0, a₀)} := by
  rw [(L).analyses_iff]
  rintro p f hpf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpf
  have P := (L).postulates (AnalysisContext initial received)
  have hKey :
      believes 0 (.goodSharedKey 1 0 false) ∈ (L).derives (AnalysisContext initial received) :=
    (L).hypotheses _ (Or.inl ⟨0, _, Or.inl rfl, rfl⟩)
  have hFresh : believes 0 (.fresh a₀) ∈ (L).derives (AnalysisContext initial received) :=
    (L).hypotheses _ (Or.inl ⟨0, _, Or.inr (Or.inl rfl), rfl⟩)
  have hAuthority : believes 0 (.controls 1 a₀) ∈ (L).derives (AnalysisContext initial received) :=
    (L).hypotheses _ (Or.inl ⟨0, _, Or.inr (Or.inr rfl), rfl⟩)
  have hSeen : sees 0 (.encryptFrom a₀ false 2) ∈ (L).derives (AnalysisContext initial received) :=
    (L).hypotheses _ (Or.inr ⟨0, _, by simp [received, IdealizedMessages], rfl⟩)
  exact P.jurisdiction 0 1 a₀ hAuthority
    (P.nonceVerification 0 1 a₀ hFresh (P.messageMeaningSharedKey 0 1 2 a₀ false hKey hSeen
      (by decide)) (by simp))

-- Every postulate has a premise in the set, so the empty set is postulate-closed and nothing is
-- derivable without hypotheses.
example (f : F) : f ∉ (L).derives ∅ := by
  have hEmpty : Postulates Bool.not (∅ : Set F) := by
    constructor <;> intros <;> simp_all
  exact fun hf => Set.notMem_empty f ((L).least ∅ ∅ (fun _ h => h) hEmpty hf)

/-! ### The originator side condition -/

-- In this invariant, an observation contains only ciphertexts of its observer, possibly conjoined,
-- and no formula reached through conjunctions, beliefs and jurisdiction claims says that a
-- principal once said something.
private def ownCiphertexts (p : Nat) : F → Prop
  | .encryptFrom _ _ r => r = p
  | .conj a b => ownCiphertexts p a ∧ ownCiphertexts p b
  | _ => False

private theorem ownCiphertexts_iff {a b : F} (h : SynEquiv a b) (p : Nat) :
    ownCiphertexts p a ↔ ownCiphertexts p b := by
  induction h <;> simp_all [ownCiphertexts, and_assoc, and_comm]

private def selfOnly : F → Prop
  | .conj a b => selfOnly a ∧ selfOnly b
  | .believes _ a | .controls _ a => selfOnly a
  | .sees p a => ownCiphertexts p a
  | .onceSaid .. => False
  | _ => True

private theorem selfOnly_iff {a b : F} (h : SynEquiv a b) : selfOnly a ↔ selfOnly b := by
  induction h <;> simp_all [selfOnly, and_assoc, and_comm]
  exact ownCiphertexts_iff (by assumption) _

private theorem postulates_selfOnly : Postulates Bool.not {f : F | selfOnly f} := by
  constructor
  · exact fun _ _ h ha => (selfOnly_iff h).1 ha
  all_goals intros; simp_all [selfOnly, ownCiphertexts]

-- Key beliefs for every encrypted rule and both matching ciphertexts, all originated by the
-- observer `0` itself.
private def selfContext : Set F := {f |
  f = .believes 0 (.goodSharedKey 1 0 false) ∨ f = .believes 0 (.publicKey 0 false) ∨
  f = .believes 0 (.publicKey 1 false) ∨ f = .sees 0 (.encryptFrom a₀ false 0) ∨
  f = .sees 0 (.encryptFrom a₀ true 0)}

example : believes 0 (.onceSaid 1 a₀) ∉ (L).derives selfContext ∧
    sees 0 a₀ ∉ (L).derives selfContext := by
  have hsub : selfContext ⊆ {f : F | selfOnly f} := by
    intro f hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [selfOnly, ownCiphertexts]
  have h := (L).least selfContext _ hsub postulates_selfOnly
  exact ⟨fun hf => by simpa [selfOnly] using h hf, fun hf => by
    simpa [selfOnly, ownCiphertexts] using h hf⟩

-- With an originator other than the observer, the same context gives both conclusions.
example : believes 0 (.onceSaid 1 a₀) ∈ (L).derives
      {f | f = believes 0 (.goodSharedKey 1 0 false) ∨ f = sees 0 (.encryptFrom a₀ false 2)} ∧
    sees 0 a₀ ∈ (L).derives
      {f | f = believes 0 (.goodSharedKey 1 0 false) ∨ f = sees 0 (.encryptFrom a₀ false 2)} :=
  ⟨((L).postulates _).messageMeaningSharedKey 0 1 2 a₀ false ((L).hypotheses _ (Or.inl rfl))
      ((L).hypotheses _ (Or.inr rfl)) (by decide),
    ((L).postulates _).seesSharedKey 0 1 2 a₀ false ((L).hypotheses _ (Or.inl rfl))
      ((L).hypotheses _ (Or.inr rfl)) (by decide)⟩

/-! ### The cleartext side condition -/

-- In this invariant, no formula reached through conjunctions is an observation, no conjunct of a
-- belief is a belief or a jurisdiction claim, and each conjunct of what a principal is believed to
-- have once said is a ciphertext.
private def allEncrypted : F → Prop
  | .encryptFrom .. => True
  | .conj a b => allEncrypted a ∧ allEncrypted b
  | _ => False

private theorem allEncrypted_iff {a b : F} (h : SynEquiv a b) :
    allEncrypted a ↔ allEncrypted b := by
  induction h <;> simp_all [allEncrypted, and_assoc, and_comm]

private theorem not_isCleartext_of_allEncrypted {a : F} (h : allEncrypted a) : ¬ a.IsCleartext := by
  induction a with
  | conj b c ihb _ =>
    simp only [allEncrypted] at h
    exact fun hc => ihb h.1 (isCleartext_conj.1 hc).1
  | encryptFrom => exact not_isCleartext_encryptFrom
  | _ => simp [allEncrypted] at h

private def beliefContent : F → Prop
  | .conj a b => beliefContent a ∧ beliefContent b
  | .believes .. | .controls .. => False
  | .onceSaid _ a => allEncrypted a
  | _ => True

private theorem beliefContent_iff {a b : F} (h : SynEquiv a b) :
    beliefContent a ↔ beliefContent b := by
  induction h <;> simp_all [beliefContent, and_assoc, and_comm]
  exact allEncrypted_iff (by assumption)

private def encryptedUtterances : F → Prop
  | .conj a b => encryptedUtterances a ∧ encryptedUtterances b
  | .believes _ a => beliefContent a
  | .sees .. => False
  | _ => True

private theorem encryptedUtterances_iff {a b : F} (h : SynEquiv a b) :
    encryptedUtterances a ↔ encryptedUtterances b := by
  induction h <;> simp_all [encryptedUtterances, and_assoc, and_comm]
  exact beliefContent_iff (by assumption)

private theorem postulates_encryptedUtterances :
    Postulates Bool.not {f : F | encryptedUtterances f} := by
  constructor
  · exact fun _ _ h ha => (encryptedUtterances_iff h).1 ha
  case nonceVerification =>
    intro _ _ _ _ hs hc
    exact (not_isCleartext_of_allEncrypted hs hc).elim
  all_goals intros; simp_all [encryptedUtterances, beliefContent, allEncrypted]

-- Principal `0` believes that a ciphertext is fresh and that principal `1` once said it.
private def encryptedContext : Set F := {f |
  f = .believes 0 (.fresh (.encryptFrom a₀ false 2)) ∨
  f = .believes 0 (.onceSaid 1 (.encryptFrom a₀ false 2))}

example : believes 0 (.believes 1 (.encryptFrom a₀ false 2)) ∉ (L).derives encryptedContext := by
  have hsub : encryptedContext ⊆ {f : F | encryptedUtterances f} := by
    intro f hf
    rcases hf with rfl | rfl <;> simp [encryptedUtterances, beliefContent, allEncrypted]
  intro hf
  simpa [encryptedUtterances, beliefContent] using
    (L).least encryptedContext _ hsub postulates_encryptedUtterances hf

-- For the cleartext atom `a₀`, nonce verification applies.
example : believes 0 (.believes 1 a₀) ∈ (L).derives
    {f | f = believes 0 (.fresh a₀) ∨ f = believes 0 (.onceSaid 1 a₀)} :=
  ((L).postulates _).nonceVerification 0 1 a₀ ((L).hypotheses _ (Or.inl rfl))
    ((L).hypotheses _ (Or.inr rfl)) (by simp)

end Cslib.Security.SymbolicProtocols.BANWanted.Tests
