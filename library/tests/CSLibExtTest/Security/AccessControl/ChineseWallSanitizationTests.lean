/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.ChineseWallSanitization
import CSLibExt.Security.AccessControl.ChineseWallUnsanitizedFlow

/-! # Regressions for sanitized information, the Chinese Wall $*$-property and its flows -/

namespace Cslib.Security.AccessControl.ChineseWall.SanitizationTests

private inductive File where
  | oilA | oilB | bank | bankMemo | digest
  deriving DecidableEq

private inductive Company where
  | oilA | oilB | bank | sanitized
  deriving DecidableEq

private inductive Sector where
  | oil | finance | sanitized
  deriving DecidableEq

private def company : File → Company
  | .oilA => .oilA
  | .oilB => .oilB
  | .bank | .bankMemo => .bank
  | .digest => .sanitized

private def sector : Company → Sector
  | .oilA | .oilB => .oil
  | .bank => .finance
  | .sanitized => .sanitized

private def coi (c : File) : Sector := sector (company c)

private theorem sameClass : coi.FactorsThrough company := fun _ _ h => congrArg sector h

-- Axiom 5 holds: the digest's dataset is the only dataset of its class.
private theorem sanitizedClass : ∀ o, company o = .sanitized ↔ coi o = .sanitized := by
  intro o
  cases o <;> decide

private abbrev fixture := model Bool coi company sameClass

private abbrev Permitted :=
  WritePermitted (Subject := Bool) coi company sameClass Company.sanitized Sector.sanitized
    sanitizedClass

private def history (seen : List (Bool × File)) (u : Bool) (c : File) : Bool :=
  decide ((u, c) ∈ seen)

-- In the start state any write is permitted: the request is granted and nothing has been read.
example (u : Bool) (b : File) : Permitted fixture.1 u b :=
  writePermitted_iff.mpr ⟨Or.inl fun _ h => (Bool.false_ne_true h).elim,
    fun _ h => (Bool.false_ne_true h).elim⟩

-- After reading the first oil company, its subject may write to that company's dataset.
example : Permitted (history [(false, .oilA)]) false .oilA := by
  refine writePermitted_iff.mpr ⟨Or.inr (by decide), fun a ha => ?_⟩
  cases a <;> first | exact Or.inl rfl | exact absurd ha (by decide)

-- It may write neither to the bank nor to the sanitized digest, as the oil company's unsanitized
-- information could then flow out of its dataset; the other subject still may.
example (b : File) (hb : b = .bank ∨ b = .digest) :
    ¬Permitted (history [(false, .oilA)]) false b := by
  intro h
  rcases hb with rfl | rfl <;>
    exact (writePermitted_iff.mp h).2 .oilA (by decide) |>.elim (by decide) (by decide)

example : Permitted (history [(false, .oilA)]) true .bank :=
  writePermitted_iff.mpr ⟨Or.inl fun c h => absurd h (by cases c <;> decide),
    fun c h => absurd h (by cases c <;> decide)⟩

-- A write to the competing oil company is not permitted: the simple-security rule denies the
-- request, and the subject has not accessed that company before.
example : ¬Permitted (history [(false, .oilA)]) false .oilB := by
  intro h
  rcases (writePermitted_iff.mp h).1 with hgrant | hseen
  · exact (hgrant .oilA (by decide)).elim (by decide) (by decide)
  · exact absurd hseen (by decide)

-- After reading only the sanitized digest, a write to the bank is permitted: the request is
-- granted, and sanitized information may flow anywhere.
private theorem permitted_bank_of_digest : Permitted (history [(false, .digest)]) false .bank := by
  refine writePermitted_iff.mpr ⟨Or.inl fun c hc => ?_, fun a ha => ?_⟩
  · cases c <;> first | exact Or.inl (by decide) | exact absurd hc (by decide)
  · cases a <;> first | exact Or.inr rfl | exact absurd ha (by decide)

-- The request for the bank after reading the digest is a grant that records both accesses.
private theorem grant_bank_of_digest :
    fixture.2.Tr (history [(false, .digest)]) (false, .bank, true)
      (history [(false, .bank), (false, .digest)]) := by
  refine ⟨⟨fun _ => fun c hc => ?_, fun _ => rfl⟩, by decide, fun v c hne => ?_⟩
  · cases c <;> first | exact Or.inl (by decide) | exact absurd hc (by decide)
  · simp only [history, List.mem_cons, hne, false_or]

-- The consequence's hypotheses hold together, and it says that the digest is sanitized.
example : Sanitized company Company.sanitized File.digest :=
  (company_eq_or_sanitized_of_writePermitted permitted_bank_of_digest grant_bank_of_digest
    (a := .digest) (by decide)).resolve_left (by decide)

-- Client use of the consequence: after reading the first oil company, whatever transition the
-- request for the bank takes, write access to the bank is not permitted.
example (granted : Bool) (N' : Bool → File → Bool)
    (htr : fixture.2.Tr (history [(false, .oilA)]) (false, .bank, granted) N') :
    ¬Permitted (history [(false, .oilA)]) false .bank := by
  have hN' : N' false .oilA = true := by
    obtain ⟨-, hN⟩ := htr
    cases granted with
    | false =>
      obtain rfl : N' = history [(false, .oilA)] := hN
      decide
    | true => exact (hN.2 false .oilA (by decide)).trans (by decide)
  exact fun h => (company_eq_or_sanitized_of_writePermitted h htr hN').elim (by decide) (by decide)

-- One step of information flow in the hypothesis of the theorem that unsanitized information stays
-- in its company dataset, for this fixture.
private abbrev Step (c d : File) : Prop :=
  ∃ (N : Bool → File → Bool) (u : Bool) (granted : Bool) (N' : Bool → File → Bool),
    fixture.2.Tr N (u, d, granted) N' ∧ N' u c = true ∧ N' u d = true ∧ Permitted N u d

-- Subject `false` reads the digest and writes the bank, by the grant and the permission above.
private theorem step_digest_bank : Step .digest .bank :=
  ⟨_, false, true, _, grant_bank_of_digest, by decide, by decide, permitted_bank_of_digest⟩

-- Subject `true` has read the bank only; it may then read and write the bank memo, which is in the
-- bank's company dataset.
private theorem step_bank_bankMemo : Step .bank .bankMemo := by
  refine ⟨history [(true, .bank)], true, true, history [(true, .bankMemo), (true, .bank)],
    ⟨⟨fun _ c hc => ?_, fun _ => rfl⟩, by decide, fun v c hne => ?_⟩, by decide, by decide,
    writePermitted_iff.mpr ⟨Or.inl fun c hc => ?_, fun a ha => ?_⟩⟩
  · cases c <;> first | exact Or.inr rfl | exact absurd hc (by decide)
  · simp only [history, List.mem_cons, hne, false_or]
  · cases c <;> first | exact Or.inr rfl | exact absurd hc (by decide)
  · cases a <;> first | exact Or.inl rfl | exact absurd ha (by decide)

-- A chain of two steps through two subjects: subject `false` reads the digest and writes the bank,
-- then subject `true` reads the bank and writes the bank memo. The digest is not in the memo's
-- company dataset, so the theorem says that it is sanitized.
example : Sanitized company Company.sanitized File.digest :=
  (company_eq_or_sanitized_of_reflTransGen
    ((Relation.ReflTransGen.single step_digest_bank).tail step_bank_bankMemo)).resolve_left
    (by decide)

-- Client use: no chain of permitted flows takes the first oil company's unsanitized information to
-- the bank.
example : ¬Relation.ReflTransGen Step .oilA .bank :=
  fun h => (company_eq_or_sanitized_of_reflTransGen h).elim (by decide) (by decide)

end Cslib.Security.AccessControl.ChineseWall.SanitizationTests
