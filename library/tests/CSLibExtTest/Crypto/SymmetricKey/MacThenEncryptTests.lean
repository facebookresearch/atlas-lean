/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.SymmetricKey.MacThenEncrypt
import Batteries.Tactic.Lint

/-!
# MAC-then-encrypt tests

Check correctness when the MAC and cipher are correct, then exercise framing, tag verification,
freshness and the zero-query fallback on bits. For a correct cipher on framed pairs, test
integrity on `n`-bit messages under query caps `q n` given MAC security at caps `q n + 1`.
-/

namespace Cslib.Crypto.MacThenEncryptTests

open Cslib.Crypto.Framework Cslib.Crypto.MacThenEncrypt

-- Correct components give a correct cipher, including when tagging is randomized.
example {X K L T C : Type} {M : MACScheme X L T} {E : SymmEncScheme (X × T) K C}
    (hM : M.Correct) (hE : E.Correct) : (scheme M E).Correct := by
  rintro ⟨l, k⟩ hk m c hc
  simp only [scheme, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image,
    Prod.mk.injEq] at hk hc
  obtain ⟨_, hl, _, hk, rfl, rfl⟩ := hk
  obtain ⟨t, ht, hc⟩ := hc
  simp [scheme, hE _ hk _ _ hc, hM _ hl _ _ ht]

-- A frame is either a pair of bits or a parsing failure. The tag must equal the message.
private noncomputable def frame : SymmEncScheme (Bool × Bool) Unit (Option (Bool × Bool)) where
  gen := PMF.pure ()
  enc _ p := PMF.pure (some p)
  dec _ c := c

private noncomputable def tag : MACScheme Bool Unit Bool where
  gen := PMF.pure ()
  tag _ m := PMF.pure m
  verify _ m t := m == t

example (m : Bool) : (scheme tag frame).enc ((), ()) m = PMF.pure (some (m, m)) := by
  simp [scheme, frame, tag]

example : (scheme tag frame).dec ((), ()) none = none := rfl
example : (scheme tag frame).dec ((), ()) (some (true, false)) = none := rfl
example : (scheme tag frame).dec ((), ()) (some (true, true)) = some true := rfl

-- A query for false makes exactly that message ineligible, even when its tag is valid.
private noncomputable def oneQuery (m t : Bool) : CtxtForger Bool (Option (Bool × Bool)) Unit where
  coins := PMF.pure ()
  forge _ := .liftBind false fun _ => .pure (some (m, t))

example (m t : Bool) : ptxtGame (scheme tag frame) (oneQuery m t) = PMF.pure (m && t) := by
  simp only [ptxtGame, scheme, tag, frame, oneQuery, OracleComp.evalLog, PMF.pure_bind,
    PMF.pure_map]
  cases m <;> cases t <;> rfl

-- No initial query supplies a tag on this branch. The extra query makes the fallback lose.
private noncomputable def noFrame : CtxtForger Bool (Option (Bool × Bool)) Unit where
  coins := PMF.pure ()
  forge _ := .pure none

example : mMacGame tag (reduction frame true noFrame) = PMF.pure false := by
  rw [← ptxtGame_eq_mMacGame]
  simp [ptxtGame, scheme, tag, frame, noFrame, PMF.pure_map]

example : (reduction frame true noFrame).OracleBounded 1 ∧
    ¬ (reduction frame true noFrame).OracleBounded 0 := by
  refine ⟨(reduction_bounded frame true (A := noFrame) (q := 0) (fun _ => trivial)).1, ?_⟩
  intro h
  exact Bool.noConfusion (h.2 ((), ())).1

-- A concrete instantiation: use query caps alone (not a model of running time). Both direct
-- and wrapped forgers then fit the same MAC cap, with no separate closure assumption.
example {K L T C : ℕ → Type} (q : ℕ → ℕ)
    (M : (n : ℕ) → MACScheme (Fin n → Bool) (L n) (T n))
    (E : (n : ℕ) → SymmEncScheme ((Fin n → Bool) × T n) (K n) (C n))
    (hE : ∀ n, (E n).Correct)
    (hM : ∀ S : ℕ → SampleFam.{0}, AsymptoticallySecure
      (fun n (B : MMACForger (S n) (Fin n → Bool) (T n)) => mMacAdvantage (M n) B)
      (fun B => ∀ n, (B n).OracleBounded (q n + 1))) :
    (plaintextIntegrity (fun _ A => ∀ n, (A n).QueryBounded (q n))).1
      (fun n => scheme (M n) (E n)) := by
  refine plaintextIntegrity_of_unforgeable M E hE _
    (fun _ B => ∀ n, (B n).OracleBounded (q n + 1)) ?_
  intro S B hB
  apply hM S B
  cases hB with
  | direct h => exact h
  | withCipher h => exact fun n => (reduction_bounded _ _ (h n)).1

end Cslib.Crypto.MacThenEncryptTests

#lint only unusedArguments in CSLibExt.Crypto.SymmetricKey.MacThenEncrypt
#lint only unusedArguments
