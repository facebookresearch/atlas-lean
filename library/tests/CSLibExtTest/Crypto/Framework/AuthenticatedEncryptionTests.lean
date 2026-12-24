/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.AuthenticatedEncryption

/-!
# Tests for authenticated encryption

For an arbitrary family of symmetric ciphers: when no adversary counts as efficient, both
authenticated encryption and its one-time refinement hold; ordinary authenticated encryption
implies the one-time refinement; and without the one-time flag the query bounds drop out of the
condition.
-/

@[expose] public section

namespace Cslib.Crypto.FrameworkTests.AuthenticatedEncryption

open Cslib.Crypto.Framework

universe u v w r

variable (M : ℕ → Type u) (K : ℕ → Type v) (C : ℕ → Type w) [∀ n, DecidableEq (C n)]
  (S : (n : ℕ) → SymmEncScheme (M n) (K n) (C n))

-- When no adversary counts as efficient, both notions hold.
example (oneTime : Bool) :
    (authenticatedEncryption.{u, v, w, r} M K C S (fun _ _ => False) (fun _ _ => False)).1
      oneTime :=
  ((authenticatedEncryption.{u, v, w, r} M K C S _ _).2 oneTime).2
    ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩

variable (EfficientCPA : (R : ℕ → Type r) → ((n : ℕ) → CPAAdversary (M n) (C n) (R n)) → Prop)
  (EfficientCtxt : (R : ℕ → Type r) → ((n : ℕ) → CtxtForger (M n) (C n) (R n)) → Prop)

-- Ordinary authenticated encryption implies its one-time refinement.
example (h : (authenticatedEncryption M K C S EfficientCPA EfficientCtxt).1 false) :
    (authenticatedEncryption M K C S EfficientCPA EfficientCtxt).1 true := by
  have h' := ((authenticatedEncryption M K C S EfficientCPA EfficientCtxt).2 false).1 h
  refine ((authenticatedEncryption M K C S EfficientCPA EfficientCtxt).2 true).2 ⟨?_, ?_⟩
  · exact fun R A hA _ => h'.1 R A hA (fun hf => absurd hf Bool.false_ne_true)
  · exact fun R A hA _ => h'.2 R A hA (fun hf => absurd hf Bool.false_ne_true)

-- Without the one-time flag, the query bounds drop out of the condition.
example : (authenticatedEncryption M K C S EfficientCPA EfficientCtxt).1 false ↔
    ((∀ (R : ℕ → Type r) (A : (n : ℕ) → CPAAdversary (M n) (C n) (R n)), EfficientCPA R A →
        Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
          (fun n : ℕ => cpaAdvantage (S n) (A n))) ∧
      (∀ (R : ℕ → Type r) (A : (n : ℕ) → CtxtForger (M n) (C n) (R n)), EfficientCtxt R A →
        Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
          (fun n : ℕ => ctxtAdvantage (S n) (A n)))) := by
  rw [(authenticatedEncryption M K C S EfficientCPA EfficientCtxt).2 false]
  simp only [Bool.false_eq_true, false_implies, true_implies]

end Cslib.Crypto.FrameworkTests.AuthenticatedEncryption
