/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.MACVerificationSecurity

/-! # MAC security with verification queries: regression checks

On a MAC whose verification accepts every tag, a verification query on a pair never signed wins,
and a replayed signing answer does not. The security predicate is the proposition of its
characterization, and it fails for that MAC as soon as the one-query adversary counts as
efficient. -/

namespace Cslib.Crypto.Framework

/-- A MAC on one-element message, key and tag types whose verification accepts every tag. -/
private noncomputable def acceptAll : MACScheme Unit Unit Unit where
  gen := PMF.pure ()
  tag _ _ := PMF.pure ()
  verify _ _ _ := true

/-- An adversary that makes one verification query, on a pair it never had signed. -/
private noncomputable def verifyOnce : MACVerificationForger Unit Unit Unit where
  coins := PMF.pure ()
  forge _ := .liftBind (.inr ((), ())) fun _ => .pure ()

/-- An adversary that asks for a tag and submits the answer to the verification oracle. -/
private noncomputable def replay : MACVerificationForger Unit Unit Unit where
  coins := PMF.pure ()
  forge _ := .liftBind (.inl ()) fun t => .liftBind (.inr ((), t)) fun _ => .pure ()

private theorem winProb_verifyOnce :
    winProb (macStrongVerificationGame acceptAll verifyOnce) = 1 := by
  have h : macStrongVerificationGame acceptAll verifyOnce = PMF.pure true := by
    simp only [macStrongVerificationGame, acceptAll, verifyOnce, PMF.pure_bind]
    rfl
  simp [h]

-- An accepted pair that the signing oracle returned is no forgery.
example : winProb (macStrongVerificationGame acceptAll replay) = 0 := by
  have h : macStrongVerificationGame acceptAll replay = PMF.pure false := by
    simp only [macStrongVerificationGame, acceptAll, replay, PMF.pure_bind, runMACVerification]
    rfl
  simp [h]

-- The predicate is the proposition of its characterization.
example (M K T R : ℕ → Type) [∀ n, DecidableEq (M n)] [∀ n, DecidableEq (T n)]
    (Efficient : ((n : ℕ) → MACVerificationForger (M n) (T n) (R n)) → Prop)
    (S : (n : ℕ) → MACScheme (M n) (K n) (T n)) :
    (macStrongVerificationSecure M K T R Efficient).1 S ↔
      ∀ A, Efficient A → ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        winProb (macStrongVerificationGame (S n) (A n)) ≤ 1 / (n : ℝ) ^ c :=
  (macStrongVerificationSecure M K T R Efficient).2 S

-- The MAC that accepts every tag is insecure once the one-query adversary counts as efficient.
example (Efficient : ((n : ℕ) → MACVerificationForger Unit Unit Unit) → Prop)
    (h : Efficient fun _ => verifyOnce) :
    ¬ (macStrongVerificationSecure (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
        (fun _ => Unit) Efficient).1 fun _ => acceptAll := by
  rw [(macStrongVerificationSecure _ _ _ _ Efficient).2]
  intro hS
  obtain ⟨N, hN⟩ := hS _ h 1
  have h2 := hN (max N 2) (le_max_left N 2)
  rw [winProb_verifyOnce, pow_one] at h2
  have h3 : (2 : ℝ) ≤ ((max N 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 2
  have h4 : 1 / ((max N 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h3
  linarith

end Cslib.Crypto.Framework
