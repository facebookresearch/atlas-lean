/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # One public challenge rejecting every proposed witness -/

@[expose] public section

namespace CommonChallenge
open Finset

/-- **Challenges answerable for one witness.**
For a Boolean verifier on witnesses, public challenges and replies, retain a challenge when
at least one reply passes. Challenges and replies range over finite types. Empty reply
spaces therefore give empty answerable sets.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Theorem 8.16, p. 157, <https://theory.cs.princeton.edu/complexity/book.pdf>.
These sets isolate the soundness events used in the proof. -/
def answerable {W R A : Type*} [Fintype R] [Fintype A] (V : W → R → A → Bool) (w : W) : Finset R :=
  univ.filter fun r => decide (∃ a, V w r a = true)

/-- **A shared rejecting challenge from a strict sum of counts.**
If the sum of the answerable-challenge counts across all witnesses is strictly below the
number of challenges, a single challenge defeats every witness and every reply. The sets
may overlap arbitrarily: no independence of the witnesses' outcomes is required.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Theorem 8.16, p. 157, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is the finite union-bound step, keeping the strict inequality explicit. -/
theorem reject_all {W R A : Type*} [Fintype W] [Fintype R] [Fintype A]
    (V : W → R → A → Bool) (h : ∑ w, (answerable V w).card < Fintype.card R) :
    ∃ r : R, ∀ w a, V w r a = false := by
  classical
  have small : (univ.biUnion (answerable V)).card < Fintype.card R :=
    lt_of_le_of_lt Finset.card_biUnion_le h
  by_contra! no
  have cover : univ.biUnion (answerable V) = univ := by
    ext r; simpa [answerable] using no r
  rw [cover,Finset.card_univ] at small; omega

/-- **Witness existence equals answerability after the public challenge.**
Let a finite set of witnesses carry a goodness predicate. Suppose each good witness has a
reply to every public challenge. When none is good, assume at most $b$ challenges per
witness admit any reply, where the witness count times $b$ is strictly less than the number
of challenges. Then a good witness exists exactly when, after each challenge, some witness
and some reply can pass. The verifier is deterministic once all three inputs are fixed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Theorem 8.16, p. 157, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is the challenge exchange, not the accompanying complexity-class collapse. -/
theorem exchange {W R A : Type*} [Fintype W] [Fintype R] [Fintype A]
    (V : W → R → A → Bool) (good : W → Prop) (b : Nat)
    (complete : ∀ w, good w → ∀ r, ∃ a, V w r a = true)
    (sound : (¬∃ w, good w) → ∀ w, (answerable V w).card ≤ b)
    (budget : Fintype.card W * b < Fintype.card R) :
    (∃ w, good w) ↔ ∀ r, ∃ w a, V w r a = true := by
  constructor
  · rintro ⟨w,hw⟩ r; obtain ⟨a,ha⟩ := complete w hw r; exact ⟨w,a,ha⟩
  · intro accepts; by_contra no
    have sumle := Finset.sum_le_sum (s := (univ : Finset W)) (fun w _ => sound no w)
    have sumlt : ∑ w, (answerable V w).card < Fintype.card R := by
      exact lt_of_le_of_lt (by simpa using sumle) budget
    obtain ⟨r,hr⟩ := reject_all V sumlt; obtain ⟨w,a,ha⟩ := accepts r; rw [hr] at ha; contradiction

end CommonChallenge
