/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedMarginalGuessing
import Mathlib.Tactic

/-! # Guessing with fixed binary marginals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §6.4, Problem 6.7(5), p. 206, requests an entropy separation. These small transport and guessing examples check the bounds proved here. -/

namespace FixedMarginalGuessingTest
open InformationTheory.FixedMarginalGuessing Finset

private noncomputable def p (a : Bool) : ℝ := if a then 3/4 else 1/4
private noncomputable def q (_ : Bool) : ℝ := 1/2

-- With one atom larger than either target bin, merely having two observation symbols is
-- not enough. Three quarters is achievable, but even changing the predictor cannot do better.
example : (∃ t, Couples p q t ∧ ∑ x, t x x = 3/4) ∧
    ∀ (g : Bool → Bool) t, Couples p q t → (∑ x, t x (g x)) ≤ 3/4 := by
  have hp (x : Bool) : 0 ≤ p x := by cases x <;> norm_num [p]
  have hq (x : Bool) : 0 ≤ q x := by norm_num [q]
  have m : ∑ x, p x = ∑ x, q x := by norm_num [Fintype.sum_bool,p,q]
  constructor
  · obtain ⟨t,ht,h⟩ := (fixed p q hp hq m id).2
    refine ⟨t,ht,?_⟩
    norm_num [Fintype.sum_bool,bucket,p,q] at h ⊢; exact h
  · intro g t ht
    have H := (fixed p q hp hq m g).1 t ht
    cases h : g true <;> cases h' : g false <;>
      norm_num [Fintype.sum_bool,bucket,p,q,h,h'] at H ⊢ <;> linarith

-- On two-bit words the uniform message has two bits of min-entropy. The most likely
-- observation and the optimal guess under the joint law both have mass exactly 5/8.
example : ∃ (w : (Fin 2 → Bool) → ℝ) (t : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ),
    Couples w (fun _ : Fin 2 → Bool ↦ 1/4) t ∧
    w (fun _ ↦ false) = 5/8 ∧ (∑ x, t x x) = 5/8 := by
  obtain ⟨w,t,ht,hz,_,hd,_,_,_⟩ := bits 2
  exact ⟨w,t,by norm_num at ht ⊢; exact ht,by norm_num at hz ⊢; exact hz,
    by norm_num at hd ⊢; exact hd⟩

end FixedMarginalGuessingTest
