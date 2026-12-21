/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.UnpredictableBitObstruction
import Mathlib.Tactic

open InformationTheory.UnpredictableBits Finset

namespace MathlibExtTest.InformationTheory.UnpredictableBitObstruction

/-- **Two-bit AND with a three-to-one fiber split.** Favor the false output of AND on two
bits at $δ=1/4$. The resulting distribution has strictly positive atom masses, satisfies the
next-bit condition and assigns probability $1/10$ to output one. This is a strict inequality
against the permitted $1/4$ rather than an artifact of an empty output fiber.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.6, p. 170, gives the general obstruction; this two-bit AND example is
supplied here. With δ=1/4 the unequal fibers give probability 1/10 of one under a full-support
valid source. -/
public theorem two_bit_and :
    let f (x : Fin 2 → Bool) := x 0 && x 1
    let P := tilted f false (1 / 4) (by norm_num) (by norm_num)
    IsSource (1 / 4) P ∧ (∀ x, 0 < (P x).toReal) ∧ ((P.map f) true).toReal = 1 / 10 := by
  intro f P
  obtain ⟨hs, hpos⟩ := tilted_source f false (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  refine ⟨hs, hpos, ?_⟩
  have h := tilted_output f false (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hf : (univ.filter fun x ↦ f x = false).card = 3 := by dsimp [f]; decide +kernel
  have ht : (univ.filter fun x ↦ f x ≠ false).card = 1 := by dsimp [f]; decide +kernel
  dsimp only at h
  rw [hf, ht] at h
  change ((P.map f) false).toReal = _ at h
  have hfalse : ((P.map f) false).toReal = 9 / 10 := h.trans (by norm_num)
  have hsum := (P.map f).tsum_coe
  rw [tsum_fintype] at hsum
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun b _ ↦ (P.map f).apply_ne_top b), Fintype.sum_bool,
    ENNReal.toReal_one] at hr
  linarith

-- Equality at the sharp tolerance is permitted, while any universal tolerance below it fails.
example : let acceptable := {ε : ℝ | ∃ f : (Fin 2 → Bool) → Bool, ∀ P : PMF (Fin 2 → Bool),
    IsSource (1 / 4) P → |((P.map f) true).toReal - 1 / 2| ≤ ε}
    (1 / 4 : ℝ) ∈ acceptable ∧ (1 / 5 : ℝ) ∉ acceptable := by
  intro acceptable
  have h : IsLeast acceptable (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
      optimal_error (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  exact ⟨h.1, fun he ↦ (by norm_num : ¬(1 / 4 : ℝ) ≤ 1 / 5) (h.2 he)⟩

-- At the fair endpoint, the first-bit rule has zero error on every admissible source.
example (P : PMF (Fin 2 → Bool)) (hp : IsSource (1 / 2) P) :
    ((P.map fun x ↦ x 0) true).toReal = 1 / 2 := by
  have h := first_bit_error (by decide : 0 < 2) P hp
  rw [sub_self, abs_nonpos_iff, sub_eq_zero] at h
  exact h

end MathlibExtTest.InformationTheory.UnpredictableBitObstruction
