/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ChannelGuessingCapacity
import Mathlib.Tactic

/-! # A skew prior can conceal the sharp guessing factor

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §6.4, Problem 6.7(1), p. 206, asks about optimal prediction. The rational tables below test the distinction between the input itself and a refined auxiliary secret. -/

open Finset InformationTheory.ChannelGuessingCapacity
namespace ChannelGuessingCapacityTest

private lemma binary (v : Bool → ℚ) : peak v = max (v false) (v true) := by
  apply le_antisymm
  · apply sup'_le; intro x _; cases x <;> simp
  · apply max_le <;> apply le_sup' _ (mem_univ _)

private def noisy (x y : Bool) : ℚ := if x = y then 3/4 else 1/4
private def prior (s x : Bool) : ℚ := if s = x then (if x then 1/10 else 9/10) else 0

-- For the original bit, guessing false is optimal both before and after observation.
-- Nevertheless the channel-wide factor is 3/2. The rare output does not compel a new guess.
example : factor noisy = 3/2 ∧ scores prior noisy = (9/10,9/10) := by
  norm_num [factor,scores,binary,Fintype.sum_bool,noisy,prior]

-- Split the 9:1 input into ten equally likely private labels. The observed input law is
-- unchanged, but the optimal posterior success for these labels is now 3/20, not 1/10.
example : let n (x : Bool) : ℕ := if x then 1 else 9
    let S := (x : Bool) × Fin (n x)
    let _ : Nonempty S := ⟨⟨true,0,by decide⟩⟩
    let p (s : S) (x : Bool) : ℚ := if s.1 = x then 1/10 else 0
    (∀ x, ∑ s, p s x = if x then 1/10 else 9/10) ∧ (scores p noisy) = (1/10,3/20) := by
  intro n S inst p
  have H := split_input noisy n (by intro x; cases x <;> decide)
  have D : (∑ x, (n x : ℚ)) = 10 := by norm_num [n,Fintype.sum_bool]
  have F : factor noisy = 3/2 := by norm_num [factor,binary,Fintype.sum_bool,noisy]
  dsimp only at H; rw [D] at H; norm_num [F] at H
  refine ⟨fun x ↦ ?_,Prod.ext H.2.1 H.2.2⟩
  cases x
  · simpa [p,n] using H.1.1
  · simpa [p,n] using H.1.2

-- Collapsing both observations to one loses the gain, even though neither original
-- output column has zero mass.
example : factor (fun (x : Bool) (_ : Unit) ↦ ∑ y, noisy x y) = 1 := by
  norm_num [factor,binary,Fintype.sum_bool,noisy]

end ChannelGuessingCapacityTest
