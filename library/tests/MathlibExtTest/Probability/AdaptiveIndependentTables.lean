/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.AdaptiveIndependentTables
import Mathlib.Tactic

/-!
# An adaptive path with a repeated binary query

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.5, Definition 3.31, p. 72, concerns distinct fixed inputs.
The following tree instead stops immediately or repeats an input before asking a second one.
-/

open MathlibExt.Probability.AdaptiveIndependentTables

namespace MathlibExtTest.AdaptiveIndependentTables

/-- **Stopping, replaying and contradicting a read.** For a two-wise law on three binary
positions, read the first bit and stop on zero. Otherwise read that bit again and then read
the second bit. The short transcript has mass one half, the indicated three-read transcript
has mass one quarter, and changing only its repeated answer makes its mass zero.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.5, Definition 3.31, p. 72, fixes distinct inputs; the three
transcript masses under stopping and repetition are applications of the adaptive theorem here. -/
public theorem repeat_stop (p : (Fin 3 → Bool) → ℚ) (hp : KWise 2 p) :
    let t : Tree (Fin 3) Bool Bool := .ask 0 fun a ↦ if a then
      .ask 0 fun _ ↦ .ask 1 Tree.leaf else .leaf false
    mass p (fun f ↦ run t f = ([(0, false)], false)) = 1 / 2 ∧
    mass p (fun f ↦ run t f = ([(0, true), (0, true), (1, false)], false)) = 1 / 4 ∧
    mass p (fun f ↦ run t f = ([(0, true), (0, false), (1, false)], false)) = 0 := by
  intro t; refine ⟨?_, ?_, ?_⟩ <;> rw [transcript hp _ _ _ (by decide)]
  · rw [ite_eq_left ⟨fun _ ↦ false, rfl⟩, Fintype.card_bool]; norm_num
  · rw [ite_eq_left ⟨![true, false, false], rfl⟩, Fintype.card_bool]; norm_num
  · rw [ite_eq_right (by decide)]

end MathlibExtTest.AdaptiveIndependentTables
