/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Comparison and equality of unsigned concatenations

Let `X = 2 ^ r * xH + xL` and `Y = 2 ^ r * yH + yL` be two unsigned numbers, each a high block
followed by a low block of `r` bits, so `xL, yL < 2 ^ r`. The comparison and equality bits of the
blocks determine those of `X` and `Y`: the high blocks decide unless they are equal, and then the
low blocks decide. The two cases of strict comparison exclude each other, so XOR combines them.

This is the arithmetic identity alone, not a comparison protocol or a security proof.
-/

public section

namespace Cslib.Crypto.PPML.UnsignedConcatenation

/-- **Comparison and equality of unsigned concatenations.** Let `r`, `xH`, `xL`, `yH` and `yL` be
natural numbers with `xL < 2 ^ r` and `yL < 2 ^ r`. Here `xH` and `yH` are high blocks, `xL` and
`yL` are low blocks of `r` bits, and `X = 2 ^ r * xH + xL` and `Y = 2 ^ r * yH + yL` are the
unsigned concatenations, high block first. Booleans stand for bits: `decide A`, written `[A]`
here, is `1` when `A` holds and `0` otherwise, `^^` is XOR (`⊕`) and `&&` is AND (`∧`). Then the
pair of bits `([X < Y], [X = Y])` equals
`([xH < yH] ⊕ ([xH = yH] ∧ [xL < yL]), [xH = yH] ∧ [xL = yL])`.

The bounds on the two low blocks are the only hypotheses. The high blocks need no bound, so the
identity covers high blocks `xH, yH < 2 ^ h` of every width `h`. The width `r` may be zero, and
then `xL = yL = 0`.

Source: Rathee et al., *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020,
[§3.1, Equation (1) for the comparison and Algorithm 1, line 18, for the
equality](https://arxiv.org/abs/2010.06457v1) (not read; unverified). -/
theorem decide_lt_decide_eq_concat {r xH xL yH yL : ℕ} (hxL : xL < 2 ^ r) (hyL : yL < 2 ^ r) :
    (decide (2 ^ r * xH + xL < 2 ^ r * yH + yL), decide (2 ^ r * xH + xL = 2 ^ r * yH + yL)) =
      (decide (xH < yH) ^^ (decide (xH = yH) && decide (xL < yL)),
        decide (xH = yH) && decide (xL = yL)) := by
  rw [Nat.mul_comm _ xH, Nat.mul_comm _ yH]
  obtain h | rfl | h := Nat.lt_trichotomy xH yH
  · have hXY := (Nat.mul_add_lt_iff_of_lt hxL hyL).2 (.inl h)
    simp [hXY, Nat.ne_of_lt hXY, h, Nat.ne_of_lt h]
  · simp
  · have hYX := (Nat.mul_add_lt_iff_of_lt hyL hxL).2 (.inl h)
    simp [Nat.lt_asymm hYX, Nat.ne_of_gt hYX, Nat.lt_asymm h, Nat.ne_of_gt h]

end Cslib.Crypto.PPML.UnsignedConcatenation
