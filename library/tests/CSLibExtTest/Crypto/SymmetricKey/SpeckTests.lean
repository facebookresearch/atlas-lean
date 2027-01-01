/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.Modes
import CSLibExt.Crypto.SymmetricKey.Speck

/-!
# Tests for the Speck round function

The numerical values were computed by hand from the formula for the round.
-/

namespace Cslib.Crypto.SpeckTests

open Cslib.Crypto.Speck

-- At word size 16, `0x1234 ⋙ 7 = 0x6824`, `0x6824 + 0x0f0f = 0x7733` and `0x0f0f ⋘ 2 = 0x3c3c`.
example : speckRound 7 2 0xaaaa#16 (0x1234#16, 0x0f0f#16) = (0xdd99#16, 0xe1a5#16) := by decide

-- The inverse round recovers the block from the output above.
example : (speckRound 7 2 0xaaaa#16).symm (0xdd99#16, 0xe1a5#16) = (0x1234#16, 0x0f0f#16) := by
  decide

-- The addition is modulo `2 ^ 16`: `0xffff + 1 = 0`.
example : speckRound 7 2 0#16 (0xffff#16, 1#16) = (0#16, 4#16) := by decide

-- At word size 32 the rotation amounts are 8 and 3, and a rotated bit wraps around.
example : speckRound 8 3 1#32 (1#32, 0x20000000#32) = (0x21000001#32, 0x21000000#32) := by decide

-- Rotation amounts are read modulo the word size.
example : speckRound 23 18 0xaaaa#16 (0x1234#16, 0x0f0f#16) = (0xdd99#16, 0xe1a5#16) := by decide

-- The recurrence computes the second word from the first word of the output.
example {k : ℕ} (α β : ℕ) (K L R : BitVec k) :
    (speckRound α β K (L, R)).2 = R.rotateLeft β ^^^ (speckRound α β K (L, R)).1 :=
  ((speckRound_eq_iff α β K L R _ _).1 rfl).2

example : speckRotationAmounts 16 = (7, 2) := by decide

example : speckRotationAmounts 32 = (8, 3) := by decide

-- No rounds fix every block; two rounds apply the round with the first key first.
example {k : ℕ} (α β : ℕ) (K : Fin 0 → BitVec k) (p : BitVec k × BitVec k) :
    speckRounds α β K p = p :=
  rfl

example {k : ℕ} (α β : ℕ) (K : Fin 2 → BitVec k) (p : BitVec k × BitVec k) :
    speckRounds α β K p = speckRound α β (K 1) (speckRound α β (K 0) p) :=
  rfl

-- With zero round keys, Speck32/64 fixes the zero block, and one round moves the block `(0, 1)`.
example : speck32Rounds (fun _ => 0) (0, 0) = (0, 0) :=
  speckRounds_eq_last 7 2 (fun _ => 0) (fun _ => (0, 0)) fun _ => by decide

example : speckRound 7 2 0#16 (0, 1) = (1, 5) := by decide

-- Speck32/64 uses the rotation amounts of word size 16.
example (K : Fin 22 → BitVec 16) :
    speck32Rounds K = speckRounds (speckRotationAmounts 16).1 (speckRotationAmounts 16).2 K :=
  rfl

-- The rounds of Speck32/64, keyed by their round keys, have the type of a block cipher.
example : Cslib.Crypto.Modes.BlockCipher (Fin 22 → BitVec 16) (BitVec 16 × BitVec 16) :=
  speck32Rounds

end Cslib.Crypto.SpeckTests
