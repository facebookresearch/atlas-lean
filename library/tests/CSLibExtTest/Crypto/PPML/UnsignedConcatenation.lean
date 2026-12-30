/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.UnsignedConcatenation

/-!
# Examples of comparing unsigned concatenations

The identity is applied to blocks of fixed widths, given as bounded numbers and as bit vectors,
and evaluated at small values. The last examples show that both bounds on the low blocks are needed.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.UnsignedConcatenation

-- Every block bounded by its own width: `xH, yH < 2 ^ h` and `xL, yL < 2 ^ r`.
private theorem bounded_blocks {h r : ℕ} (xH yH : Fin (2 ^ h)) (xL yL : Fin (2 ^ r)) :
    (decide (2 ^ r * (xH : ℕ) + xL < 2 ^ r * (yH : ℕ) + yL),
        decide (2 ^ r * (xH : ℕ) + xL = 2 ^ r * (yH : ℕ) + yL)) =
      (decide (xH < yH) ^^ (decide (xH = yH) && decide (xL < yL)),
        decide (xH = yH) && decide (xL = yL)) := by
  simpa only [Fin.lt_def, Fin.ext_iff] using decide_lt_decide_eq_concat xL.isLt yL.isLt

-- The same identity for core's concatenation of bit vectors, which also puts the high block first.
private theorem bitVec_append {h r : ℕ} (xH yH : BitVec h) (xL yL : BitVec r) :
    (decide (xH ++ xL < yH ++ yL), decide (xH ++ xL = yH ++ yL)) =
      (decide (xH < yH) ^^ (decide (xH = yH) && decide (xL < yL)),
        decide (xH = yH) && decide (xL = yL)) := by
  simp only [BitVec.lt_def, ← BitVec.toNat_inj, BitVec.toNat_append_eq_mul_add,
    Nat.mul_comm _ (2 ^ r)]
  exact decide_lt_decide_eq_concat xL.isLt yL.isLt

-- Two-bit low blocks: `7 < 8`. The high blocks decide although the low blocks compare the other
-- way.
example : (decide (4 * 1 + 3 < 4 * 2 + 0), decide (4 * 1 + 3 = 4 * 2 + 0)) = (true, false) :=
  decide_lt_decide_eq_concat (r := 2) (xH := 1) (xL := 3) (yH := 2) (yL := 0)
    (by decide) (by decide)

-- Equal high blocks: the low blocks decide.
example : (decide (4 * 2 + 1 < 4 * 2 + 3), decide (4 * 2 + 1 = 4 * 2 + 3)) = (true, false) :=
  decide_lt_decide_eq_concat (r := 2) (xH := 2) (xL := 1) (yH := 2) (yL := 3)
    (by decide) (by decide)

-- Equal numbers: the strict comparison is false.
example : (decide (4 * 2 + 3 < 4 * 2 + 3), decide (4 * 2 + 3 = 4 * 2 + 3)) = (false, true) :=
  decide_lt_decide_eq_concat (r := 2) (xH := 2) (xL := 3) (yH := 2) (yL := 3)
    (by decide) (by decide)

-- Low blocks of width zero: both are zero.
example (xH yH : ℕ) :
    (decide (2 ^ 0 * xH + 0 < 2 ^ 0 * yH + 0), decide (2 ^ 0 * xH + 0 = 2 ^ 0 * yH + 0)) =
      (decide (xH < yH) ^^ (decide (xH = yH) && decide (0 < 0)),
        decide (xH = yH) && decide (0 = 0)) :=
  decide_lt_decide_eq_concat Nat.one_pos Nat.one_pos

-- Without `xL < 2 ^ r` both bits fail. At `r = 1`: `3 < 2` is false although `0 < 1`, and `2 = 2`
-- holds although `0 ≠ 1`.
example : decide (2 ^ 1 * 0 + 3 < 2 ^ 1 * 1 + 0) ≠
    (decide (0 < 1) ^^ (decide (0 = 1) && decide (3 < 0))) := by decide

example : decide (2 ^ 1 * 0 + 2 = 2 ^ 1 * 1 + 0) ≠ (decide (0 = 1) && decide (2 = 0)) := by decide

-- Without `yL < 2 ^ r` both bits fail too: `2 < 3` holds although `1 < 0` does not, and `2 = 2`
-- holds although `1 ≠ 0`.
example : decide (2 ^ 1 * 1 + 0 < 2 ^ 1 * 0 + 3) ≠
    (decide (1 < 0) ^^ (decide (1 = 0) && decide (0 < 3))) := by decide

example : decide (2 ^ 1 * 1 + 0 = 2 ^ 1 * 0 + 2) ≠ (decide (1 = 0) && decide (0 = 2)) := by decide

end Cslib.Crypto.PPML.UnsignedConcatenation
