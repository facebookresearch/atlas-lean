/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.MLKEM.CompressionRounding
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.PublicKey.MLKEM

-- Client use at `q = 3329` and width `11`: round trips are exact.
example (y : ZMod (2 ^ 11)) :
    (coefficientCompression 3329 11).1 ((coefficientCompression 3329 11).2 y) = y :=
  (coefficientCompression_rounding 3329 11).1 (by norm_num) y

-- The round trip can fail when `2^d > q`: at `q = 3`, `d = 2`, the tie `6/4` decompresses `2`
-- to `2`, and `8/3` compresses `2` to `3`.
example : (coefficientCompression 3 2).1 ((coefficientCompression 3 2).2 2) ≠ 2 := by
  have hD : (coefficientCompression 3 2).2 2 = 2 := by
    simpa only [Int.cast_ofNat] using
      decompress_eq_of_mem_Ico (q := 3) (d := 2) (y := 2) (k := 2) (by
        norm_num [Set.mem_Ico, show (2 : ZMod (2 ^ 2)).val = 2 by decide])
  have hC : (coefficientCompression 3 2).1 2 = 3 := by
    simpa only [Int.cast_ofNat] using
      compress_eq_of_mem_Ico (q := 3) (d := 2) (x := 2) (k := 3) (by
        norm_num [Set.mem_Ico, show (2 : ZMod 3).val = 2 by decide])
  rw [hD, hC]
  decide

-- Client use at `q = 3329` and width four: the error bound is the nearest integer to
-- `3329 / 32`, which is `104`.
example (x : ZMod 3329) :
    |((coefficientCompression 3329 4).2 ((coefficientCompression 3329 4).1 x) - x).valMinAbs| ≤
      104 := by
  have h := (coefficientCompression_rounding 3329 4).2.1 x
  rwa [show round (((3329 : ℕ) : ℚ) / 2 ^ (4 + 1)) = 104 by
    rw [round_eq_iff]; norm_num] at h

-- The bound `104` is attained: `16 · 104 / 3329 < 1/2`, so `104` compresses to `0`, which
-- decompresses to `0`.
example :
    ((coefficientCompression 3329 4).2 ((coefficientCompression 3329 4).1 104) - 104).valMinAbs =
      -104 := by
  have hC : (coefficientCompression 3329 4).1 104 = 0 := by
    simpa only [Int.cast_zero] using
      compress_eq_of_mem_Ico (q := 3329) (d := 4) (x := 104) (k := 0) (by
        norm_num [Set.mem_Ico, show (104 : ZMod 3329).val = 104 by decide])
  have hD : (coefficientCompression 3329 4).2 0 = 0 := by
    simpa only [Int.cast_zero] using
      decompress_eq_of_mem_Ico (q := 3329) (d := 4) (y := 0) (k := 0) (by
        norm_num [Set.mem_Ico, ZMod.val_zero])
  rw [hC, hD]
  decide

-- Width zero, which the bound also covers: every residue modulo `7` compresses to `0`, and the
-- bound is `4`, from the tie `7/2` rounded up.
example (x : ZMod 7) :
    |((coefficientCompression 7 0).2 ((coefficientCompression 7 0).1 x) - x).valMinAbs| ≤ 4 := by
  have h := (coefficientCompression_rounding 7 0).2.1 x
  rwa [show round (((7 : ℕ) : ℚ) / 2 ^ (0 + 1)) = 4 by rw [round_eq_iff]; norm_num] at h

-- Client use at `q = 3329`: the error `-831` is the most negative one with `4 |w| + 2 < q`, and
-- both bits survive it.
example (μ : ZMod (2 ^ 1)) :
    (coefficientCompression 3329 1).1 ((coefficientCompression 3329 1).2 μ + -831) = μ :=
  (coefficientCompression_rounding 3329 1).2.2 (-831) (by
    rw [show (-831 : ZMod 3329).valMinAbs = -831 by decide]; norm_num) μ

-- The error bound is sharp at `q = 3329`: with `w = 832`, so `4 · 832 + 2 = 3330`, the bit `1`
-- decompresses to `1665`, and `2 · 2497 / 3329 ≥ 3/2` compresses `1665 + 832` to `0`.
example : (coefficientCompression 3329 1).1 ((coefficientCompression 3329 1).2 1 + 832) = 0 := by
  rw [(decompress_one_bit 3329).2, show (((3329 + 1) / 2 : ℕ) : ZMod 3329) + 832 = 2497 by decide]
  calc
    _ = ((2 : ℤ) : ZMod (2 ^ 1)) := compress_eq_of_mem_Ico (k := 2) (by
      norm_num [Set.mem_Ico, show (2497 : ZMod 3329).val = 2497 by decide])
    _ = 0 := by decide

end Cslib.Crypto.PublicKey.MLKEM
