/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRange
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Tests for framed list splicing and key-range checks

Tests in this file:
- `bitDecode_append_and_afterFrame` on concrete decoded lists (both full append and tail append).
- `rangeKeyCheck` accepting a strictly increasing `0, 1, 2` pair table and rejecting out-of-order,
  duplicate-key, and zero-length (`n = 0`) tables.
- `polyRangeKeyCheck` on polynomial-time arguments.
-/

namespace CSLibExtTest.Computability.Complexity.PolynomialEncoding.FrameRange

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameRange StreamScan

/-- Splicing two encoded `List ℕ` values decodes to both the append and the tail append. -/
example :
    bitDecode (α := List ℕ) (bitEncode ([1, 2] : List ℕ) ++ bitEncode ([3] : List ℕ)) =
      some [1, 2, 3] ∧
    bitDecode (α := List ℕ)
      (afterFrame (bitEncode ([1, 2] : List ℕ)) ++ bitEncode ([3] : List ℕ)) =
      some [2, 3] :=
  bitDecode_append_and_afterFrame (bitDecode_bitEncode [1, 2]) (bitDecode_bitEncode [3])

/-- `rangeKeyCheck` accepts a valid table `[(0, 5), (1, 0), (2, 7)]` for `n = 3`. -/
example :
    rangeKeyCheck (bitEncode (3 : ℕ)) (bitEncode ([(0, 5), (1, 0), (2, 7)] : List (ℕ × ℕ)))
      (bitEncode ((3, 0) : ℕ × ℕ)) = true := by
  rw [rangeKeyCheck_eq (key := Prod.fst) (fun h => Option.some.inj (decode_pair_fields h).1)
    (bitDecode_bitEncode 3) (bitDecode_bitEncode [(0, 5), (1, 0), (2, 7)])
    (bitDecode_bitEncode (3, 0)) rfl]
  decide

/-- `rangeKeyCheck` rejects an out-of-order table `[(0, 0), (2, 0), (1, 0)]` for `n = 3`. -/
example :
    rangeKeyCheck (bitEncode (3 : ℕ)) (bitEncode ([(0, 0), (2, 0), (1, 0)] : List (ℕ × ℕ)))
      (bitEncode ((3, 0) : ℕ × ℕ)) = false := by
  rw [rangeKeyCheck_eq (key := Prod.fst) (fun h => Option.some.inj (decode_pair_fields h).1)
    (bitDecode_bitEncode 3) (bitDecode_bitEncode [(0, 0), (2, 0), (1, 0)])
    (bitDecode_bitEncode (3, 0)) rfl]
  decide

/-- `rangeKeyCheck` rejects a duplicate-key table `[(0, 0), (1, 0), (1, 1)]` for `n = 3`. -/
example :
    rangeKeyCheck (bitEncode (3 : ℕ)) (bitEncode ([(0, 0), (1, 0), (1, 1)] : List (ℕ × ℕ)))
      (bitEncode ((3, 0) : ℕ × ℕ)) = false := by
  rw [rangeKeyCheck_eq (key := Prod.fst) (fun h => Option.some.inj (decode_pair_fields h).1)
    (bitDecode_bitEncode 3) (bitDecode_bitEncode [(0, 0), (1, 0), (1, 1)])
    (bitDecode_bitEncode (3, 0)) rfl]
  decide

/-- `rangeKeyCheck` rejects the empty table for `n = 0`. -/
example :
    rangeKeyCheck (bitEncode (0 : ℕ)) (bitEncode ([] : List (ℕ × ℕ)))
      (bitEncode ((0, 0) : ℕ × ℕ)) = false := by
  rw [rangeKeyCheck_eq (key := Prod.fst) (fun h => Option.some.inj (decode_pair_fields h).1)
    (bitDecode_bitEncode 0) (bitDecode_bitEncode ([] : List (ℕ × ℕ)))
    (bitDecode_bitEncode (0, 0)) rfl]
  decide

/-- `polyRangeKeyCheck` is polynomial-time on polynomial-time arguments. -/
example {N V : List Bool → List Bool} (hN : IsPolyTime N) (hV : IsPolyTime V) :
    IsPolyTime fun s => rangeKeyCheck (N s) (V s) (delimit (N s)) :=
  polyRangeKeyCheck hN hV (hN.comp polyDelimit)

end CSLibExtTest.Computability.Complexity.PolynomialEncoding.FrameRange
