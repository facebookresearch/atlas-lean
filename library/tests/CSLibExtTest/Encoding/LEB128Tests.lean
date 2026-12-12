/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Encoding.LEB128

/-!
# Unsigned LEB128 test vectors

The tests compute the encoded bytes, decoded value, and consumed byte count. They also
exercise malformed input, a byte limit, and overlong encodings.
-/

open Cslib.Encoding.LEB128

example : encode 0 = [0] := by decide +kernel
example : encode 127 = [127] := by decide +kernel
example : encode 128 = [128, 1] := by decide +kernel
example : encode 16383 = [255, 127] := by decide +kernel
example : encode 16384 = [128, 128, 1] := by decide +kernel

example : readUlebAll [0] = some (0, 1) := by decide +kernel
example : readUlebAll [127] = some (127, 1) := by decide +kernel
example : readUlebAll [128, 1] = some (128, 2) := by decide +kernel
example : readUlebAll [255, 127] = some (16383, 2) := by decide +kernel
example : readUlebAll [128, 128, 1] = some (16384, 3) := by decide +kernel

-- The first value outside the UInt64 range needs ten bytes.
example : encode (2 ^ 64) = [128, 128, 128, 128, 128, 128, 128, 128, 128, 2] := by
  decide +kernel

example : readUlebAll [128, 128, 128, 128, 128, 128, 128, 128, 128, 2] =
    some (2 ^ 64, 10) := by decide +kernel

-- The Apache Thrift compact protocol specification's varint example.
example : encode 50399 = [0xDF, 0x89, 0x03] := rfl
example : readUleb 3 [0xDF, 0x89, 0x03] = some (50399, 3) := by decide +kernel

example : encode 624485 = [229, 142, 38] := by decide +kernel
example : readUleb 4 (encode 624485 ++ [255]) = some (624485, 3) := by decide +kernel

example : readUleb 3 [] = none := by decide +kernel
example : readUlebAll [] = none := by decide +kernel
example : readUleb 3 [255, 128] = none := by decide +kernel
example : readUleb 0 [0] = none := by decide +kernel
example : readUleb 1 [128, 1] = none := by decide +kernel
example : readUleb 2 [128, 1, 255] = some (128, 2) := by decide +kernel
example : readUlebAll [128, 1, 255] = some (128, 2) := by decide +kernel

-- An overlong code can decode to the same value as the shortest code.
example : readUlebAll [128, 0] = some (0, 2) := by decide +kernel
example : readUlebAll [129, 0, 255] = some (1, 2) := by decide +kernel

example : maxBytesForWidth 0 = 0 := by decide +kernel
example : maxBytesForWidth 7 = 1 := by decide +kernel
example : maxBytesForWidth 8 = 2 := by decide +kernel
example : maxBytesForWidth 64 = 10 := by decide +kernel
