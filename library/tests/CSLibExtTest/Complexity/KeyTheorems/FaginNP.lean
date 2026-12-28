/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Decode

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.NP

open MetaMathlibExt.Complexity.KeyTheorems.Fagin MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP
open MetaMathlibExt.BitstringEncoding

-- `∃ x₀ ∃ x₁ (R₁(x₀, x₁, x₀) ∧ ¬ x₀ = x₁)`: depth two, arity three.
example : qdepth (.exists (.exists (.and (.rel 1 [0, 1, 0]) (.not (.eq 0 1))))) = 2 := rfl
example : maxArity (.exists (.exists (.and (.rel 1 [0, 1, 0]) (.not (.eq 0 1))))) = 3 := rfl

-- Horner's rule in base 3: digits `2, 1` after the leading `1` give `1 * 9 + 2 * 3 + 1`.
example : horner 3 1 [2, 1] = 16 := rfl

-- Different relation entries of length at most 2 land at different table positions.
example : tablePos 2 2 0 [1] = 5 := rfl
example : tablePos 2 2 1 [1] = 17 := rfl
example : tablePos 2 2 0 [1, 0] ≠ tablePos 2 2 0 [0, 1] := by decide

-- The unary prefix of a certificate, and a certificate with no terminating zero.
example : unaryPrefix [true, true, false, true] = some (2, [true]) := rfl
example : unaryPrefix [true, true] = none := rfl

-- The block of `5` (binary `101`, least significant bit first) decodes to `5`, not to `4`.
example : readNat (delimit [true, false, true] ++ [true]) 5 = some [true] := rfl
example : readNat (delimit [true, false, true] ++ [true]) 4 = none := rfl
-- Mathlib's decoder is total: the non-canonical payload `[false]` decodes to `2`.
example : Computability.decodeNat [false] = 2 := rfl
example : readNat (delimit [false]) 2 = some [] := rfl
-- The empty payload is `0`; a block without its terminator is rejected.
example : readNat [false] 0 = some [] := rfl
example : readNat [true, true] 1 = none := rfl

-- Edge tables: each bit `b` is the block `[true, b, false]`; any other shape is rejected.
example : readBits [true, true, false, true, false, false] = some [true, false] := rfl
example : readBits [false] = none := rfl
example : readBits [true, true, true, false, false] = none := rfl

-- The canonical encoding of the one-vertex graph with a loop decodes through these checks.
example : (bitDecode (bitEncode ((1, [true]) : ℕ × List Bool)) : Option (ℕ × List Bool)) =
    some (1, [true]) := by simp

example : readNat (bitEncode ((1, [true]) : ℕ × List Bool)) 1 = some [true, true, false] := rfl

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.NP
