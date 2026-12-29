/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.HuffmanCombinators

/-! A Huffman tree through the prefix-free combinators: messages, pairs and the edge cases
of a lone leaf and a repeated symbol. -/

namespace Cslib.Algorithms.Lean.HuffmanCombinatorsTests

open Cslib.Encoding.PrefixFree

/-- `0` gets one bit, while `1` and `2` get two each. -/
private def tree : HuffmanTree ℕ :=
  .fork (.leaf 0 5) (.fork (.leaf 1 2) (.leaf 2 1))

example : tree.code? 0 = some [false] := by decide
example : tree.code? 1 = some [true, false] := by decide
example : tree.code? 2 = some [true, true] := by decide
example : tree.code? 3 = none := by decide

example : IsEncoding tree.code? := tree.isEncoding_code?
example : bitCount (tree.code? 1) = 2 := by decide
example : bitCount (tree.code? 3) = ⊤ := tree.bitCount_code?_of_not_mem (by decide)

/-! ## Messages, with and without the length prefix -/

example : tree.encode? [0, 1, 2] = some [false, true, false, true, true] := by decide
example : encodeEach tree.code? [0, 1, 2] = tree.encode? [0, 1, 2] :=
  tree.encodeEach_code? _

-- The list code is the tree's encoding with `length + 1` unary bits in front, which is
-- what lets a message sit inside a larger code.
example :
    listCode tree.code? [0, 1, 2] =
      some [false, false, false, true, false, true, false, true, true] := by decide

example :
    bitCount (listCode tree.code? [0, 1, 2]) =
      4 + bitCount (tree.encode? [0, 1, 2]) := by decide

example : IsEncoding (listCode tree.code?) := tree.isEncoding_code?.listCode

-- A symbol the tree doesn't contain loses the message in both encodings.
example : tree.encode? [0, 3] = none := by decide
example : listCode tree.code? [0, 3] = none := by decide
example : bitCount (listCode tree.code? [0, 3]) = ⊤ := by decide

-- The empty message still costs the one bit that says the length is zero.
example : tree.encode? [] = some [] := by decide
example : listCode tree.code? [] = some [true] := by decide

/-! ## Mixing a tree with the standard codes -/

example : prod tree.code? expGolombCode (1, 0) = some [true, false, true] := by decide
example : IsEncoding (prod tree.code? expGolombCode) :=
  tree.isEncoding_code?.prod isEncoding_expGolombCode

example : IsEncoding (finsetCode tree.code?) := tree.isEncoding_code?.finsetCode
example : IsEncoding (listCode (prod tree.code? intCode)) :=
  (tree.isEncoding_code?.prod isEncoding_intCode).listCode

-- A symbol paired with a count, which is the shape a dictionary entry would need.
example :
    listCode (prod tree.code? expGolombCode) [(0, 5), (1, 2)] =
      some [false, false, true, false, false, false, true, true, false, true, false,
        false, true, true] := by decide

/-! ## A lone leaf and a repeated symbol -/

/-- One symbol, which the encoder still gives a bit to. -/
private def lone : HuffmanTree ℕ := .leaf 7 3

example : lone.code? 7 = some [false] := by decide
example : IsEncoding lone.code? := lone.isEncoding_code?
example : listCode lone.code? [7, 7] = some [false, false, true, false, false] := by decide
example : listCode lone.code? [7, 8] = none := by decide

/-- The lookup resolves `0` to its first leaf, so a repeated symbol needs no side
condition here even though the weighted-length formulas do. -/
private def repeated : HuffmanTree ℕ := .fork (.leaf 0 1) (.leaf 0 1)

example : repeated.code? 0 = some [false] := by decide
example : IsEncoding repeated.code? := repeated.isEncoding_code?
example : ¬ repeated.symbols.Nodup := by decide

end Cslib.Algorithms.Lean.HuffmanCombinatorsTests
