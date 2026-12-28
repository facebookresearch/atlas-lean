/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.Huffman
public import CSLibExt.Encoding.PrefixFree.Collections

/-!
# Huffman trees as partial prefix-free codes

A Huffman tree's codeword lookup is already a partial code in the sense of
`CSLibExt.Encoding.PrefixFree.Basic`: leaf symbols get a codeword and every other symbol
gets none. This file says so, which puts the tree inside the combinators without a wrapper
type. A tree can encode the symbols of a message through `tree.isEncoding_code?.listCode`,
sit in a product next to a standard number code, or supply the values of a function on a
known list of inputs.

The bridge back to the tree's own encoder is exact. Element-by-element concatenation of
codewords is `HuffmanTree.encode?`, and the list code is that encoding with a unary length
prefix in front of it. The extra prefix is the price of treating a message as one value
among others in a larger code; the tree's decoder doesn't need it when the whole bit string
is the message. A lone leaf keeps the encoder's one-bit codeword, so no case here produces
the empty codeword for a symbol.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

open Cslib.Encoding.PrefixFree

variable {α : Type*} [DecidableEq α]

/-- **A symbol has a Huffman codeword exactly when it labels a leaf.** This is the
`code?` counterpart of `HuffmanTree.pathCode?_eq_none_iff`, differing only at a single
leaf, where the codeword is one bit rather than empty. -/
theorem HuffmanTree.code?_eq_none_iff {tree : HuffmanTree α} {symbol : α} :
    tree.code? symbol = none ↔ symbol ∉ tree.symbols := by
  cases tree with
  | leaf value weight =>
      by_cases h : symbol = value <;>
        simp [HuffmanTree.code?, HuffmanTree.symbols, HuffmanTree.weightedLeaves, h]
  | fork left right =>
      change (HuffmanTree.fork left right).pathCode? symbol = none ↔ _
      exact HuffmanTree.pathCode?_eq_none_iff

/-- **A Huffman tree is a partial prefix-free code.** Its codeword lookup gives leaf
symbols their codewords, which `HuffmanTree.prefixFree` separates, and gives every other
symbol none. Repeated leaf symbols need no side condition, since the lookup resolves a
symbol to its first leaf. -/
theorem HuffmanTree.isEncoding_code? (tree : HuffmanTree α) : IsEncoding tree.code? := by
  intro x y w v hx hy hp
  have hxmem : x ∈ tree.symbols := by
    by_contra h
    rw [HuffmanTree.code?_eq_none_iff.mpr h] at hx
    cases hx
  have hymem : y ∈ tree.symbols := by
    by_contra h
    rw [HuffmanTree.code?_eq_none_iff.mpr h] at hy
    cases hy
  have hw : tree.codeOfLeaf ⟨x, hxmem⟩ = w :=
    Option.some.inj ((tree.code?_codeOfLeaf _).symm.trans hx)
  have hv : tree.codeOfLeaf ⟨y, hymem⟩ = v :=
    Option.some.inj ((tree.code?_codeOfLeaf _).symm.trans hy)
  have hxy : (⟨x, hxmem⟩ : tree.LeafSymbol) = ⟨y, hymem⟩ :=
    tree.prefixFree.eq_of_isPrefix (hw.symm ▸ hv.symm ▸ hp)
  exact congrArg Subtype.val hxy

/-- **The bit count of a leaf symbol is its codeword length.** -/
theorem HuffmanTree.bitCount_code?_of_mem (tree : HuffmanTree α) {symbol : α}
    (h : symbol ∈ tree.symbols) :
    bitCount (tree.code? symbol) = (tree.codeOfLeaf ⟨symbol, h⟩).length := by
  rw [tree.code?_codeOfLeaf ⟨symbol, h⟩]
  rfl

/-- **A symbol that labels no leaf costs infinitely many bits**, in the `ℕ∞` count that
the combinators use for a missing codeword. -/
theorem HuffmanTree.bitCount_code?_of_not_mem (tree : HuffmanTree α) {symbol : α}
    (h : symbol ∉ tree.symbols) : bitCount (tree.code? symbol) = ⊤ := by
  rw [HuffmanTree.code?_eq_none_iff.mpr h]
  rfl

/-- **Element-by-element concatenation is the tree's own message encoder.** -/
theorem HuffmanTree.encodeEach_code? (tree : HuffmanTree α) (message : List α) :
    encodeEach tree.code? message = tree.encode? message := by
  induction message with
  | nil => rfl
  | cons symbol message ih =>
      simp only [encodeEach, HuffmanTree.encode?, ih]
      cases tree.code? symbol <;> cases tree.encode? message <;> rfl

/-- **The list code adds a unary length prefix to Huffman encoding.** Encoding a message
through the combinators therefore costs `message.length + 1` bits more than the tree's own
encoder when every symbol labels a leaf, and it stays missing when some symbol doesn't. -/
theorem HuffmanTree.listCode_code? (tree : HuffmanTree α) (message : List α) :
    listCode tree.code? message =
      Option.map₂ (· ++ ·) (unaryNatCode message.length) (tree.encode? message) := by
  simp [listCode, dependentProd_apply, fixedListCode_apply, tree.encodeEach_code?]

end Cslib.Algorithms.Lean
