/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanPrefixFree
public import MathlibExt.InformationTheory.McMillanReduction

/-!
# Huffman coding against uniquely decodable codes

Prefix-freeness is stronger than a code needs to be in order to be read back. The theorems
here drop it: the tree returned by `huffman` still costs no more than a binary competitor
that is merely injective and uniquely decodable on the input's symbols, where unique
decodability means that two finite lists of its codewords with the same concatenation are
equal. Codewords of symbols outside the input remain unconstrained, as they are in
`HuffmanPrefixFree`, and the cost of the competitor is the sum of
`weight * (code symbol).length` over the input.

The proof adds no coding argument of its own. McMillan's reduction replaces the competitor
by a prefix-free code with exactly the same length at every input symbol, so the competitor's
cost does not change and the prefix-free optimality theorems apply. Unique decodability also
rules out the empty codeword, which is why the `encodedLength` version needs no separate
nonemptiness hypothesis: the one-symbol exception for prefix-free codes cannot arise here.

Injectivity on the input's symbols is essential and is not a consequence of unique
decodability of the range, since two symbols may share a codeword without creating an
ambiguous concatenation of distinct codewords.

## Main results

* `huffman_optimal_uniquelyDecodable`: the weighted path length of the tree returned by
  `huffman` is at most the cost of every injective uniquely decodable code on the input's
  symbols.
* `huffman_encodedLength_optimal_uniquelyDecodable`: the same bound for
  `HuffmanTree.encodedLength`, with no nonemptiness hypothesis.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

set_option autoImplicit false

universe u

open MathlibExt.InformationTheory.KraftMcMillan

/-- A competitor that is injective and uniquely decodable on the input's symbols can be
replaced by a code on all symbols which is prefix-free on the input's symbols, has the same
length at every input symbol, and gives every input symbol a nonempty codeword. The last
property comes from unique decodability, which excludes the empty codeword, together with
the equality of lengths. -/
private theorem exists_prefixFree_sameLengths_on_input {α : Type u}
    {input : List (α × Nat)} {code : α → List Bool}
    (hinj : Function.Injective
      fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1)
    (hud : InformationTheory.IsUniquelyDecodable
      (Set.range fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1)) :
    ∃ code' : α → List Bool,
      MathlibExt.InformationTheory.IsPrefixFree
          (fun symbol : {a // a ∈ input.map Prod.fst} => code' symbol.1) ∧
        (∀ pair ∈ input, (code' pair.1).length = (code pair.1).length) ∧
        ∀ pair ∈ input, code' pair.1 ≠ [] := by
  classical
  obtain ⟨codeSub, hprefixFree, hlength⟩ :=
    exists_prefixFree_sameLengths_of_uniquelyDecodable_bool
      (fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1) hinj hud
  refine ⟨fun symbol =>
      if h : symbol ∈ input.map Prod.fst then codeSub ⟨symbol, h⟩ else [], ?_, ?_, ?_⟩
  · intro first second hne hprefix
    simp only [dite_eq_left first.2, dite_eq_left second.2] at hprefix
    exact hprefixFree hne hprefix
  · intro pair hpair
    have hmem : pair.1 ∈ input.map Prod.fst := List.mem_map_of_mem hpair
    simp only [dite_eq_left hmem]
    exact hlength ⟨pair.1, hmem⟩
  · intro pair hpair hnil
    have hmem : pair.1 ∈ input.map Prod.fst := List.mem_map_of_mem hpair
    have hlen : (codeSub ⟨pair.1, hmem⟩).length = (code pair.1).length :=
      hlength ⟨pair.1, hmem⟩
    simp only [dite_eq_left hmem] at hnil
    rw [hnil, List.length_nil] at hlen
    exact hud.epsilon_notMem
      ⟨⟨pair.1, hmem⟩, List.length_eq_zero_iff.mp hlen.symm⟩

/-- **Huffman codes are optimal among uniquely decodable codes.** Suppose the Huffman
construction returns the tree `tree` for a list `input` of symbol–weight pairs with natural
weights, and let `code` assign a finite binary word to every symbol. If `code` is injective
on the symbols occurring in `input` and the range of that restriction is uniquely
decodable, meaning that two finite lists of its codewords with the same concatenation are
equal, then the weighted path length of `tree` is at most the cost of `code` on `input`,
namely the sum over the pairs in `input` of the weight times the length of the symbol's
codeword.

The competitor need not be prefix-free, its codewords outside `input` are unconstrained,
and no weight need be positive. -/
theorem huffman_optimal_uniquelyDecodable {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α} {code : α → List Bool}
    (hresult : huffman input = some tree)
    (hinj : Function.Injective
      fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1)
    (hud : InformationTheory.IsUniquelyDecodable
      (Set.range fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1)) :
    tree.weightedPathLength ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum := by
  obtain ⟨code', hprefixFree, hlength, -⟩ :=
    exists_prefixFree_sameLengths_on_input hinj hud
  calc tree.weightedPathLength
      ≤ (input.map fun pair => pair.2 * (code' pair.1).length).sum :=
        huffman_optimal_prefixFree hresult hprefixFree
    _ = (input.map fun pair => pair.2 * (code pair.1).length).sum := by
        congr 1
        exact List.map_congr_left fun pair hpair => by rw [hlength pair hpair]

/-- **Huffman's encoded length is optimal among uniquely decodable codes.** Suppose the
Huffman construction returns the tree `tree` for a list `input` of symbol–weight pairs with
natural weights, and let `code` assign a finite binary word to every symbol. If `code` is
injective on the symbols occurring in `input` and the range of that restriction is uniquely
decodable, meaning that two finite lists of its codewords with the same concatenation are
equal, then `tree.encodedLength` is at most the cost of `code` on `input`, namely the sum
over the pairs in `input` of the weight times the length of the symbol's codeword.

Unlike the prefix-free version, this needs no nonemptiness hypothesis, because a uniquely
decodable code never contains the empty codeword. The competitor need not be prefix-free,
its codewords outside `input` are unconstrained, and no weight need be positive.
`HuffmanTree.encodedLength_eq_sum_codeLengths` states when `encodedLength` is the encoder's
emitted cost. -/
theorem huffman_encodedLength_optimal_uniquelyDecodable {α : Type u} [DecidableEq α]
    {input : List (α × Nat)} {tree : HuffmanTree α} {code : α → List Bool}
    (hresult : huffman input = some tree)
    (hinj : Function.Injective
      fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1)
    (hud : InformationTheory.IsUniquelyDecodable
      (Set.range fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1)) :
    tree.encodedLength ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum := by
  obtain ⟨code', hprefixFree, hlength, hnonempty⟩ :=
    exists_prefixFree_sameLengths_on_input hinj hud
  calc tree.encodedLength
      ≤ (input.map fun pair => pair.2 * (code' pair.1).length).sum :=
        huffman_encodedLength_optimal_prefixFree hresult hprefixFree
          fun pair hpair _ => hnonempty pair hpair
    _ = (input.map fun pair => pair.2 * (code pair.1).length).sum := by
        congr 1
        exact List.map_congr_left fun pair hpair => by rw [hlength pair hpair]

end Cslib.Algorithms.Lean
