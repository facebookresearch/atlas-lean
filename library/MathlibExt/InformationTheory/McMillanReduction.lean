/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.KraftMcMillan

/-!
# McMillan's reduction to prefix-free codes

A uniquely decodable code need not be prefix-free, but unique decodability already forces
its lengths to satisfy Kraft's inequality. For a finite source alphabet, those lengths can
therefore be realized again by a prefix-free code, symbol by symbol and with no length
changed. The argument here joins Mathlib's Kraft–McMillan inequality for uniquely decodable
sets of words to `kraft_mcmillan_lengths`, which supplies the converse.

Injectivity matters in the indexed form proved here. Mathlib's inequality sums over the
set of codewords, so it counts a repeated codeword once; without injectivity, the sum over
source symbols can be larger and no prefix-free code with the same lengths need exist. The
main theorem is stated for a code alphabet with at least two letters, since the Kraft
converse is available in that generality, and a binary corollary records the case used by
Huffman coding.

B. McMillan, "Two inequalities implied by unique decipherability",
*IEEE Transactions on Information Theory* 2(4) (1956), 115–116,
DOI 10.1109/TIT.1956.1056818.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.InformationTheory.KraftMcMillan

/-- **Kraft's inequality for an indexed uniquely decodable code.** Let $\alpha$ and $\beta$
be finite types, with $D = |\beta| \ge 2$, and let $c$ assign to each symbol in $\alpha$ a
finite word over $\beta$. If $c$ is injective and the range of $c$ is uniquely decodable,
meaning that two finite lists of codewords with the same concatenation are equal, then
$\sum_{a \in \alpha} D^{-|c(a)|} \le 1$.

Injectivity is what lets the sum run over source symbols rather than over the set of
codewords. -/
theorem sum_one_div_card_pow_length_le_one_of_uniquelyDecodable
    {α β : Type*} [Fintype α] [Fintype β]
    (code : α → List β) (hq : 2 ≤ Fintype.card β)
    (hinj : Function.Injective code)
    (hud : InformationTheory.IsUniquelyDecodable (Set.range code)) :
    ∑ a : α, (1 : ℝ) / (Fintype.card β : ℝ) ^ (code a).length ≤ 1 := by
  classical
  have hne : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have hrange : Set.range code = ↑(Finset.image code Finset.univ) := by
    ext word
    simp
  have hud' : InformationTheory.IsUniquelyDecodable
      (↑(Finset.image code Finset.univ) : Set (List β)) := hrange ▸ hud
  have hkraft := hud'.finsetSum_one_div_card_pow_length_le_one
  rw [Finset.sum_image (Set.injOn_of_injective hinj)] at hkraft
  simpa [div_pow] using hkraft

/-- **McMillan's reduction.** Let $\alpha$ and $\beta$ be finite types, with
$|\beta| \ge 2$, and let $c$ assign to each symbol in $\alpha$ a finite word over $\beta$.
If $c$ is injective and the range of $c$ is uniquely decodable, meaning that two finite
lists of codewords with the same concatenation are equal, then there is a prefix-free code
$c' : \alpha \to \mathrm{List}\ \beta$ with $|c'(a)| = |c(a)|$ for every symbol $a$.

The new code has exactly the original length at each symbol, not merely the same multiset
of lengths or lengths that are no larger. -/
theorem exists_prefixFree_sameLengths_of_uniquelyDecodable
    {α β : Type*} [Finite α] [Fintype β]
    (code : α → List β) (hq : 2 ≤ Fintype.card β)
    (hinj : Function.Injective code)
    (hud : InformationTheory.IsUniquelyDecodable (Set.range code)) :
    ∃ code' : α → List β,
      IsPrefixFree code' ∧ ∀ a, (code' a).length = (code a).length := by
  let := Fintype.ofFinite α
  exact (kraft_mcmillan_lengths (fun a => (code a).length) hq).mpr
    (sum_one_div_card_pow_length_le_one_of_uniquelyDecodable code hq hinj hud)

/-- **McMillan's reduction for binary codes.** Let $\alpha$ be a finite type and let $c$
assign to each symbol in $\alpha$ a finite binary word. If $c$ is injective and the range
of $c$ is uniquely decodable, meaning that two finite lists of codewords with the same
concatenation are equal, then there is a prefix-free binary code $c'$ with
$|c'(a)| = |c(a)|$ for every symbol $a$. -/
theorem exists_prefixFree_sameLengths_of_uniquelyDecodable_bool
    {α : Type*} [Finite α]
    (code : α → List Bool)
    (hinj : Function.Injective code)
    (hud : InformationTheory.IsUniquelyDecodable (Set.range code)) :
    ∃ code' : α → List Bool,
      IsPrefixFree code' ∧ ∀ a, (code' a).length = (code a).length :=
  exists_prefixFree_sameLengths_of_uniquelyDecodable code (by decide) hinj hud

end MathlibExt.InformationTheory.KraftMcMillan
