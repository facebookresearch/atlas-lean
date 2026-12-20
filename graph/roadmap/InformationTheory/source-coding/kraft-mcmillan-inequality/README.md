# Kraft–McMillan inequality

Let $S$ be a finite set of words over a nonempty finite alphabet of size $q$. If no two distinct finite sequences of codewords concatenate to the same word, then $\sum_{w\in S}q^{-\ell(w)}≤1$, where $\ell(w)$ is word length.

## Idea

If too many codewords were short, strings of many codewords would eventually outnumber the available output words of their possible lengths. Unique decoding rules out the necessary collision.

## Statements

- [A length constraint for uniquely decodable codes](a-length-constraint-for-uniquely-decodable-codes.md) (`InformationTheory.IsUniquelyDecodable.finsetSum_one_div_card_pow_length_le_one`)

## In Mathlib

- [The corresponding bound for a prefix-free code (`InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Coding/Kraft.lean#L43 "InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one").
- [The injectivity of concatenation required in the length bound (`InformationTheory.IsUniquelyDecodable`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/Coding/UniquelyDecodable.lean#L39 "InformationTheory.IsUniquelyDecodable").
