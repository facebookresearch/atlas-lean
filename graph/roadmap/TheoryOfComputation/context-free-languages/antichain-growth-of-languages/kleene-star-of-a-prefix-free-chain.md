# The Kleene star of a prefix-free chain is a chain

Let $L$ be a language over a finite partially ordered alphabet. Suppose that $L$ is a chain in the induced lexicographic order, and that no word of $L$ is a proper prefix of another. Then $L^*$, the language of all finite concatenations of words in $L$ (including the empty word), is a chain in the same order.

## Depends on

- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Prefix-free code](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Proof depends on

- [Prefixing preserves and reflects lexicographic comparability](lexicographic-comparability-under-prefixing.md)
- [Appending suffixes to words when neither is a prefix of the other](lexicographic-comparability-under-concatenation.md)

## Sources

- David Mestel, [“Widths of Regular and Context-Free Languages”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49), FSTTCS 2019, LIPIcs 150, article 49, §5, Lemma 38, p. 49:11.
