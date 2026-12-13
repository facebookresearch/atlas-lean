# The Kleene star of an antichain is a quasiantichain

Let $L$ be a language over a finite partially ordered alphabet. If every two distinct words of $L$ are incomparable in the lexicographic order, then $L^*$ is a quasiantichain: whenever two of its words are comparable, one is a prefix of the other. Here $L^*$ consists of all finite concatenations of words of $L$, including the empty concatenation.

## Depends on

- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Quasiantichains of words](quasiantichain-of-words.md)

## Proof depends on

- [Prefixing preserves and reflects lexicographic comparability](lexicographic-comparability-under-prefixing.md)
- [Appending suffixes to words when neither is a prefix of the other](lexicographic-comparability-under-concatenation.md)

## Sources

- David Mestel, [“Widths of Regular and Context-Free Languages”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49), FSTTCS 2019, LIPIcs 150, article 49, §2, Definition 2 and Lemma 6 (Kleene star), p. 49:2.
