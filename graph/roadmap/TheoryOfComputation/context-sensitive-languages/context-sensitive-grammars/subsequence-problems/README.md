# Subsequence problems for context-sensitive grammars

A grammar describes an entire language by finitely many productions. A subsequence query may ask about one prescribed pattern or about *all* patterns of a prescribed length. Neither kind becomes decidable for context-sensitive grammars by asking about every generated word rather than some generated word. A fifth question lets the length vary: the witness word may change with the length.

## The five decision problems

- [Existential subsequence matching is undecidable](some-word-contains.md)
- [Universal subsequence matching is undecidable](every-word-contains.md)
- [Existence of a $k$-universal word is undecidable](some-word-universal.md)
- [Universality of every generated word at length $k$ is undecidable](every-word-universal.md)
- [Unbounded subsequence universality is undecidable](unbounded-universality.md)

## Words and grammar constructions

- [Subsequence universality of a word](universal-word.md)
- [Removing terminals from the left sides of a grammar](nonterminal-left-sides.md)
- [From a fenced input slice to a grammar](fenced-slice-grammar.md)
- [Emptiness of a context-sensitive grammar is undecidable](grammar-emptiness.md)

## The reductions from emptiness

The proof of Theorem 16 of Fazekas and coauthors uses four test languages. Write $L$ for the given language over $\Sigma=\{1,\ldots,\sigma\}$, where $\sigma\ge 1$. Let $A=12\cdots\sigma$ list the letters in order, let $0$ be fresh, and put $B=0A$. In the following list, juxtaposition denotes concatenation and $B^+$ denotes one or more copies of $B$.

- **Some or every word contains a pattern.** In $\{0\}\cup\sigma L$, some word contains the one-letter pattern $\sigma$ exactly when $L$ is nonempty. Every word contains $0$ exactly when $L$ is empty.
- **Some word is universal.** The language $AL$ contains a $1$-universal word over $\Sigma$ exactly when $L$ is nonempty.
- **Every word is universal.** Every word of $\{B\}\cup L$ is $1$-universal over $\Sigma\cup\{0\}$ exactly when $L$ is empty. The word $B$ contains every letter, whereas a word of $L$ cannot contain $0$.
- **Unbounded universality.** The language $\{B\}\cup B^+L$, over $\Sigma\cup\{0\}$, contains an $m$-universal word for every positive $m$ exactly when $L$ is nonempty. The repeated block supplies the successive letters of any length-$m$ pattern; the singleton branch alone cannot supply such words for all $m$.

The grammar convention excludes the empty word from $L$, not from the set of patterns. The contrast is with regular languages and with context-free languages given by grammars in [Chomsky normal form](../../../context-free-languages/grammars-and-pushdown-automata/chomsky-normal-form/is-chomsky-normal-form.md): for those classes the five questions are decidable.

## Sources

- S. Z. Fazekas, T. Koß, F. Manea, R. Mercaş and T. Specht, [“Subsequence Matching and Analysis Problems for Formal Languages”](https://doi.org/10.4230/LIPIcs.ISAAC.2024.28), *ISAAC 2024*, Problems 1–5, §2, Theorem 16 and its proof (p. 28:9); §§4–6 for the regular and context-free cases. The [preprint, arXiv:2410.07992v1](https://arxiv.org/abs/2410.07992v1), numbers the undecidability result Theorem 3.
- S. Z. Fazekas, T. Koß, H. P. Kretschmer, F. Manea, R. Mercaş and T. Specht, [“Subsequence Matching and Analysis Problems for Formal Languages”](https://doi.org/10.1051/ita/2026036), *RAIRO – Theoretical Informatics and Applications* 60 (2026), article 36 (journal version).
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation* (1979), Theorem 9.6 and the solutions to Exercises 9.10 and 9.13.
