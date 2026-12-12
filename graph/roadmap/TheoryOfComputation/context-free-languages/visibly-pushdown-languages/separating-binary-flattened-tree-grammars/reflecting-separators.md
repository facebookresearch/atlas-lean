# Recovering a separator for the original grammars

Let $G_1,G_2$ be context-free grammars over the same finite alphabet $\Sigma$. Their rules are in Chomsky normal form, their languages are disjoint, and neither language contains a word of length zero or one. For $i=1,2$, let $G'_i$ be the [bracketed grammar with empty filler trees](bracketed-grammar.md) for $G_i$, using the same two new brackets. If a regular word language over the extended alphabet separates $L(G'_1)$ from $L(G'_2)$, then some regular word language over $\Sigma$ separates $L(G_1)$ from $L(G_2)$.

## Proof idea

Fix a separator $R$ for the bracketed languages. Kopczyński's common-padding lemma gives a single padding $T$ for both grammars: every $w\in L(G_i)$ has a representative in $L(G'_i)$ syntactically equivalent to $T(w)$ for $R$. Such words have the same membership in $R$. Hence $R$ separates the two padded images, and the fixed-padding lemma transfers separation back to the original words.

## Depends on

- [The bracketed grammar with empty filler trees](bracketed-grammar.md)
- [Regular separation of two word languages](regular-separation.md)

## Proof depends on

- [The common padding witness in the binary grammar reduction](padding-witness.md)
- [Fixed bracket padding preserves and reflects regular separability](fixed-padding.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579), especially Lemma 4.5 in the binary case (§5); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), Theorem 3.2 and the deduction from Lemmas 3.4 and 3.5.
- M. Bojańczyk, “It is Undecidable if Two Regular Tree Languages can be Separated by a Deterministic Tree-walking Automaton”, *Fundamenta Informaticae* 154 (2017), pp. 37–46, [doi:10.3233/FI-2017-1551](https://doi.org/10.3233/FI-2017-1551); [arXiv:1703.04997v2](https://arxiv.org/abs/1703.04997v2), §§1 and 3, especially Lemma 3.3: the same grammar transformation with a stronger class of tree separators and a different converse proof.
