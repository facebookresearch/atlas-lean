# Density stays undecidable on prefix grammars

Let $G$ range over encoded context-free grammars over $\{0,1\}$. Order the language $L(G)$
generated from the start nonterminal lexicographically, with $0 < 1$.

No multi-stack Turing machine halts on every input and correctly decides, for every
[prefix grammar](being-a-prefix-grammar.md) $G$, whether $L(G)$ is [dense](lexicographic-density.md): it must contain at least two words,
with a third word of $L(G)$ strictly between any two distinct words of $L(G)$.
The machine's answers on grammars that are not prefix grammars are unrestricted.

## Sources

- Source: [Z. Ésik, *An undecidable property of context-free linear orders* (arXiv:1004.1736v1, Theorem 3.3)][esik2011undecidable] (not read; unverified). *Information Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018.

[esik2011undecidable]: https://arxiv.org/abs/1004.1736v1
