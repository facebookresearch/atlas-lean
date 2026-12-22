# Isomorphism with a right-linear grammar's lexicographic order is undecidable on prefix grammars

For each encoded context-free grammar $G$ over $\{0,1\}$, order the language $L(G)$ generated
from the start nonterminal lexicographically, with $0 < 1$. A grammar is *right-linear* if every
symbol except possibly the last on the right-hand side of each production is a terminal.

No multi-stack Turing machine that halts on every input can decide, for every pair of grammars
$G,G'$ such that $G$ and $G'$ are both [prefix grammars](being-a-prefix-grammar.md) and $G'$ is right-linear,
whether $L(G)$ and $L(G')$ are order-isomorphic.
The machine's answers on other pairs are unrestricted.

## Sources

- Source: [Z. Ésik, *An undecidable property of context-free linear orders* (arXiv:1004.1736v1, Theorem 3.4)][esik2011undecidable] (not read; unverified). *Information Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018.

[esik2011undecidable]: https://arxiv.org/abs/1004.1736v1
