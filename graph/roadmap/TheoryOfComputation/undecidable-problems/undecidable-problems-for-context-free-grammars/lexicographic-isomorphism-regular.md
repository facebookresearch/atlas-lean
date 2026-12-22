# Isomorphism of regular lexicographic orders is decidable

For each encoded context-free grammar $G$ over $\{0,1\}$, order the language $L(G)$ generated
from the start nonterminal lexicographically, with $0 < 1$. A grammar is *right-linear* if every
symbol except possibly the last on the right-hand side of each production is a terminal.

Represent regular languages by right-linear grammars. There is a multi-stack Turing machine
that halts on every input and, for every pair of right-linear grammars $G,G'$, correctly
decides whether $L(G)$ and $L(G')$ are order-isomorphic.
The machine's answers on other pairs are unrestricted.

## Sources

- Source: [Z. Ésik, *An undecidable property of context-free linear orders* (arXiv:1004.1736v1, Section 1, p. 2, recalling the result of Thomas without proof)][esik2011undecidable] (not read; unverified). *Information Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018.
- Source: [W. Thomas, *On frontiers of regular trees* (corollary on p. 379, on isomorphism of frontier words of regular trees)][thomas1986frontiers] (not read; unverified). *RAIRO Theoretical Informatics and Applications* 20(4), 1986, pp. 371–381.

[esik2011undecidable]: https://arxiv.org/abs/1004.1736v1
[thomas1986frontiers]: https://www.numdam.org/item/ITA_1986__20_4_371_0/
