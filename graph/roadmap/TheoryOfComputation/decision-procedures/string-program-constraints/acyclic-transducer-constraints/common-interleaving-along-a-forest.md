# A common interleaving along a forest

Let $X$ be a finite set, let $G$ be a graph without cycles on $X$ with the set $E$ of edges, and let $\Sigma$ be an alphabet. For words over $X\times\Sigma$ use the restrictions $w|_Y$ and the words $w_x$ of the page on [automata on interleavings](atoms-as-automata-on-interleavings.md). For every $x\in X$ let a word $u_x\in\Sigma^*$ be given, and for every edge $e=\{x,y\}$ a word $w_e\in(e\times\Sigma)^*$ with

$$
(w_e)_x=u_x\qquad\text{and}\qquad(w_e)_y=u_y .
$$

Then there is a word $w\in(X\times\Sigma)^*$ with $w|_e=w_e$ for every $e\in E$ and $w_x=u_x$ for every $x\in X$.

So interleavings that are prescribed for the pairs along the edges of a forest come from one interleaving of all the words. For a triangle this can fail, already if every $u_x$ is a single letter.

## Depends on

- [String constraint atoms as finite automata on interleavings](atoms-as-automata-on-interleavings.md), for the notation

## Proof depends on

None. The proof removes a vertex of degree at most one, such as the end of a longest path, and uses induction.

## Expansion

Compare the statement with the alignment of tracks at a shared variable in the article cited below, Section 5.1.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, "String constraints with concatenation and transducers solved efficiently", Proceedings of the ACM on Programming Languages 2 (POPL), Article 4, 2018, doi:[10.1145/3158092](https://doi.org/10.1145/3158092); technical report arXiv:2010.15975v1, <https://arxiv.org/abs/2010.15975v1>, Section 5.1: background, for the alignment of two conjuncts on the one variable that they share.
- The statement and its proof are derived here.
