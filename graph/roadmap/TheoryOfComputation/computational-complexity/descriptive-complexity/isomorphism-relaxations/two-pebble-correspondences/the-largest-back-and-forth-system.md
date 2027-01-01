# The largest back-and-forth system is a union of matched blocks

Let $G=(V,E_G)$ and $H=(W,E_H)$ be finite nonempty simple undirected graphs, and let $R_{\max}$ be the union of all relations $R\subseteq V\times W$ with the conditions (F) and (B) of the page on [back-and-forth systems](back-and-forth-systems-for-the-plain-two-pebble-game.md).

1. $R_{\max}$ has (F) and (B), and it contains every relation with (F) and (B).
2. If $(a,b)$, $(a_1,b)$ and $(a_1,b_1)$ are in $R_{\max}$, then $(a,b_1)\in R_{\max}$.
3. Let $(C_i)_{i\in I}$ be the connected components of the bipartite graph on $V\sqcup W$ with the edges $R_{\max}$ that have at least one edge, and put $D_i=C_i\cap V$ and $D_i'=C_i\cap W$. Then $R_{\max}=\bigcup_{i\in I}D_i\times D_i'$.
4. If some relation has (T), (F) and (B), then $R_{\max}$ has (T), and its indicator matrix is a simultaneous [good Boolean solution](../good-solutions.md) of $AX=XB$ and $A^cX=XB^c$, with the row partition $(D_i)_{i\in I}$ and the column partition $(D_i')_{i\in I}$.

## Depends on

- [Back-and-forth systems for the plain two-pebble game on graphs](back-and-forth-systems-for-the-plain-two-pebble-game.md)
- [Good solutions of a compatibility equation](../good-solutions.md)

## Proof depends on

- [Boolean solutions of B-ISO are the indicator matrices of back-and-forth systems](boolean-solutions-and-back-and-forth-systems.md), for item 4

## Expansion

- Source check: compare with the passage to a good solution in the source below.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3), *Journal of Symbolic Logic* 80(3) (2015), 797–844; locators in arXiv:1204.1990v3: §4.3, Definition 4.7 and Lemma 4.8, pp. 18–19, for good solutions, as background. The statement in this form and its proof are derived here.
