# Conditional weighted spanning-tree law under contraction

Let $G$ be a finite connected network with positive conductances and let $F$ be an acyclic subset of its edges. Give $T_G$ the [weighted spanning-tree law](weighted-spanning-tree-law.md). Let $G/F$ be the [contracted network](contracted-network.md): vertices joined by paths in $F$ are identified, and every edge keeps its original identity and conductance. The quotient may have loops or parallel edges; a loop belongs to no tree. Give $T_{G/F}$ the weighted spanning-tree law of the quotient. Then

$$
\operatorname{Law}(T_G\mid F\subseteq T_G)=\operatorname{Law}(F\cup T_{G/F}),
$$

where both sides are laws of sets of original edge identities. The conditioning event has positive probability for acyclic $F$. If the contraction has one vertex, its spanning tree is empty. For $F=\varnothing$ the statement says that $T_G$ and $T_{G/\varnothing}$ have the same law.

## Depends on

- [Weighted spanning-tree law on a finite network](weighted-spanning-tree-law.md)
- [Contracted network along an edge set](contracted-network.md)

## Proof depends on

- [Spanning trees containing an edge and spanning trees of the contraction](spanning-trees-containing-an-edge-under-contraction.md)

## Sources

- I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), 1–65, [DOI](https://doi.org/10.1214/aop/1008956321), §4, Proposition 4.2, including the preceding paragraph defining the contracted network and preserving edge identities; authors' copy (version of 27 January 2009): <https://rdlyons.pages.iu.edu/pdf/usf.pdf>, p. 11. The positivity of the conditioning event, the one-vertex case and the case $F=\varnothing$ are derived here.
- R. Lyons and Y. Peres, [*Probability on Trees and Networks*](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf), Cambridge University Press, 2016, corrected online version of 8 November 2020, §4.2, p. 106, for the case of a single edge $F=\{e\}$, with $e$ deleted from the contraction.
