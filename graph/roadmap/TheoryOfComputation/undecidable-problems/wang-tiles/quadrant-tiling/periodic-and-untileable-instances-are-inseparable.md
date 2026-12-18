# Quadrant tiling instances with a periodic solution and those with no solution are recursively inseparable

Let $\mathrm{Per} \subseteq \mathbb N$ be the set of codes of the [quadrant tiling instances](quadrant-tiling-problem.md) that admit a [periodic tiling](periodic-quadrant-tiling.md) of $\mathbb N \times \mathbb N$, and $\mathrm{None} \subseteq \mathbb N$ the set of codes of the instances that have no solution. Then $\mathrm{Per}$ and $\mathrm{None}$ are [recursively inseparable](../../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md): they are disjoint, and no set $R \subseteq \mathbb N$ with $\mathrm{Per} \subseteq R$ and $R \cap \mathrm{None} = \varnothing$ is [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) (Berger; Gurevich and Koryakov).

The page assumes that tile types are natural numbers, so that an instance is a triple $(T, H, V)$ with $T$ a finite set of natural numbers and $H, V \subseteq T \times T$, and that instances are coded by natural numbers through a coding computable in both directions: the code of an instance is computable from the instance, and from a number one can compute whether it codes an instance and, if it does, the instance.

## Remarks

Börger, Grädel and Gurevich state, as Theorem 3.1.7 credited to Berger and to Gurevich and Koryakov, that the domino systems admitting no tiling of $\mathbb N \times \mathbb N$ and those admitting a periodic one form recursively inseparable sets (p. 90). Kazakov states the same for domino systems (§3.4, p. 77). Pratt-Hartmann and Tendera state it for tiling systems as their Proposition 24: no decidable set separates the systems with a periodic tiling of $\mathbb N^2$ from those with no tiling of $\mathbb N^2$ at all. For a full account they send the reader to the book of Börger, Grädel and Gurevich (p. 90 and Appendix A). In their Section 4 a tiling of $\mathbb N^2$ for $(C, H, V)$ is a map $f : \mathbb N^2 \to C$ with $(f(X, Y), f(X + 1, Y)) \in H$ and $(f(X, Y), f(X, Y + 1)) \in V$ for all $X, Y \in \mathbb N$, and it is periodic when some $m$ and $n$ satisfy $f(X + m, Y) = f(X, Y + n) = f(X, Y)$ for all $X$ and $Y$. Their definition does not require $m$ and $n$ to be positive; the page takes positive periods, as Börger, Grädel and Gurevich do. None of the sources fixes a supply of tile types or a coding of instances; the page adds both.

The source's claims beyond the statement above. Börger, Grädel and Gurevich state the same inseparability for tilings of $\mathbb Z \times \mathbb Z$ (Theorem 3.1.7, p. 90).

## Depends on

- [The quadrant tiling problem](quadrant-tiling-problem.md)
- [Periodic tilings of the quadrant](periodic-quadrant-tiling.md)
- [Recursively Inseparable](../../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Map](../../../../Logic/model-theory/undecidable-theories/map.md)

## Expansion

Börger, Grädel and Gurevich refer for a proof to their Appendix A, by C. Allauzen and B. Durand (p. 90). Its Section A.5 (pp. 419–420) proves the inseparability for tile sets on the plane: from a Turing machine with two halting states it builds, on the construction of Sections A.3 and A.4 (Robinson's aperiodic tile set), a tile set that tiles the plane periodically if the machine halts in state 1 and admits no tiling of the plane if it halts in state 2, and it appeals to the recursive inseparability of these two halting sets (Chapter 2). Its last step passes from that inseparability, for sets of machine indices, to the tile sets through the map from the index $x$ of a machine to its tile set $\tau_x$, which the book states is computable (Section A.1, p. 407, and p. 90). With the coding of this page, that step is the transfer of inseparability along a computable map, listed above as the page's proof dependency, applied to a map from indices to codes of instances: it needs the map to be computable and to send the first halting set into $\mathrm{Per}$ and the second into $\mathrm{None}$, and these two sets to be disjoint. A complete expansion links pages for that construction and for the inseparability of the two halting sets, for the passage between tile sets with colored edges and domino systems (p. 89, after Definition 3.1.2), and for the passage from the plane to $\mathbb N \times \mathbb N$: Proposition 3.1.3 (p. 89) gives it for tilings, and the source gives no argument for periodic tilings.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2); read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf): Section 3.1.1, Definition 3.1.2, Proposition 3.1.3, Definition 3.1.5 and Theorem 3.1.7 (pp. 89–90), and Appendix A, Sections A.1 and A.5 (pp. 407–408 and 419–420).
- Y. Kazakov, *Saturation-based decision procedures for extensions of the guarded fragment*, doctoral thesis, Universität des Saarlandes, 2006; read in the [author's copy](https://www.cs.ox.ac.uk/people/yevgeny.kazakov/publications/theses/Kazakov06Phd.pdf): Section 3.4 (pp. 76–77).
- I. Pratt-Hartmann and L. Tendera, "The fluted fragment with transitive relations", *Annals of Pure and Applied Logic* 173(1), 2022, article 103042, doi:[10.1016/j.apal.2021.103042](https://doi.org/10.1016/j.apal.2021.103042); read in the publisher's open-access full text, which has no page numbers and whose numbering is used: the opening of Section 4 (the definitions of tilings and Proposition 24), which [arXiv:2006.11169v1](https://arxiv.org/abs/2006.11169v1) numbers Proposition 23 (p. 28).
