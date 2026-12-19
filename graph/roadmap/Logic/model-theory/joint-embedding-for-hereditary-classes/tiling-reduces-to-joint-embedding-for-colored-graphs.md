# Tiling reduces to joint embedding for hereditary classes of colored graphs

From a tiling problem one can compute finitely many forbidden colored graphs whose hereditary class has the joint embedding property exactly when the tiling problem has a solution.

A *tiling problem* $\mathcal T$ consists of finitely many tile types and forbidden horizontal and vertical adjacencies between them; a solution tiles the quadrant $\mathbb N^2$ without forbidden adjacencies. A *colored graph* is a finite simple graph with finitely many unary predicates.

**Proposition (Braunfeld).** For every tiling problem $\mathcal T$ one can compute a finite set of colored graphs, using a fixed finite set of colors, such that the hereditary class $\mathcal G_{\mathcal T}$ of finite colored graphs with none of them as an induced subgraph has the [joint embedding property](joint-embedding-property.md) if and only if $\mathcal T$ has a solution.

## Depends on

- [Joint embedding property](joint-embedding-property.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

None.

## Proof sketch

One builds a colored graph $A^*$ representing a grid and a colored graph $B^*$ representing a supply of tiles, and chooses finitely many forbidden configurations such that a joint embedding of $A^*$ and $B^*$ encodes a tiling; conversely, if the tiling problem has a solution, the class admits a joint embedding procedure for all pairs. Thus the class $\mathcal G_{\mathcal T}$ built from a tiling problem $\mathcal T$ has the JEP iff $\mathcal T$ has a solution (Proposition 3.2).

## Sources

- S. Braunfeld, "The undecidability of joint embedding and joint homomorphism for hereditary graph classes", *Discrete Mathematics & Theoretical Computer Science* 21(2), Permutation Patterns 2018, 2019, paper 9, <https://doi.org/10.23638/DMTCS-21-2-9>; numbers from arXiv:1903.11932v4, <https://arxiv.org/abs/1903.11932v4>: Section 3 (the tiling problem, the canonical colored graphs $A^*$ and $B^*$, the constraints defining $\mathcal G_{\mathcal T}$) and Proposition 3.2 with its proof.
