# Perfect tilings and optimal packings

For the question in TOPP 73, let $\mathcal C_G(P,n)$ be the set of congruent packings of $n\ge 1$ pieces in a polygon $P$ under the motion rule $G$. For $A=(Q_1,\ldots,Q_n)\in\mathcal C_G(P,n)$, the **uncovered area** is

$$
U_P(A)=\operatorname{area}\!\left(P\setminus\bigcup_{i=1}^n Q_i\right).
$$

- $A$ is a **perfect tiling** if $\bigcup_{i=1}^n Q_i=P$: every point of the polygon belongs to a piece.
- $A$ is **optimal** if $U_P(A)\le U_P(B)$ for every $B\in\mathcal C_G(P,n)$. The competing packing $B$ can use a different common polygon from the one used in $A$.

An **optimal packing with gaps** satisfies the second condition with $U_P(A)>0$. Optimality requires attainment, not just a sequence of packings approaching an infimum.

## Depends on

- [Congruent packings in a polygon](congruent-packings-in-a-polygon.md): the two choices of $G$ give separate comparisons, one allowing reflections and one excluding them.
- [Planar area](../../packings-and-coverings/universal-planar-covers/lebesgue-s-universal-covering-problem/planar-area.md)

## Proof depends on

These criteria do not assert that either kind of packing exists for a given input.

## Sources

- R. Nandakumar, [*Congruent Partitions of Polygons*](https://topp.openproblem.net/p73), The Open Problems Project, problem 73 (2009, revised 2011), Statement (perfect coverage and the objective) and Partial and Related Results, items 2–4.
- R. Nandakumar, [*‘Congruent Partitions’ of Polygons – a Short Introduction*](https://arxiv.org/abs/1002.0122v3), arXiv:1002.0122v3 (2010), §1, p. 1 (optimal and perfect partitions), and §2, items 5 and 7 (approximation and exact coverage questions).
- E. D. Demaine and S. Langerman, [*Tiling with Three Polygons Is Undecidable*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2025.39), SoCG 2025, §1, p. 39:1, for the convention that a tiling covers its target without overlap. Their target there is the whole plane, not $P$.
