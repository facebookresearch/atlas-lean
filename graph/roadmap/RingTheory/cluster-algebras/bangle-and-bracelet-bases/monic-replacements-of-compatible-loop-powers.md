# Monic replacements of compatible loop powers

Fix an unpunctured marked surface with nonempty boundary as in the definition of compatible curve collections. Index by its bangle collections $C$, writing $A_C$ for the multiset of arcs and $k_C(\zeta)$ for the multiplicity of each essential loop class $\zeta$.

Let $R$ be a nonzero commutative ring and $D$ a commutative $R$-algebra. Assign elements $u_\gamma,z_\zeta\in D$ to arcs and essential loops, respectively. For every $k\ge1$ and $\zeta$, let $P_{\zeta,k}\in R[X]$ be monic of degree $k$. Define two families in $D$ by

$$
B_C=\prod_{\gamma\in A_C}u_\gamma\prod_{\zeta} z_\zeta^{k_C(\zeta)},\qquad
T_C=\prod_{\gamma\in A_C}u_\gamma\prod_{\zeta} P_{\zeta,k_C(\zeta)}(z_\zeta),
$$

where arc occurrences are counted separately and both loop products use only the classes of positive multiplicity. Empty products are one.

Then $T_C-B_C$ is an $R$-linear combination of $B_{C'}$ obtained by deleting at least one loop copy from $C$, without changing the arcs. The families have the same $R$-span, and one is linearly independent over $R$ if and only if the other is. In particular either family lies in a given $R$-submodule of $D$ if and only if the other does.

## Depends on

- [Bangles, bracelets and compatible curve collections](compatible-curve-collections.md) gives the indexing by arc and loop multiplicities.
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md) over a ring.
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- A monic polynomial of degree $k$ is $X^k$ plus terms of degree less than $k$.

## Proof depends on

- Deleting loop copies from a noncrossing collection preserves compatibility.
- A finite product distributes over finite sums, and the total number of loop copies is a nonnegative integer.

## Expansion

Check the indexing conventions in the source. In a surface application the required monic polynomial identity for each bracelet is a separate input. Prove the reverse triangular expansion by induction on the total number of loop copies.

## Sources

- G. Musiker, R. Schiffler and L. Williams, *Bases for cluster algebras from surfaces*, DOI 10.1112/S0010437X12000450, for the surface setting.
