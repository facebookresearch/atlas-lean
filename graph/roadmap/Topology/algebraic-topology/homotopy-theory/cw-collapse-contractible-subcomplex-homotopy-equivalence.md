# For a CW pair $(X, A)$ with $A$ contractible, the quotient map $X \to X/A$ is a homotopy equivalence

Let $(X, A)$ be a CW pair, that is, $X$ is a CW complex and $A$ is a subcomplex of $X$. Suppose $A$ is a contractible space. Then the quotient map $q\colon X \to X/A$, which collapses $A$ to a point, is a homotopy equivalence.

## Proof sketch

Choose a contraction of $A$. CW pairs have the homotopy extension property, so the contraction extends to a homotopy $f_t\colon X \to X$ with $f_0 = \mathrm{id}_X$ and $f_t(A) \subseteq A$. Because $q \times \mathrm{id}_I$ is a quotient map, $f_t$ descends to a homotopy $\bar f_t$ of $X/A$ with $\bar f_t q = q f_t$ and $\bar f_0 = \mathrm{id}$. The map $f_1$ sends $A$ to a point, so by the universal property of the quotient topology it factors as $f_1 = g q$ for some $g\colon X/A \to X$. Then $q g = \bar f_1$. Hence $gq = f_1 \simeq \mathrm{id}_X$ and $qg = \bar f_1 \simeq \mathrm{id}_{X/A}$.

## Depends on

- [Contractible space](contractibility-and-local-contractibility/contractible-space.md)
- [Homotopy equivalence](mapping-cylinders/homotopy-equivalence.md)
- [Quotient $X/A$ of a CW complex $X$ by a subcomplex $A$: a CW complex whose cells are the cells of $X - A$ together with one $0$-cell, the image of $A$](cw-quotient-by-subcomplex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](cw-subcomplex.md)

## Proof depends on

- [Homotopy of continuous maps](homotopy.md)
- [Prod Map left](../../not-yet-classified/quotient-product/prod-map-left.md)
- [A CW subcomplex is a cofibration](cw-pair-cofibration.md)
- [Factoring continuous maps through a quotient map](../../topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-factorisation.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
