# Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular

Let $X$ and $Y$ be CW complexes with skeleta $X^n$ and $Y^n$, and let $f\colon X \to Y$ be a continuous map. Let $A \subseteq X$ be a subcomplex, possibly empty, such that $f|_A$ is cellular, meaning $f(A \cap X^n) \subseteq Y^n$ for every $n \ge 0$. Then $f$ is homotopic relative to $A$ to a cellular map $g\colon X \to Y$, so that $g(X^n) \subseteq Y^n$ for every $n \ge 0$. In particular, taking $A = \emptyset$, every continuous map between CW complexes is homotopic to a cellular map.

## Proof sketch

Induct on $n$: suppose $f$ is already cellular on $A \cup X^{n-1}$. For an $n$-cell $e$ of $X$ not in $A$, the set $f(\bar e)$ is compact, so it meets only finitely many cells of $Y$. Apply the missing-a-point lemma to those cells of dimension $> n$, highest first, and push radially off the missed points; this gives homotopies rel $X^{n-1}$ of $f|_{\bar e}$ into $Y^n$. By the axiom of choice, choose one such homotopy for every such $e$ simultaneously. These glue, since continuity is checked on closed cells, to a homotopy on $A \cup X^n$ rel $A \cup X^{n-1}$. The homotopy extension property for CW pairs extends it over $X$. Run stage $n$ during $[1 - 2^{-n}, 1 - 2^{-n-1}]$. The result is continuous because $X \times I$ is a CW complex and each $X^n \times I$ sees finitely many stages.

## Expansion

Two proof prerequisites remain to be linked:

- Every compact subset of a CW complex meets only finitely many cells, and hence lies in a finite subcomplex.
- Missing-a-point lemma: if $Y$ is obtained from a space $Z$ by attaching a cell $e^k$, every continuous map $f\colon I^n \to Y$ with $n < k$ is homotopic rel $f^{-1}(Z)$ to a map whose image misses a point of $e^k$.

## Depends on

- [CW complexes](cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](cw-subcomplex.md)
- [Continuous maps](../../topological-spaces/continuous-map.md)
- [Cellular maps between CW complexes](cellular-map.md)
- [Homotopy relative to a subset](higher-homotopy-groups/homotopy-relative-subset.md)
- [Maps homotopic relative to a subspace](homotopy-relative-to-a-subspace.md)

## Proof depends on

- [A CW subcomplex is a cofibration](cw-pair-cofibration.md)
- [The continuous image of a compact space is compact](../../compactness/compact-image.md)
- [Axiom of choice for indexed families of sets](../../../SetTheory/sets-functions-relations/axiom-of-choice/choice-for-indexed-families.md)
- [Weak topology: the characteristic disks present the CW complex as a quotient](../../not-yet-classified/circle-product/is-quotient-map-sigma-closed-ball.md)
- [Products of CW complexes](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/products-of-cw-complexes.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=85), University of Chicago Press, 1999, author's revised PDF, Chapter 10, §4, corollary, p. 77 (the case $A=\emptyset$).
