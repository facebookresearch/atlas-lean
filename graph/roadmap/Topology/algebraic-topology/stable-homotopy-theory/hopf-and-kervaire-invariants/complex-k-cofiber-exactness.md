# Cofiber exactness in reduced complex K-theory

Let $A\subseteq X$ be a based subcomplex of a finite CW complex, with
inclusion $i$ and quotient map $q:X\to X/A$. Write $\widetilde K^0$ for
reduced complex vector-bundle $K$-theory, put
$\widetilde K^1(Y)=\widetilde K^0(\Sigma Y)$, and repeat these groups with
period two. Here $\Sigma$ is reduced suspension. These functors form a
reduced cohomology theory on finite based CW complexes: in particular, for
each integer $r$ the following sequence is exact, with the connecting maps
of the cofiber sequence:

$$
\widetilde K^{r-1}(A)\longrightarrow \widetilde K^r(X/A)
\xrightarrow{q^*}\widetilde K^r(X)\xrightarrow{i^*}\widetilde K^r(A)
\longrightarrow\widetilde K^{r+1}(X/A).
$$

## Expansion

Separate the classification of stable bundles by the infinite unitary
classifying space, with a discrete integer coordinate for rank, from the
representation of the two periodic functors by a spectrum. Identify the
suspension isomorphisms using Bott periodicity and the connecting maps
using the quotient of a CW pair.

## Depends on

- [Complex topological K-theory in degree zero](../complex-k-theory.md)
- [Reduced generalized cohomology theories](../generalized-cohomology.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Smash product of based spaces](../smash-product-of-based-spaces.md)

## Proof depends on

- [Classifying complex vector bundles](../../complex-oriented-cohomology/complex-vector-bundle-classification.md)
- [Complex Bott periodicity](../bott-periodicity.md)
- [The reduced cohomology theory of a spectrum](../spectrum-cohomology.md)
- [Cofibrations of CW pairs](../../homotopy-theory/cw-pair-cofibration.md)

## Sources

- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, author's revised PDF, Chapter 19, §1, pp. 145–146 (reduced exact sequence), Chapter 24, §§1–2, pp. 204–208 (representability and the two-periodic theory), and §6, pp. 215–216 (application to a cofiber).
