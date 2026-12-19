# Chern character and integral generators on even spheres

For a finite CW complex $X$, the Chern character is a natural ring map

$$
\operatorname{ch}:K^0(X)\longrightarrow
\bigoplus_{i\ge 0}H^{2i}(X;\mathbb Q)
$$

from complex topological $K$-theory to even singular cohomology with cup
product. On the class of a complex line bundle $L$ it takes the value
$\exp(c_1(L))=\sum_{i\ge 0}c_1(L)^i/i!$, using the ordinary integral
first Chern class mapped to rational cohomology. Terms above the dimension
of $X$ vanish.

For every integer $m\ge 1$, the restriction to $\widetilde K^0(S^{2m})$
is an isomorphism onto the image of $H^{2m}(S^{2m};\mathbb Z)$ in
$H^{2m}(S^{2m};\mathbb Q)$. In particular, a generator of the reduced
$K$-group maps to an integral generator, not just to a rational basis vector.

## Expansion

Construct the character on bundles by summing the exponentials of the
first Chern classes after splitting into lines. Express each homogeneous
part using Chern classes on the base, and check addition and multiplication
before passing to virtual bundles. Normalize first on $S^2$ and then use
external products and periodicity.

## Depends on

- [Complex topological K-theory in degree zero](../complex-k-theory.md)
- [Chern classes in a complex oriented theory](../../complex-oriented-cohomology/chern-classes.md)
- [Singular cohomology with coefficients](../../homology-cohomology/singular-cohomology-coefficients.md)
- [The cup product](../../homology-cohomology/cup-product.md)

## Proof depends on

- [Projective bundle theorem and splitting principle](../../complex-oriented-cohomology/projective-bundle-theorem.md)
- [Classifying complex vector bundles](../../complex-oriented-cohomology/complex-vector-bundle-classification.md)
- [Cohomology ring of finite complex projective space](../../homology-cohomology/projective-space-cohomology.md)
- [Complex Bott periodicity](../bott-periodicity.md)

## Sources

- J. P. May, [*A Concise Course in Algebraic Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), University of Chicago Press, 1999, author's revised PDF, Chapter 24, §3, p. 209 (splitting principle), and §4, pp. 211–212 (exponential construction and the two lemmas on the ring map and its image on spheres).
