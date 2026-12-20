# Projective bundle formula in complex oriented cohomology

The powers of the tautological first Chern class, starting with the unit, freely generate the cohomology of the bundle of lines over that of its base.

Let $V\to X$ be a rank $r\ge 1$ complex vector bundle over a finite CW complex. Let $E$ be a homotopy commutative ring spectrum with a chosen complex orientation, using the dual tautological line on $\mathbb{CP}^{\infty}$ as universal line. Write $p:\mathbb P(V)\to X$ for the projection and $x=c_1^E(L)$ for the class of the tautological subline $L\subseteq p^*V$.

The graded $E^*(X)$-module map with degree-$q$ component

$$
\bigoplus_{i=0}^{r-1}E^{q-2i}(X)\longrightarrow E^q(\mathbb P(V)),\qquad
(a_i)_i\longmapsto\sum_{i=0}^{r-1}p^*a_i\smile x^i
$$

is an isomorphism. Under this identification $p^*$ is the inclusion of the summand $i=0$, in particular injective. No connectedness assumption on $X$ is required.

## Depends on

- [The projective bundle of lines and its tautological line](lines-in-a-complex-vector-bundle.md)
- [Complex orientation](../complex-orientation.md)
- [Classifying complex vector bundles](../complex-vector-bundle-classification.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)

## Proof depends on

- [Tautological powers on projective fibres](tautological-powers-on-projective-fibres.md)
- [Leray–Hirsch for multiplicative cohomology](leray-hirsch-for-multiplicative-cohomology.md)
- [Finite projective space in a complex oriented theory](../complex-oriented-projective-space.md)

## Sources

- R. M. Switzer, [*Algebraic Topology: Homotopy and Homology*](https://doi.org/10.1007/978-3-642-61923-6_17), Chapter 16, [p. 376](https://page-one.springer.com/pdf/preview/10.1007/978-3-642-61923-6_17), proof of Theorem 16.2, final paragraph, freeness over the base on powers of the class of the subline.
- Jacob Lurie, [*Complex-Oriented Cohomology Theories*](https://www.math.ias.edu/~lurie/252xnotes/Lecture4.pdf#page=3), Lecture 4, 1 February 2010, p. 1 after Definition 2 and p. 3, Example 8, for the orientation and the compatible power bases.
- R. K. Haas and H. Uehara, [*A Note on Thom Classes in General Cohomology*](https://doi.org/10.1017/S0027763000018936), Nagoya Math. J. 79 (1980), §3, p. 72, the projective bundle calculation before Definition 3.1.
