# Splitting principle on the complete flag bundle

A complex vector bundle acquires a filtration by lines on its flag bundle without losing any cohomology classes from the base.

Let $V\to X$ have complex rank $r\ge 1$ over a finite CW complex, and let $E$ be a homotopy commutative ring spectrum with a complex orientation. Let $q:\operatorname{Fl}(V)\to X$ parametrize flags $0=W_0\subset W_1\subset\cdots\subset W_r=V_b$ with $\dim_{\mathbb C} W_i=i$ over $b\in X$. Equivalently, at each stage choose a line in the remaining quotient bundle. Then $q^*V$ has its tautological filtration with line subquotients $W_i/W_{i-1}$, and

$$
q^*:E^*(X)\longrightarrow E^*(\operatorname{Fl}(V))
$$

is injective. For $r=1$ the flag projection is the identity under the canonical identification.

## Depends on

- [Classifying complex vector bundles](../complex-vector-bundle-classification.md)
- [CW complexes](../../homotopy-theory/cw-complex.md)
- [The projective bundle of lines and its tautological line](lines-in-a-complex-vector-bundle.md)
- [Homotopy ring spectra](../../stable-homotopy-theory/homotopy-ring-spectra.md)
- [Complex orientation](../complex-orientation.md)

## Proof depends on

- [Splitting off the tautological line](splitting-off-the-tautological-line.md)
- [Projective bundle formula in complex oriented cohomology](projective-freeness-in-complex-oriented-cohomology.md)
- [Bundle pairs over successive skeleta](bundle-pairs-over-successive-skeleta.md)
- [Finite CW complexes are compact](../../../not-yet-classified/is-compact-of-finite.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../../compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)
- [A CW subcomplex is a cofibration](../../homotopy-theory/cw-pair-cofibration.md)
- [Homotopy extension for the adjunction pair](../../../not-yet-classified/attaching-space-extension/has-homotopy-extension-property-range-of.md)
- [Cellular approximation](../../homotopy-theory/cellular-approximation-theorem.md)
- [The mapping cylinder deformation retracts onto its target](../../homotopy-theory/mapping-cylinders/deformation-retraction.md)

## Expansion

Track a finite CW replacement for the next base at each projective stage. For a projective bundle over a finite CW complex, compare the disk attachments over each skeleton with pushouts along cellular approximations into the preceding finite CW replacement. Compare the mapping cylinders of the old and new attaching maps relative to the common boundary, then attach the disk products along that boundary. Pull the remaining vector bundle back to that finite CW base before applying the formula again. Retain the map to the actual flag bundle and check injectivity of its composite with the flag projection.

## Sources

- Haynes Miller, [*Algebraic Topology II*, Chapter 5](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch5/), MIT 18.906, Spring 2020, §34, pp. 126–127, Theorem 34.3 and the iteration of line splittings; the cohomology there is ordinary.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=217), Chapter 24, §3, p. 209, proof of the splitting principle by iterating the quotient bundle and the injective pullbacks, for ordinary cohomology and K-theory.
- R. M. Switzer, [*Algebraic Topology: Homotopy and Homology*](https://doi.org/10.1007/978-3-642-61923-6_17), Chapter 16, [p. 376](https://page-one.springer.com/pdf/preview/10.1007/978-3-642-61923-6_17), proof of Theorem 16.2, the line splitting and the free module at each projective stage.
- R. K. Haas and H. Uehara, [*A Note on Thom Classes in General Cohomology*](https://doi.org/10.1017/S0027763000018936), Nagoya Math. J. 79 (1980), §3, pp. 72 and 74, the free module before Definition 3.1 and the splitting principle used for Proposition 3.4.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=82), Chapter 10, §§1–2, pp. 74–75, for the cells of complex projective space, products and cellular pushouts; §4, pp. 76–77, for cellular approximation; §7, p. 80, for comparison with the double mapping cylinder.
- J. P. May, [*A Concise Course in Algebraic Topology*](https://math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf#page=53), Chapter 6, §3, p. 45, for mapping cylinder factorizations, and §5, pp. 46–47, proposition on homotopy equivalence under a common subspace.
