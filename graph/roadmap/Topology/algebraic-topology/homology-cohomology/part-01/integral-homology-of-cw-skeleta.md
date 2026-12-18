# Integral homology of CW skeleta: vanishing ranges and the comparison with the whole complex

Let $X$ be a [CW complex](../../homotopy-theory/cw-complex.md), let $X^n$ be its $n$-skeleton, the [subcomplex](../../homotopy-theory/cw-subcomplex.md) formed by its cells of dimension at most $n$, and use singular homology with integer coefficients. Then for every $n\ge0$:

1. if $n\ge1$, the [relative homology](../singular-homology/relative-homology.md) groups $H_k(X^n,X^{n-1})$ vanish in every degree $k\ne n$;
2. $H_k(X^n)=0$ whenever $k>n$; so a CW complex all of whose cells have dimension at most $d$ has $H_k(X)=0$ in all degrees $k>d$;
3. the inclusion $X^n\hookrightarrow X$ [induces](../singular-homology/relative-homology-induced-homomorphism.md) isomorphisms $H_k(X^n)\cong H_k(X)$ in every degree $k<n$ and a surjection $H_n(X^n)\to H_n(X)$ in degree $n$.

## Depends on

- [CW complexes](../../homotopy-theory/cw-complex.md)
- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../../homotopy-theory/cw-subcomplex.md)
- [Relative singular homology of a pair of spaces](../singular-homology/relative-homology.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](../singular-homology/relative-homology-induced-homomorphism.md)

## Proof depends on

- [Good pair $(X, A)$: a nonempty closed subspace $A$ of a topological space $X$ that is a deformation retract of some neighbourhood of $A$ in $X$](../singular-homology/good-pair.md)
- [A CW pair $(X, A)$, with $A$ a nonempty subcomplex of the CW complex $X$, is a good pair: $A$ is closed and is a deformation retract of a neighborhood of it in $X$](../singular-homology/cw-pair-good-pair.md)
- [The homology of a good pair is the reduced homology of its quotient](../singular-homology/good-pair-quotient-homology.md)
- [Quotient $X/A$ of a CW complex $X$ by a subcomplex $A$: a CW complex whose cells are the cells of $X - A$ together with one $0$-cell, the image of $A$](../../homotopy-theory/cw-quotient-by-subcomplex.md)
- [For a nonempty CW complex $X$ and $n \ge 1$, the quotient $X^n/X^{n-1}$ is homeomorphic to a wedge of $n$-spheres, one for each $n$-cell, via the characteristic maps](../singular-homology/cw-skeleta-quotient-wedge-of-spheres.md)
- [Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex](../singular-homology/reduced-homology.md)
- [Reduced homology of a wedge sum: for pointed spaces whose basepoints are closed and are deformation retracts of neighbourhoods, the inclusions induce an isomorphism $\bigoplus_\alpha \tilde H_n(X_\alpha) \cong \tilde H_n(\bigvee_\alpha X_\alpha)$](../singular-homology/reduced-homology-wedge-sum.md)
- [Homology groups of spheres](../singular-homology/homology-of-spheres.md)
- [Long exact sequence of a pair in singular homology](../singular-homology/homology-long-exact-sequence-pair.md)
- [Singular homology of a one-point space: $H_0 \cong \mathbb{Z}$ and $H_n = 0$ for $n \neq 0$](../singular-homology/homology-of-point.md)
- [Compact subset](../../../compactness/compact-subsets/compact-subset.md)
- [The image of a compact subset under a map continuous on it](../../../compactness/compact-subsets/image-of-compact-subset.md)

## Expansion

- Prove item 1 for nonempty $X$: the pair $(X^n,X^{n-1})$ is a [good pair](../singular-homology/good-pair.md) [because $X^{n-1}$ is a nonempty subcomplex](../singular-homology/cw-pair-good-pair.md), so its relative homology is [the reduced homology of the quotient](../singular-homology/good-pair-quotient-homology.md) $X^n/X^{n-1}$ by [that subcomplex](../../homotopy-theory/cw-quotient-by-subcomplex.md); this quotient [is a wedge of $n$-spheres, one for each $n$-cell](../singular-homology/cw-skeleta-quotient-wedge-of-spheres.md), and by [the wedge-sum formula](../singular-homology/reduced-homology-wedge-sum.md) and [the homology of spheres](../singular-homology/homology-of-spheres.md) its [reduced homology](../singular-homology/reduced-homology.md) is zero outside degree $n$ (Hatcher, 2022, §2.2, proof of Lemma 2.34, pp. 137–138).
- Prove that in [the long exact sequence of the pair](../singular-homology/homology-long-exact-sequence-pair.md) $(X^n,X^{n-1})$, by item 1, the map $H_k(X^{n-1})\to H_k(X^n)$ is onto when $k\ne n$ and one-to-one when $k\ne n-1$; composing these maps upward from $H_k(X^0)$, which is zero for $k>0$ because $X^0$ is discrete and [a point has no homology in positive degrees](../singular-homology/homology-of-point.md), deduce item 2 (Hatcher, 2022, §2.2, proof of Lemma 2.34, p. 138; §2.1, Propositions 2.6 and 2.8, pp. 109–110).
- Prove item 3 when $X$ is finite-dimensional, by composing the same maps from $X^n$ up to $X^{\dim X}=X$ (Hatcher, 2022, §2.2, proof of Lemma 2.34, p. 138).
- Prove item 3 for an arbitrary CW complex: [the image](../../../compactness/compact-subsets/image-of-compact-subset.md) of any singular chain in $X$ is [compact](../../../compactness/compact-subsets/compact-subset.md), so it lies in finitely many cells and hence in a skeleton $X^m$, which may be taken with $m\ge n$; applying the finite-dimensional case to $X^m$ then gives surjectivity for $k\le n$ and injectivity for $k<n$ (Hatcher, 2022, §2.2, proof of Lemma 2.34, p. 138).

A good expansion also links a page for the fact that a compact subset of a CW complex meets only finitely many cells (Hatcher, 2022, Appendix, Proposition A.1, p. 520), which the last step uses, and a page for the decomposition of singular homology as the direct sum of the homology of the path components (Hatcher, 2022, §2.1, Proposition 2.6, p. 109), which the second step uses.

## Sources

- Allen Hatcher, *Algebraic Topology*, author's online edition <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (PDF of 26 October 2022, which carries the note on the 2015 reprinting, SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618): §2.1, Propositions 2.6 and 2.8, pp. 109–110; §2.2, “Cellular Homology,” Lemma 2.34 and its proof, pp. 137–139; Appendix, Proposition A.1, p. 520.
- Allen Hatcher, list of corrections to *Algebraic Topology* <https://pi.math.cornell.edu/~hatcher/AT/AT-errata.pdf>, read in the Internet Archive capture of 7 January 2026 (SHA-256 8ba129ae482e615b0ce36af20de39a7eda548bf499140144cbe48d79b5d3b77d): its entry expanding Lemma 2.34(c) to the surjection in degree $n$, with a revised proof, is already in the PDF above; its other §2.2 entry for p. 137 changes a word in the telescope argument, which this page does not use; it has no entry for Propositions 2.6, 2.8 or A.1.
