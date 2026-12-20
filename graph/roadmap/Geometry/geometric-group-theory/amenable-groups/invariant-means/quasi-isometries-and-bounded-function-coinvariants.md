# Quasi-isometries induce isomorphisms of bounded-function coinvariants

Let $S$ and $T$ be finite generating sets of groups $G$ and $H$, respectively. For each group take the quotient $Q$ of its bounded real functions by the real span of differences between a function and its right translates. Every quasi-isometry $q:(G,d_S)\to(H,d_T)$ for the word metrics induces a real linear isomorphism

$$
Q(G)\;\cong\; Q(H).
$$

The map is the one on degree-zero homology obtained by passing to uniformly finite chains, applying the map induced by $q$, and passing back to group homology with bounded real function coefficients.

## Depends on

- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Quasi-isometric finitely generated groups](../../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-finitely-generated-groups.md)
- [Quasi-isometry](../../../metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometry.md)
- [Coinvariants of bounded real functions on a group](coinvariants-of-bounded-real-functions.md)

## Proof depends on

- [Quasi-inverse of a quasi-isometry](../../../metric-geometry/coarse-geometry/quasi-isometries/exists-quasi-inverse.md)
- [Word balls of a finite generating family are finite](../../growth-types-and-exponential-growth/generators-and-growth-functions/finite-word-length-le.md)

## Expansion

- Construct uniformly finite chains in degrees zero and one for word metrics. Check the identification with bounded functions modulo right-translation differences in degree zero.
- Push chains forward by summing over fibres. Bound the fibres using the lower quasi-isometry inequality and the uniform bound on the size of balls of fixed radius. Verify compatibility with the boundary.
- Compare uniformly close maps by the prism construction. Apply this comparison to the composites with a quasi-inverse to obtain inverse maps on homology.

## Sources

- Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester 2019 (version of July 30, 2019), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf), Theorem 1.3.1, p. 18, Proposition and Definition 2.2.7 and Corollary 2.2.8, pp. 77–78, Remark 2.2.10, Theorem 2.2.11 and Corollary 2.2.12 with real coefficients in degree zero, p. 79.
