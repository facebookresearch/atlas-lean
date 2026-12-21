# Self-dual generators from the group-algebra equation

Let $q$ be a prime power, $n\ge1$, and $\alpha$ a fixed normal generator of $L=\mathbb F_{q^n}$ over $k=\mathbb F_q$. With $G=\operatorname{Gal}(L/k)$ and $R_\alpha=\sum_{g\in G}\operatorname{Tr}_{L/k}(\alpha g(\alpha))g$, the assignment

$$v\longmapsto v^{-1}\circ\alpha$$

is a bijection from the solutions of $v\bar v=R_\alpha$ in $k[G]$ to the elements of $L$ generating self-dual normal bases over $k$. The inverse in the formula is taken in the group algebra; its action on $\alpha$ is not field multiplication. The target counts generators, not their orbits modulo a cyclic shift.

## Depends on

- [Self-duality of a Frobenius normal basis](trace-orthonormal-orbit.md)
- [The Frobenius group algebra and its involution](frobenius-algebra-action.md)
- [The trace Gram element of a normal generator](trace-gram-element.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [The circulant factorization of the trace Gram matrix](matrix-equation.md)
- [Cyclic coefficient multiplication and transposition](circulants-and-involution.md)
- [Normal basis coordinates turn Frobenius into rotation](../../../../../Combinatorics/elementary-enumeration/necklaces-over-a-group-with-identity-product/normal-basis-map-bijective-frobenius.md)
- [Evaluation of the dual basis](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/dual-basis-apply.md)
- [Uniqueness of the dual basis](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/eq-dual-basis-of.md)

## Expansion

The normal basis identifies group-algebra coordinates with elements of the extension. An invertible cyclic change gives another normal generator; compare its trace products with those of the original generator, using equation (2). The required bridge is that the inverse change gives the identity Gram matrix exactly for the displayed solutions. Uniqueness is for an individual generator in the fixed coordinates.

## Related results

- [Recognizing the trace-dual family by its pairings](https://github.com/facebookresearch/atlas-lean/blob/528787afdc975b5efae96bc60efd48c218ad897d/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/trace-dual-bases-in-separable-extensions/recognizing-a-dual-family.md), for the trace-pairing test, not the normal-generator parametrization.

## Sources

- F. Arnault, E. J. Pickett and S. Vinatier, [*Construction of self-dual normal bases and their complexity*](https://arxiv.org/pdf/1007.4899v2), arXiv:1007.4899v2 (6 May 2011), Theorem 2, p. 4, and §1.1, pp. 5–6, especially equations (2) and (3) and the concluding bijection. Published in *Finite Fields and Their Applications* 18 (2012), 458–472.
