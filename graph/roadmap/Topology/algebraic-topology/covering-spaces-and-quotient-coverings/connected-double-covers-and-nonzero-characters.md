# Connected double covers and nonzero characters

Let $X$ be a path-connected and locally path-connected space and let $x\in X$.

1. Let $p:E\to X$ be a double cover with [character](character-of-a-double-cover.md) $\phi_p:\pi_1(X,x)\to\mathbb Z/2$. If $\phi_p\ne0$, then $E$ is path-connected. If $\phi_p=0$, then $E$ is the disjoint union of two open subsets, each mapped homeomorphically onto $X$ by $p$.
2. If $X$ is also semilocally simply connected, then every nonzero homomorphism $\pi_1(X,x)\to\mathbb Z/2$ is the character of a connected double cover of $X$.
3. Two double covers $p:E\to X$ and $p':E'\to X$ are isomorphic over $X$, that is, $p=p'\circ h$ for a homeomorphism $h:E\to E'$, if and only if $\phi_p=\phi_{p'}$.

So for a semilocally simply connected $X$ the character gives a bijection between the isomorphism classes over $X$ of connected double covers of $X$ and the nonzero homomorphisms $\pi_1(X,x)\to\mathbb Z/2$. The class of $X\times\{0,1\}$ corresponds to the zero homomorphism.

## Depends on

- [The character of a double cover](character-of-a-double-cover.md)
- [Fundamental group at a base point](../fundamental-group/fundamental-group.md)
- [Semilocally Simply Connected Space](semilocally-simply-connected-space.md)

## Proof depends on

- [Monodromy orbits correspond to path components of a cover](../../not-yet-classified/monodromy-components/orbit-equiv-zeroth-homotopy.md)
- [Every subgroup of the fundamental group is realized by a covering space](../../not-yet-classified/exists-covering-map-range-eq.md), for item 2
- [Image subgroup of a component of a cover](../../not-yet-classified/monodromy-components/component-range-eq-stabilizer.md), for item 2
- The size of an orbit is the index of the stabilizer (`MulAction.index_stabilizer` in Mathlib), for item 2
- [Recognizing a path lift](../homotopy-theory/homotopy-lifting-for-covering-spaces/recognizing-a-path-lift.md) and [Lifting a concatenation of paths](../homotopy-theory/homotopy-lifting-for-covering-spaces/lifting-a-concatenation-of-paths.md), for item 3

## Expansion

- Source check: compare with the correspondence between connected covers and subgroups in Theorem 1.38 of Hatcher; the kernel of a character is a normal subgroup, so no choice of a conjugate remains.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76), Cambridge University Press, 2002, §1.3, Theorem 1.38, p. 67, for the covering correspondence. The statement for two sheets is derived here.
