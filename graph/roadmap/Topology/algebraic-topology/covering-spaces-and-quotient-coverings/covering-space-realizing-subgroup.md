# Every subgroup of the fundamental group is realized by a covering space

Let $X$ be a path-connected, locally path-connected and semilocally simply connected space, and let $x_0 \in X$. For every subgroup $H$ of $\pi_1(X, x_0)$ there are a covering space $p\colon X_H \to X$ and a point $\tilde x_0 \in p^{-1}(x_0)$ such that the image of the induced homomorphism $p_*\colon \pi_1(X_H, \tilde x_0) \to \pi_1(X, x_0)$ is $H$.

## Depends on

- [Covering map](covering-map.md)
- [Semilocally simply connected space](semilocally-simply-connected-space.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Image subgroup of a group homomorphism](../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)

## Proof depends on

- [Universal Cover](universal-cover.md): the space of endpoint-fixed homotopy classes of paths starting at $x_0$, which $X_H$ is a quotient of.
- [The universal cover of a locally path-connected, semilocally simply connected space is a covering space](is-covering-map-proj.md)
- [Mem range map Of Eq iff monodromy eq](../deck-transformation-groups/mem-range-map-of-eq-iff-monodromy-eq.md): the image of $p_*$ consists of the loop classes whose lifts starting at $\tilde x_0$ are loops.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=75), Cambridge University Press, 2002, §1.3, Proposition 1.36, p. 66; the simply connected covering space used in its proof is constructed on pp. 63–65.
