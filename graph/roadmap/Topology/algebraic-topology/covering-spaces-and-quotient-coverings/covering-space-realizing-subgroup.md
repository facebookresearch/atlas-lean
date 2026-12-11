# Every subgroup of the fundamental group is realized by a covering space

Let $X$ be a path-connected, locally path-connected and semilocally simply connected space, and let $x_0 \in X$. For every subgroup $H$ of $\pi_1(X, x_0)$ there are a covering space $p\colon X_H \to X$ with $X_H$ path-connected and a point $\tilde x_0 \in p^{-1}(x_0)$ such that the image of the induced homomorphism $p_*\colon \pi_1(X_H, \tilde x_0) \to \pi_1(X, x_0)$ is $H$.

## Depends on

- [Covering map](covering-map.md)
- [Semilocally simply connected space](semilocally-simply-connected-space.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Image subgroup of a group homomorphism](../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)
- [The fundamental groupoid](../homotopy-theory/fundamental-groupoid.md): $\pi_1(X, x_0)$ is the group of its arrows from $x_0$ to itself, and a map induces homomorphisms of these groups.
- [Path in a topological space](../homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [Fundamental group](../homotopy-theory/fundamental-group.md)
- [Homomorphism of fundamental groups induced by a map](../homotopy-theory/fundamental-group-map.md)
- [Path-connected space](../../general-topology/connectedness/path-connected-space.md)
- [Locally path-connected space](../../general-topology/connectedness/locally-path-connected-space.md)

## Proof depends on

- [Universal Cover](universal-cover.md): the space of endpoint-fixed homotopy classes of paths starting at $x_0$, which $X_H$ is a quotient of; it is path-connected (p. 65), so $X_H$ is path-connected.
- [The universal cover of a locally path-connected, semilocally simply connected space is a covering space](is-covering-map-proj.md)
- [Mem range map Of Eq iff monodromy eq](../deck-transformation-groups/mem-range-map-of-eq-iff-monodromy-eq.md): the image of $p_*$ consists of the loop classes whose lifts starting at $\tilde x_0$ are loops.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=75), the author's online edition, §1.3, Proposition 1.36, p. 66; the simply connected covering space used in its proof is constructed on pp. 63–65 and is path-connected (p. 65). In the proof of Proposition 1.36 (pp. 66–67), $X_H$ is a quotient of that space, hence path-connected; Hatcher uses the realizing covers as path-connected covering spaces on p. 67 ("We have proved the first half of the following classification theorem").
