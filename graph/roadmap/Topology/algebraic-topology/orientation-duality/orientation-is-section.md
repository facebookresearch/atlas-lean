# An R-orientation is a continuous section of $M_R \to M$ with generator values

Let $R$ be a commutative ring with identity, let $M$ be an $n$-manifold (a Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb{R}^n$), and let $p\colon M_R \to M$ be the projection of its space of local homology classes with coefficients in $R$. Let $x \mapsto \mu_x$ be a function assigning to each $x \in M$ a generator $\mu_x$ of the $R$-module $H_n(M, M \setminus \{x\}; R)$, in the sense of the $R$-orientation page. Then $x \mapsto \mu_x$ is an $R$-orientation of $M$ if and only if the map $s\colon M \to M_R$, $s(x) = \mu_x$, which satisfies $p \circ s = \mathrm{id}_M$, is continuous, that is, if and only if $s$ is a section of $p$.

## Depends on

- [The space $M_R$ of local homology classes of a manifold, with its projection to $M$](manifold-local-homology-covering-space.md)
- [R-orientation of a topological manifold](homological-orientation.md)
- [Continuous map](../../topological-spaces/continuous-map.md)

## Proof depends on

- [The projection $M_R \to M$ of local homology classes is a covering space](manifold-local-homology-covering-is-covering.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§3.3, orientations and R-orientations as sections, p. 235](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=244).
