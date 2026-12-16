# Number of sheets equals the index of the image subgroup

Let $p\colon (\widetilde X, \tilde x_0) \to (X, x_0)$ be a covering space with $\widetilde X$ and $X$ path-connected. A covering space of $X$ is a map from a space to $X$ such that each point of $X$ has an open neighborhood $U$ whose preimage $p^{-1}(U)$ is a disjoint union of open sets each mapped homeomorphically onto $U$ by $p$. A space is path-connected when any two points are joined by a path. Since $X$ is path-connected, the number of sheets of $p$ is the cardinality of a fibre $p^{-1}(x)$, which is the same for every $x \in X$. Let $\pi_1(\widetilde X, \tilde x_0)$ and $\pi_1(X, x_0)$ be the [fundamental groups](../homotopy-theory/higher-homotopy-groups/homotopy-group.md) at $\tilde x_0$ and $x_0$. Let $p_*\colon \pi_1(\widetilde X, \tilde x_0) \to \pi_1(X, x_0)$ be the map induced by $p$. Then the number of sheets of $p$ equals the [index](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md) $[\pi_1(X, x_0) : p_*\pi_1(\widetilde X, \tilde x_0)]$ of the image [subgroup](../../../GroupTheory/group-basics/subgroup.md) $p_*\pi_1(\widetilde X, \tilde x_0)$ in $\pi_1(X, x_0)$.

## Depends on

- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)

## Expansion

- Prove that $p_*$ is injective (Hatcher, 2002, §1.3, Proposition 1.31).
- Prove that the image of $p_*$ consists of the classes of loops at $x_0$ whose lifts at $\tilde x_0$ are loops (Hatcher, 2002, §1.3, Proposition 1.31).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), [§1.3, Proposition 1.32, p. 61](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=70).
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition), §1.3.
