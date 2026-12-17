# Group structure on higher homotopy groups

Let $n \ge 1$, let $I^n = [0,1]^n$ be the $n$-dimensional unit cube with boundary $\partial I^n$ consisting of points having at least one coordinate equal to $0$ or $1$, and let $X$ be a [topological space](../../../../topological-spaces/topological-space.md) with basepoint $x_0 \in X$. On the [homotopy group](../homotopy-group.md) $\pi_n(X, x_0)$ of [homotopy classes relative to](homotopy-relative-subset.md) $\partial I^n$ of [continuous maps](../../../../topological-spaces/continuous-map.md) $(I^n, \partial I^n) \to (X, x_0)$, the concatenation operation

$$
(f + g)(s_1, s_2, \dots, s_n) =
\begin{cases}
f(2s_1, s_2, \dots, s_n), & s_1 \in [0, 1/2], \\
g(2s_1 - 1, s_2, \dots, s_n), & s_1 \in [1/2, 1],
\end{cases}
$$

is well defined on homotopy classes and makes $\pi_n(X, x_0)$ a [group](../../../../../GroupTheory/group-basics/group.md). Its identity element is the class of the constant map $I^n \to \{x_0\}$, and the inverse of $[f]$ is the class of $(s_1, s_2, \dots, s_n) \mapsto f(1 - s_1, s_2, \dots, s_n)$.

## Depends on

- [Topological space](../../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../homotopy-group.md)
- [Homotopy relative to a subset](homotopy-relative-subset.md)
- [Group](../../../../../GroupTheory/group-basics/group.md)

## Proof depends on

None.

## Expansion

- Prove that $[f] + [g] = [f + g]$ is well defined on homotopy classes of maps $(I^n, \partial I^n) \to (X, x_0)$ relative to $\partial I^n$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 340).
- Prove that concatenation in the first coordinate is associative up to homotopy relative to $\partial I^n$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 340).
- Prove that the constant map $I^n \to \{x_0\}$ is a two-sided identity for concatenation in the first coordinate up to homotopy relative to $\partial I^n$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 340).
- Prove that $(s_1, s_2, \dots, s_n) \mapsto f(1 - s_1, s_2, \dots, s_n)$ is a two-sided inverse for $f$ under concatenation in the first coordinate up to homotopy relative to $\partial I^n$ (stated without proof in Hatcher, *Algebraic Topology*, Section 4.1, p. 340).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, p. 340; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf>.
