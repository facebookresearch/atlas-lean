# Attaching $k$-cells preserves lower-degree injectivity and surjectivity on homotopy groups

Let $X$ be a [topological space](../../../topological-spaces/topological-space.md), let $A$ be a [CW complex](../cw-complex.md) with basepoint $0$-cell $a_0 \in A$, let $k \ge 1$ be an integer, let $B$ be a CW complex obtained from $A$ by attaching $k$-cells, and let $\tilde f \colon B \to X$ be a [continuous map](../../../topological-spaces/continuous-map.md) extending $f = \tilde f|_A$. Write $\pi_0(Y, y)$ for the set of [path components](../../../general-topology/path-component.md) of a space $Y$, pointed by the component of $y$, and for $i \ge 1$ write $\pi_i$ for the [homotopy group](homotopy-group.md). If $f_* \colon \pi_i(A, a_0) \to \pi_i(X, f(a_0))$ is injective for some $0 \le i < k - 1$, then $\tilde f_* \colon \pi_i(B, a_0) \to \pi_i(X, f(a_0))$ is injective; if $f_*$ is surjective for some $0 \le i < k$, then $\tilde f_*$ is surjective.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [CW complexes](../cw-complex.md)
- [Path component of a point](../../../general-topology/path-component.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](homotopy-group.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*[\alpha] = [f \circ \alpha]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](homotopy-group-induced-homomorphism.md)

## Proof depends on

- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../cellular-approximation-theorem.md)
- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](cw-pair-high-cells-connected.md)
- [Long exact sequence of homotopy groups of a pair](homotopy-les-pair.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, author's online edition (PDF dated 26 October 2022, incorporating the 2015 reprinting; SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618; formerly at <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> and archived at <https://web.archive.org/web/20221125092331id_/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (capture of 25 November 2022, the same file)), Section 4.1, p. 353 (remark following induction step $(*)$ preceding Proposition 4.13; stated there with a one-clause justification for each half).
