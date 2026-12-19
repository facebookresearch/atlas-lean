# Inductive cell-attaching step for CW approximation

Let $X$ be a [topological space](../../../topological-spaces/topological-space.md), let $A$ be a [CW complex](../cw-complex.md) with a chosen basepoint $0$-cell $a_\gamma$ in each [path component](../../../general-topology/path-component.md) of $A$, let $f \colon A \to X$ be a [continuous map](../../../topological-spaces/continuous-map.md), and let $k \ge 0$ be an integer. Write $\pi_0(Y, y)$ for the set of path components of a space $Y$, pointed by the component of $y$, and for $i \ge 1$ write $\pi_i$ for the [homotopy group](homotopy-group.md). Then there exist a CW complex $B$ obtained from $A$ by attaching $k$-cells and a continuous extension $\tilde f \colon B \to X$ of $f$ such that at every basepoint $a_\gamma$ the induced maps $\tilde f_* \colon \pi_i(B, a_\gamma) \to \pi_i(X, f(a_\gamma))$ are surjective in degree $i = k$ and, when $k > 0$, injective in degree $i = k - 1$.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [CW complexes](../cw-complex.md)
- [Path component of a point](../../../general-topology/path-component.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](homotopy-group.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*[\alpha] = [f \circ \alpha]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](homotopy-group-induced-homomorphism.md)

## Proof depends on

- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../cellular-approximation-theorem.md)
- [A based map $f\colon (S^k, s_0) \to (X, x_0)$ represents zero in $\pi_k(X, x_0)$ iff $f$ extends to a continuous map $D^{k+1} \to X$](homotopy-group-zero-iff-extends-disk.md)
- [For $n \ge 1$, $\pi_n(X, x_0)$ is in bijection with based homotopy classes of maps $(S^n, s_0) \to (X, x_0)$, via $I^n/\partial I^n \cong S^n$](homotopy-group-based-sphere-maps.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, author's online edition (PDF dated 26 October 2022, incorporating the 2015 reprinting; SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618; formerly at <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> and archived at <https://web.archive.org/web/20221125092331id_/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf> (capture of 25 November 2022, the same file)), Section 4.1, induction step $(*)$ preceding Proposition 4.13, pp. 352–353.
