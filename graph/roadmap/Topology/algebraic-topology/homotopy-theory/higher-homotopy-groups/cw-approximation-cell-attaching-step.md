# Inductive cell-attaching step for CW approximation

Let $X$ be a [topological space](../../../topological-spaces/topological-space.md), let $A$ be a [CW complex](../cw-complex.md) with a chosen basepoint $0$-cell $a_\gamma$ in each [path component](../../../general-topology/path-component.md) of $A$, let $f \colon A \to X$ be a [continuous map](../../../topological-spaces/continuous-map.md), and let $k \ge 0$ be an integer. Write $\pi_0(Y)$ for the set of path components of a space $Y$, and for $i \ge 1$ write $\pi_i$ for the [homotopy group](homotopy-group.md). Then there exist a CW complex $B$ obtained from $A$ by attaching $k$-cells and a continuous extension $\tilde f \colon B \to X$ of $f$ such that at every basepoint $a_\gamma$ the induced maps $\tilde f_* \colon \pi_i(B, a_\gamma) \to \pi_i(X, f(a_\gamma))$ are surjective in degree $i = k$ and, when $k > 0$, injective in degree $i = k - 1$.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [CW complexes](../cw-complex.md)
- [Path component of a point](../../../general-topology/path-component.md)
- [Continuous map between topological spaces](../../../topological-spaces/continuous-map.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](homotopy-group.md)

## Proof depends on

- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*[\alpha] = [f \circ \alpha]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](homotopy-group-induced-homomorphism.md)
- [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../cellular-approximation-theorem.md)
- [A CW pair (X, A) in which every cell of X − A has dimension greater than n is n-connected](cw-pair-high-cells-connected.md)
- [Long exact sequence of homotopy groups of a pair](homotopy-les-pair.md)
- [A based map $f\colon (S^k, s_0) \to (X, x_0)$ represents zero in $\pi_k(X, x_0)$ iff $f$ extends to a continuous map $D^{k+1} \to X$](homotopy-group-zero-iff-extends-disk.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, author's online edition (PDF dated 26 October 2022, incorporating the 2015 reprinting), Section 4.1, induction step $(*)$ preceding Proposition 4.13, pp. 352–353, <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf>.
