# Reduced alternating diagrams and adequate link diagrams

A link diagram is reduced if it has no nugatory crossing, and is $A$-adequate (respectively $B$-adequate) if no crossing connects a circle of the all-$0$ (respectively all-$1$) smoothing state to itself.

Let $D$ be a planar link diagram with crossing set $V(D)$ and underlying $4$-regular planar projection graph $\Gamma(D)$ (with isolated loops for crossingless components).

1. A crossing $v \in V(D)$ is *nugatory* (or *reducible*) if there exists a simple closed curve in $\mathbb{R}^2$ meeting $D$ transversely only at $v$ (equivalently, deleting $v$ disconnects its component of $\Gamma(D)$, so $v$ is a cut-vertex of $\Gamma(D)$). A diagram $D$ is *reduced* if it has no nugatory crossings.
2. A diagram $D$ is *connected* (or *non-split*) if $\Gamma(D)$ is connected, and is *prime* if it is connected and every simple closed curve meeting $D$ transversely in two points bounds a disk containing no crossings.
3. Let $\mathbf{0} = (0, \dots, 0)$ and $\mathbf{1} = (1, \dots, 1)$ denote the all-$0$ and all-$1$ Kauffman states. The diagram $D$ is *$A$-adequate* (respectively *$B$-adequate*) if for every crossing $v \in V(D)$, changing $\mathbf{0}$ to $1$ at $v$ strictly decreases the circle count $k(\alpha)$ by $1$, i.e. $k(\mathbf{0} + e_v) = k(\mathbf{0}) - 1$ (respectively $k(\mathbf{1} - e_v) = k(\mathbf{1}) - 1$). Equivalently, the two local smoothing arcs at $v$ belong to distinct circles of $D_{\mathbf{0}}$ (respectively $D_{\mathbf{1}}$). A diagram is *adequate* if it is both $A$-adequate and $B$-adequate.

Every reduced alternating diagram is automatically adequate (both $A$-adequate and $B$-adequate), because checkerboard regions of a reduced alternating diagram are bounded by circles of $D_{\mathbf{0}}$ and $D_{\mathbf{1}}$ meeting distinct regions on opposite sides of each crossing.

## Depends on

- [Alternating dart diagrams](../knot-diagrams/is-alternating.md)
- [Kauffman smoothing states of a link diagram](kauffman-smoothing-states.md)

## Proof depends on

None.

## Sources

- W. B. R. Lickorish and M. B. Thistlethwaite, *Some links with non-trivial polynomials and their crossing-numbers*, Comment. Math. Helv. 63 (1988), no. 4, 527-539, Section 1, [doi:10.1007/BF02566777](https://doi.org/10.1007/BF02566777).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer (1997), Chapter 5, pp. 42-48, [doi:10.1007/978-1-4612-0691-0](https://doi.org/10.1007/978-1-4612-0691-0).
