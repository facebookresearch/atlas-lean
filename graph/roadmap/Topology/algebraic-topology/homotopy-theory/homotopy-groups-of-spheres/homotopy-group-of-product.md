# Homotopy groups of a product of spaces

Let $(X_\alpha)_{\alpha \in A}$ be an arbitrary family of path-connected [topological spaces](../../../topological-spaces/topological-space.md) (meaning any two points are joined by a continuous path $[0, 1] \to X_\alpha$) with basepoints $x_\alpha \in X_\alpha$, and equip $\prod_{\alpha \in A} X_\alpha$ with the [product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) and basepoint $x_0 = (x_\alpha)_{\alpha \in A}$. For every integer $n \ge 1$, there is a [group isomorphism](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

$$
\pi_n\!\left(\prod_{\alpha \in A} X_\alpha, x_0\right) \cong \prod_{\alpha \in A} \pi_n(X_\alpha, x_\alpha)
$$

of [homotopy groups](../higher-homotopy-groups/homotopy-group.md), where the [direct product](../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md) $\prod_{\alpha \in A} G_\alpha$ carries componentwise multiplication $(g_\alpha)(h_\alpha) = (g_\alpha h_\alpha)$. When $A$ is empty, both sides are the trivial group.

## Depends on

- [Topological space](../../../topological-spaces/topological-space.md)
- [Product topology](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../higher-homotopy-groups/homotopy-group.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Direct product of groups](../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md)

## Proof depends on

- [For $n \ge 1$, $\pi_n(X, x_0)$ is in bijection with based homotopy classes of maps $(S^n, s_0) \to (X, x_0)$, via $I^n/\partial I^n \cong S^n$](../higher-homotopy-groups/homotopy-group-based-sphere-maps.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*[\alpha] = [f \circ \alpha]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](../higher-homotopy-groups/homotopy-group-induced-homomorphism.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, Proposition 4.2, p. 343; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/AT.pdf>, archived at <https://web.archive.org/web/20261121202812/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf>. Version read: the author's online PDF `AT.pdf` of 26 October 2022, SHA-256 bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618, whose page numbers match the cited print pages.
