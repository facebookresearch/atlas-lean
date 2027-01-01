# Sheets of a path-connected cover correspond to cosets of the image subgroup

Let $p\colon (\widetilde X, \tilde x_0) \to (X, x_0)$ be a covering space with $\widetilde X$ and $X$ path-connected: that is, $p$ is a [continuous map](../../topological-spaces/continuous-map.md) such that every point of $X$ admits an open neighborhood $U$ whose preimage $p^{-1}(U)$ splits as a disjoint union of open sets in $\widetilde X$, each mapped [homeomorphically](../../topological-spaces/homeomorphism.md) onto $U$ by $p$, and any two points in either space can be joined by a continuous path. The *number of sheets* of $p$ is the common cardinality of the fibres $p^{-1}(x)$ for $x \in X$. Let $\pi_1(\widetilde X, \tilde x_0)$ and $\pi_1(X, x_0)$ be the [fundamental groups](../homotopy-theory/higher-homotopy-groups/homotopy-group.md) at $\tilde x_0$ and $x_0$, and let $p_*\colon \pi_1(\widetilde X, \tilde x_0) \to \pi_1(X, x_0)$ be the [induced homomorphism](../homotopy-theory/higher-homotopy-groups/homotopy-group-induced-homomorphism.md). Then the number of sheets of $p$ equals the cardinality, possibly infinite, of the space of right cosets of the image [subgroup](../../../GroupTheory/group-basics/subgroup.md) $p_*\pi_1(\widetilde X, \tilde x_0)$ in $\pi_1(X, x_0)$. When $p$ has finitely many sheets, this is the [index](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md) $[\pi_1(X, x_0) : p_*\pi_1(\widetilde X, \tilde x_0)]$; the linked page sets the index to $0$ when there are infinitely many cosets, as for the covering $\mathbb R \to S^1$.

## Depends on

- [Continuous map between topological spaces](../../topological-spaces/continuous-map.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Homotopy group π_n(X, x_0), n ≥ 1: the homotopy classes of maps (I^n, ∂I^n) → (X, x_0), with the sum given by concatenation in the first coordinate](../homotopy-theory/higher-homotopy-groups/homotopy-group.md)
- [A based continuous map $f\colon (X, x_0) \to (Y, y_0)$ induces group homomorphisms $f_*\colon \pi_n(X, x_0) \to \pi_n(Y, y_0)$, $f_*\[\alpha\] = \[f \circ \alpha\]$, functorially: $(g \circ f)_* = g_* \circ f_*$ and $(\mathrm{id})_* = \mathrm{id}$](../homotopy-theory/higher-homotopy-groups/homotopy-group-induced-homomorphism.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md), for finitely many sheets
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

- [Connected space](../../general-topology/connectedness/connected-space.md)

## Expansion

- Prove that for a covering space $p\colon \widetilde X \to X$, the fibre cardinality $|p^{-1}(x)|$ is locally constant on $X$, hence constant when $X$ is [connected](../../general-topology/connectedness/connected-space.md) (stated without proof in Hatcher, 2002, §1.3, p. 56).
- Prove that a class $[f] \in \pi_1(X, x_0)$ lies in $p_*\pi_1(\widetilde X, \tilde x_0)$ exactly when the lift of $f$ to $\widetilde X$ that begins at $\tilde x_0$ also ends at $\tilde x_0$ (Hatcher, 2002, §1.3, Proposition 1.31 and its proof, p. 61).
- Prove that, setting $H = p_*\pi_1(\widetilde X, \tilde x_0)$, mapping each right coset $H[g]$ to the endpoint $\tilde g(1)$ of the unique lift $\tilde g$ starting at $\tilde x_0$ defines a bijection from the right cosets of $H$ in $\pi_1(X, x_0)$ onto $p^{-1}(x_0)$ (Hatcher, 2002, §1.3, proof of Proposition 1.32, p. 61).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (online edition, file dated 2022-10-26, read in the [Internet Archive capture of 19 November 2026](https://web.archive.org/web/20261119151915/https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) of the author's file; PDF SHA-256 `bebb3032bf9021b956da3bd070eb6c67dc662cf849be9cdf6679f677560e5618`), §1.3, p. 56 and Propositions 1.31–1.32, p. 61.
