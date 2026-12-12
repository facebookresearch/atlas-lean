# Caprace-Monod geometric decomposition of CAT(0) isometry groups into Lie, Euclidean, and tdlc factors

For a proper $\mathrm{CAT}(0)$ space $X$ with finite-dimensional Tits boundary and no global fixed point of $\mathrm{Isom}(X)$ at infinity, there is a closed convex $\mathrm{Isom}(X)$-invariant subspace $X'$ whose isometry group has an open finite-index subgroup splitting canonically into simple Lie, Euclidean, and tdlc factors.

**Theorem (Caprace–Monod, 2009).** Let $X$ be a proper $\mathrm{CAT}(0)$ metric space whose Tits boundary $\partial X$ is finite-dimensional, and suppose $\mathrm{Isom}(X)$ fixes no point of $\partial X$. Then there exists a closed convex $\mathrm{Isom}(X)$-invariant subspace $X' \subseteq X$ such that $G = \mathrm{Isom}(X')$ contains a finite-index open characteristic subgroup $G^* \trianglelefteq G$ admitting a canonical direct product decomposition

$$
G^* \cong S_1 \times \cdots \times S_p \times \bigl(\mathbb{R}^n \rtimes O(n)\bigr) \times D_1 \times \cdots \times D_q \qquad (p, q, n \ge 0),
$$

where each $S_i$ is an almost connected simple Lie group with trivial center, and each $D_j$ is a totally disconnected irreducible locally compact group with trivial topological amenable radical. Any direct product decomposition of $G^*$ is a regrouping of these factors. Moreover, every nontrivial normal, subnormal, or ascending subgroup of $D_j$ remains irreducible with trivial amenable radical and trivial centralizer in $D_j$.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-groups/lie-group.md)
- [CAT(0) spaces](../../../../Geometry/metric-geometry/cat-0-spaces/is-catzero.md)

## Proof depends on

- [Irreducible CAT(0) isometry group dichotomy: simple Lie or totally disconnected](caprace-monod-irreducible-cat0-lie-or-tdlc-dichotomy.md)
- [Identity component and totally disconnected quotient of a locally compact group](connected-component-and-totally-disconnected-quotient.md)
- [Gleason-Yamabe Lie quotient of a connected locally compact group](gleason-yamabe-maximal-compact-normal-subgroup.md)

## Expansion

Split out: (1) existence of a minimal closed convex $\mathrm{Isom}(X)$-invariant subspace $X' \subseteq X$ when $\mathrm{Isom}(X)$ fixes no point of $\partial X$ (Caprace–Monod Proposition 4.1 and Corollary 3.10); (2) canonical maximal isometric de Rham splitting $X' \cong \mathbb{R}^n \times X_1 \times \cdots \times X_m$ into irreducible factors via Foertsch–Lytchak (Caprace–Monod Theorem 1.9 and Section 5); (3) passage to the finite-index open characteristic subgroup $G^*$ preserving each factor $X_i$; and (4) application of the irreducible Lie-or-tdlc dichotomy to each $\mathrm{Isom}(X_i)$ and uniqueness of the product decomposition (Caprace–Monod Theorem 1.6 and Section 5; in the geodesically complete cocompact case, this yields the symmetric-space splitting $X = M \times \mathbb{R}^n \times Y$ of Theorem 1.1).

## Sources

- Pierre-Emmanuel Caprace and Nicolas Monod, *Isometry groups of non-positively curved spaces: structure theory*, J. Topol. 2 (2009), no. 4, 661–700, [DOI 10.1112/jtopol/jtp026](https://doi.org/10.1112/jtopol/jtp026); [arXiv:0809.0457v2](https://arxiv.org/abs/0809.0457v2), Theorem 1.6, Theorem 1.9, and Section 5.
