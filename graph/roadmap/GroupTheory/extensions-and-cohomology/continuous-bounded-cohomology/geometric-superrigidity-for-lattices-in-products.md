# Monod's CAT(0) superrigidity theorem for irreducible lattices in products

For $n \ge 2$, every homomorphism from an irreducible uniform lattice $\Gamma < G_1 \times \cdots \times G_n$ into a closed subgroup $H < \mathrm{Isom}(X)$ of a proper $\mathrm{CAT}(0)$ space with indecomposable unbounded image extends to $G \to H$ factoring through one factor $G_i$.

**Theorem (Monod, 2006).** Let $G = G_1 \times \cdots \times G_n$ be a product of $n \ge 2$ locally compact $\sigma$-compact groups, and let $\Gamma < G$ be an irreducible uniform lattice (the projection of $\Gamma$ to each factor $G_i$ is dense, and $G/\Gamma$ is compact). Let $X$ be a proper $\mathrm{CAT}(0)$ metric space, let $H < \mathrm{Isom}(X)$ be a closed subgroup, and let $\tau \colon \Gamma \to H$ be a group homomorphism whose image $\tau(\Gamma)$ is unbounded and **indecomposable** (for every nonempty $\tau(\Gamma)$-invariant closed subset $C \subseteq \partial X$, the closure $\overline{\tau(\Gamma)}$ acts faithfully on $C$ and is closed in $\mathrm{Homeo}(C)$ for uniform convergence).

Then $\tau$ extends to a continuous homomorphism $\widetilde{\tau} \colon G \to H$ that factors through the projection $G \to G_i$ onto one of the factors. The conclusion holds also for non-uniform lattices that are square-integrable and weakly cocompact.

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [CAT(0) spaces](../../../Geometry/metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)

## Proof depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Banach–Alaoglu–Bourbaki theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [CAT(0) spaces](../../../Geometry/metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)

## Expansion

Split out: (1) induced $L^2$-metric $\mathrm{CAT}(0)$ $G$-space $Y = L^2_\Gamma(G, X)$ of measurable $\Gamma$-equivariant maps with finite energy (Monod JAMS Section 5); (2) evanescence of isometric actions and preservation of non-evanescence under induction (Monod JAMS Definition 8 and Section 5); (3) the weakened convex topology $\mathcal{T}_c$ on complete $\mathrm{CAT}(0)$ spaces making bounded closed convex sets compact, and Monod's global isometric splitting theorem for product actions on complete $\mathrm{CAT}(0)$ spaces (Monod JAMS Theorem 9 and Section 4); and (4) descending the splitting on $Y$ via dense projections of $\Gamma$ ($n \ge 2$) to a continuous $G$-action on a closed $\Gamma$-invariant subset $C \subseteq \partial X$ and extending $\tau$ to $G \to H$ (Monod JAMS Theorem 2, Corollary 4, and Theorem 7).

## Sources

- Nicolas Monod, *Superrigidity for irreducible lattices and geometric splitting*, J. Amer. Math. Soc. 19 (2006), no. 4, 781–814, [DOI 10.1090/S0894-0347-06-00525-X](https://doi.org/10.1090/S0894-0347-06-00525-X); [arXiv:math/0504241v1](https://arxiv.org/abs/math/0504241v1), Theorem 2, Definition 3, Corollary 4, Theorem 7, and Theorem 9.
