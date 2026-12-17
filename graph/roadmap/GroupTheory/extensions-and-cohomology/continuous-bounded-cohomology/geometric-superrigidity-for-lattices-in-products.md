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

- Define an isometric action of a topological group on a metric space to be *evanescent* if there is an unbounded set $T$ such that for every compact set $Q$ of the group the set $\{d(gx, x) : g \in Q,\ x \in T\}$ is bounded (Monod, 2005, arXiv:math/0504241v1, §1, Definition 8, p. 3).
- Define, for a locally compact second countable group $G$, a uniform lattice $\Gamma < G$ with a Borel fundamental domain $F$, and a metric space $X$ with an isometric $\Gamma$-action, the space $L^2(G, X)_\Gamma$ of measurable maps $f \colon G \to X$, up to null sets, with separable range, $f(g\gamma^{-1}) = \gamma f(g)$ for all $g \in G$ and $\gamma \in \Gamma$, and $g \mapsto d(f(g), x)$ square-integrable on $F$, with the metric $d(f, f')^2 = \int_{G/\Gamma} d^2(f(g), f'(g))\, dg$ (Monod, 2005, arXiv:math/0504241v1, §5, Definition 51, p. 17).
- Prove that restriction to $F$ is an isometry from $L^2(G, X)_\Gamma$ onto the space $L^2(F, X)$ of measurable maps $F \to X$, up to null sets, with separable range and square-integrable distance to a point, with the $L^2$ metric (stated without proof in Monod, 2005, arXiv:math/0504241v1, §5, Definition 41 and equation (12), pp. 14 and 17).
- Prove that $L^2(F, X)$ is complete when $X$ is complete (stated without proof in Monod, 2005, arXiv:math/0504241v1, §5, Lemma 43, p. 14).
- Prove that $L^2(F, X)$ is a $\mathrm{CAT}(0)$ space when $X$ is a complete $\mathrm{CAT}(0)$ space (Monod, 2005, arXiv:math/0504241v1, §5, Lemma 46, p. 15).
- Prove that when $X$ is complete and separable, $(hf)(g) = f(h^{-1}g)$ defines a continuous action of $G$ by isometries on $L^2(G, X)_\Gamma$ (Monod, 2005, arXiv:math/0504241v1, §5, Lemma 52, p. 17).
- Prove that when $X$ is a complete separable $\mathrm{CAT}(0)$ space and the $G$-action on $L^2(G, X)_\Gamma$ is evanescent, the $\Gamma$-action on $X$ is evanescent (Monod, 2005, arXiv:math/0504241v1, §5, Theorem 53, p. 18).
- Prove that every bounded closed convex subset of a complete $\mathrm{CAT}(0)$ space is compact for the topology $\mathcal{T}_c$, the weakest topology in which every closed convex set is closed (Monod, 2005, arXiv:math/0504241v1, §3, Definition 13 and Theorem 14, p. 7).
- Prove that for a continuous isometric action of a product $G_1 \times \cdots \times G_n$ of topological groups on a complete $\mathrm{CAT}(0)$ space, either the action is evanescent or there is a non-empty closed convex invariant subspace that splits equivariantly and isometrically as a product $Z_1 \times \cdots \times Z_n$ of $G_i$-spaces $Z_i$ (Monod, 2005, arXiv:math/0504241v1, §1, Theorem 9, p. 3, proved in §4, pp. 11–14).
- Prove that a measurable map $f \colon G \to X$ from a locally compact second countable group to a separable complete metric space agrees almost everywhere with a continuous function if for every $\varepsilon > 0$ and every $g \in G$ some neighbourhood $U$ of $g$ has $\operatorname{ess\,sup}_{h, h' \in U} d(f(h), f(h')) < \varepsilon$ (stated without proof in Monod, 2005, arXiv:math/0504241v1, §6.1, Lemma 56, p. 20).
- Prove that if an irreducible uniform lattice $\Gamma$ in a product $G = G_1 \times \cdots \times G_n$ of locally compact $\sigma$-compact groups acts by isometries on a proper $\mathrm{CAT}(0)$ space $X$ without global fixed point, then there is a non-empty closed $\Gamma$-invariant set $C \subseteq \partial X$ on which the $\Gamma$-action extends continuously to a $G$-action that factors through $G \to G_i$ for some $i$ (Monod, 2005, arXiv:math/0504241v1, §1, Theorem 2, p. 2, proved in §6.3 with Theorem 55, pp. 19–23).
- Prove that if $X$ is a proper $\mathrm{CAT}(0)$ space, $L < \mathrm{Is}(X)$ is indecomposable and $C \subseteq \partial X$ is a non-empty closed $L$-invariant set, then the map from the closure of $L$ to the homeomorphism group of $C$, with the topology of uniform convergence, is a topological isomorphism onto its image (stated without proof in Monod, 2005, arXiv:math/0504241v1, §6.2, Remark 57, p. 21).

## Sources

- Nicolas Monod, *Superrigidity for irreducible lattices and geometric splitting*, J. Amer. Math. Soc. 19 (2006), no. 4, 781–814, [DOI 10.1090/S0894-0347-06-00525-X](https://doi.org/10.1090/S0894-0347-06-00525-X); [arXiv:math/0504241v1](https://arxiv.org/abs/math/0504241v1), Theorem 2, Definition 3, Corollary 4, Theorem 7, and Theorem 9.
- arXiv:math/0504241v1 (2005), read; published as N. Monod, *Superrigidity for irreducible lattices and geometric splitting*, J. Amer. Math. Soc. 19 (2006), 781–814.
