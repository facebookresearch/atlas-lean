# Topological Fukaya category as global sections of a ribbon-graph cosheaf

The partially wrapped (topological) Fukaya category of a graded marked surface is equivalent to the global sections (homotopy colimit) of a constructible cosheaf of $A_\infty$-categories supported on any spanning ribbon graph, gluing local $A_n$-quiver categories at the vertices along edge corestrictions.

Let $(\Sigma, M, \eta)$ be a graded marked surface with nonempty boundary (or punctured Riemann surface with a line field $\eta$) and let $\Gamma \subset \Sigma$ be a spanning ribbon graph (a deformation retract of $\Sigma$ whose complementary regions carry the boundary stops/punctures).

1. **Ribbon-graph cosheaf $\mathcal E_\Gamma$:** Associate to each $m$-valent vertex $v$ of $\Gamma$ the pre-triangulated $A_\infty$-category $\mathcal E_\Gamma(v) = \operatorname{Perf}(\mathbb K A_{m-1})$ (the topological Fukaya category of a disk with $m$ boundary stops, modeled by the $A_{m-1}$ quiver), to each edge $e$ the category $\mathcal E_\Gamma(e) = \operatorname{Perf}(\mathbb K)$ (corresponding to a single spanning arc crossing $e$), and to each incidence $e \subset \overline{\{v\}}$ the corestriction functor $\mathcal E_\Gamma(e) \to \mathcal E_\Gamma(v)$ determined by the cyclic ribbon ordering and line field $\eta$.

2. **Cosheaf gluing theorem (Haiden–Katzarkov–Kontsevich; Sibilla–Treumann–Zaslow):** The global sections (homotopy colimit in the category of pre-triangulated $A_\infty$-categories) of $\mathcal E_\Gamma$ over the exit-path category of $\Gamma$ is independent of the choice of spanning ribbon graph $\Gamma$ up to Morita equivalence and is quasi-equivalent to the partially wrapped Fukaya category $\mathcal W(\Sigma, M; \eta)$:

$$
D^\pi \mathcal W(\Sigma, M; \eta) \xrightarrow{\;\sim\;} \operatorname{hocolim}_{\Gamma} \mathcal E_\Gamma.
$$

## Depends on

- [Ribbon graphs, line fields, and graded marked surfaces](ribbon-graphs-and-graded-marked-surfaces.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Quasi-equivalence invariance of $D^\pi(\mathcal A)$ and split-generation](../a-infinity-structures-and-homological-perturbation/quasi-equivalence-invariance-and-split-generation.md)

## Proof depends on


- [Ribbon graphs, line fields, and graded marked surfaces](ribbon-graphs-and-graded-marked-surfaces.md)
- [The wrapped Fukaya $A_\infty$-category $\mathcal W(\widehat W)$](../exact-and-wrapped-fukaya-categories/wrapped-fukaya-category-of-a-liouville-manifold.md)
- [Gluing disjoint vertex pairs in graded chains](graded-chain-vertex-gluing.md)

## Expansion

- **Local stopped-disk model:** Use boundary arcs to identify the split-closed partially wrapped category of a disk with $m$ stops with $\operatorname{Perf}(\mathbb K A_{m-1})$, and verify that the graded cyclic rotation has monodromy shift $[2-m]$. The graded chains with zero length-two products used in the descent calculation do not by themselves give this identification or the shift.
- **Edge contractions and Whitehead moves:** The graded-chain homotopy coequalizer handles the algebraic step in Haiden–Katzarkov–Kontsevich §3.6. Justify the reduction from the geometric incidence diagram to that algebraic diagram for a full formal arc system. Compare the diagrams before and after contracting the edge dual to the single internal arc of a disk, compatibly with the remaining incidences, and deduce invariance under admissible internal-edge contractions and Whitehead moves. For components with no boundary arc, account for localization at an inserted boundary arc as in §§3.5–3.6.
- **Analytic comparison:** Match the combinatorial arc $A_\infty$-category with the Floer-theoretic partially wrapped Fukaya category, using Liouville sectorial descent or direct counts of immersed polygons.

## Sources

- F. Haiden, L. Katzarkov, and M. Kontsevich, *Flat surfaces and stability structures*, Publ. Math. Inst. Hautes Études Sci. 126 (2017), 247–318, §3.5 (Theorem 3.1, Cosheaf global sections), [doi:10.1007/s10240-017-0095-y](https://doi.org/10.1007/s10240-017-0095-y).
- N. Sibilla, D. Treumann, and E. Zaslow, *Ribbon graphs and mirror symmetry*, Selecta Math. (N.S.) 20 (2014), 979–1002, §2–3, [doi:10.1007/s00029-014-0149-7](https://doi.org/10.1007/s00029-014-0149-7).
