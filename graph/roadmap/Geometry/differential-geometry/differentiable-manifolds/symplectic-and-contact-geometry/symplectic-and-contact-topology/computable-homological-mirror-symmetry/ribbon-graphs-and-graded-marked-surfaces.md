# Ribbon graphs, line fields, and graded marked surfaces

A ribbon graph equips a finite graph with cyclic half-edge orderings at every vertex, canonically thickening to an oriented punctured surface; adding a line field and boundary stops produces a graded marked surface whose spanning arc systems cut the surface into marked disks.

1. **Ribbon graph (fat graph) and surface thickening:** A **ribbon graph** $\Gamma = (H, \sigma_0, \sigma_1)$ consists of a finite set of half-edges $H$, a fixed-point-free involution $\sigma_1 : H \to H$ pairing half-edges into edges, and a permutation $\sigma_0 : H \to H$ whose cycles specify the cyclic (counterclockwise) ordering of half-edges incident to each vertex. Thickening vertices to oriented disks and edges to oriented strips produces a compact oriented surface $\Sigma_\Gamma$ with nonempty boundary (equivalently, a punctured surface) whose boundary components correspond to the cycles of $\sigma_\infty = \sigma_0^{-1} \sigma_1$ and which deformation-retracts onto $\Gamma$.

2. **Graded marked surface:** A **graded marked surface** $(\Sigma, M, \eta)$ consists of a compact oriented smooth $2$-manifold $\Sigma$ with nonempty boundary $\partial \Sigma$, a finite subset $M \subset \partial \Sigma$ of boundary stops (or marked intervals; taking $M = \emptyset$ gives an unstopped punctured surface), and a **line field** (grading structure) $\eta \in \Gamma(\mathbb P(T\Sigma))$—a smooth section of the real projectivized tangent bundle defining a $\mathbb Z$-grading on all graded arcs and curves in $\Sigma$.

3. **Full formal arc system:** A collection $\mathcal A = \{a_1, \dots, a_m\}$ of pairwise disjoint properly embedded arcs in $\Sigma$ with endpoints on $\partial \Sigma \setminus M$ is a **full formal arc system** (dual to a spanning ribbon graph $\Gamma$) if cutting $\Sigma$ along $\bigcup_i a_i$ decomposes $\Sigma$ into topological disks, each containing exactly one marked stop of $M$ (or one boundary component / puncture in the wrapped unstopped case).

## Depends on

- [Liouville domains and symplectic completion](../exact-and-wrapped-fukaya-categories/liouville-domain-and-symplectic-completion.md)
- [Exact, graded, and Spin Lagrangian branes](../exact-and-wrapped-fukaya-categories/exact-graded-and-spin-lagrangian-branes.md)

## Proof depends on

- [Liouville domains and symplectic completion](../exact-and-wrapped-fukaya-categories/liouville-domain-and-symplectic-completion.md)
- [Exact, graded, and Spin Lagrangian branes](../exact-and-wrapped-fukaya-categories/exact-graded-and-spin-lagrangian-branes.md)

## Sources

- R. C. Penner, *The decorated Teichmüller space of punctured surfaces*, Comm. Math. Phys. 113 (1987), 299–339, §2, [doi:10.1007/bf01223515](https://doi.org/10.1007/bf01223515).
- F. Haiden, L. Katzarkov, and M. Kontsevich, *Flat surfaces and stability structures*, Publ. Math. Inst. Hautes Études Sci. 126 (2017), 247–318, §3.2–3.4, [doi:10.1007/s10240-017-0095-y](https://doi.org/10.1007/s10240-017-0095-y).
- Y. Lekili and A. Polishchuk, *Derived equivalences of gentle algebras via Fukaya categories*, Math. Ann. 376 (2020), 187–225, §1–2, [doi:10.1007/s00208-019-01894-5](https://doi.org/10.1007/s00208-019-01894-5).
