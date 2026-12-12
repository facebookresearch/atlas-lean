# Horodecki: positive maps characterize separability, and PPT suffices in $2 \times 2$ and $2 \times 3$

The Horodeckis proved that a bipartite state is separable if and only if it stays positive under every positive map applied to one subsystem, and deduced that in dimensions $2 \times 2$ and $2 \times 3$ a state is separable exactly when its partial transpose is positive semidefinite.

**Theorem (Horodecki–Horodecki–Horodecki, 1996).** Let $\rho$ be a density operator on $\mathbb{C}^m \otimes \mathbb{C}^n$. Then $\rho$ is separable (a convex combination of product states) if and only if $(\mathrm{id}_m \otimes \Lambda)(\rho) \ge 0$ for every positive linear map $\Lambda : M_n(\mathbb{C}) \to M_m(\mathbb{C})$. Consequently, if $(m, n) \in \{(2, 2), (2, 3), (3, 2)\}$, then $\rho$ is separable if and only if its partial transpose $(\mathrm{id} \otimes T)(\rho)$ is positive semidefinite.

## Expansion

Separable states form a closed convex set, so a non-separable $\rho$ is separated from it by an entanglement witness $W$ with $\mathrm{tr}(W\rho) < 0$ and $\mathrm{tr}(W\sigma) \ge 0$ for all separable $\sigma$; the Jamiołkowski isomorphism turns $W$ into a positive map $\Lambda$ with $(\mathrm{id} \otimes \Lambda)(\rho) \not\ge 0$. In low dimensions, Størmer and Woronowicz showed that every positive map $M_2 \to M_2$ or $M_2 \to M_3$ (and $M_3 \to M_2$) is decomposable, $\Lambda = \Lambda_1 + \Lambda_2 \circ T$ with $\Lambda_1, \Lambda_2$ completely positive, so positivity of the partial transpose implies positivity under all positive maps.

Key unstated prerequisites needed before this node is ready for formalization:

- Separable states and the Hahn–Banach separation theorem for closed convex sets of matrices.
- The Choi–Jamiołkowski correspondence between block-positive operators and positive maps.
- The Størmer–Woronowicz decomposability of positive maps in dimensions $2 \times 2$ and $2 \times 3$.

## Depends on

- [Peres PPT necessary condition](../peres-ppt-necessary-condition.md)
- [Separable states: convexity, entangled mixed states and Schmidt rank one](../remaining-clauses-of-separable-states.md)

## Proof depends on

- [Peres PPT necessary condition](../peres-ppt-necessary-condition.md)
- [Separable states: convexity, entangled mixed states and Schmidt rank one](../remaining-clauses-of-separable-states.md)

## Sources

- M. Horodecki, P. Horodecki and R. Horodecki, “Separability of mixed states: necessary and sufficient conditions”, *Physics Letters A* 223(1-2) (1996), 1–8, [doi:10.1016/s0375-9601(96)00706-2](https://doi.org/10.1016/s0375-9601(96)00706-2) (main theorems of the paper).
