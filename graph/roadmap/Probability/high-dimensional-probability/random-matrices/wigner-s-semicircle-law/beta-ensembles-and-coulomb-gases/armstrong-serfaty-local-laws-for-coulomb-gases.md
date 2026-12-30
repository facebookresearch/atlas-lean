# Microscopic local laws for Coulomb gases at any temperature

**Theorem (Armstrong–Serfaty).** Let $\mathbb{P}_{N,\beta}$ be a $d$-dimensional ($d \ge 2$) Coulomb gas at any inverse temperature $\beta > 0$ with $C^{2,\alpha}$ potential $V$ whose equilibrium density $\mu_V$ is bounded above and below by positive constants on a compact subset $U \Subset \operatorname{int}(\Sigma)$. Then there exist constants $R_0(\beta) > 0$, $c > 0$, and $C(\beta) > 0$ such that for every cube $Q_R \subset N^{1/d} U$ of microscopic side length $R \ge R_0(\beta)$, the local electric energy $F_{Q_R}$ and local number discrepancy $D_{Q_R} := \sum_{i=1}^N \mathbf{1}_{N^{1/d} x_i \in Q_R} - \int_{Q_R} \mu_V(N^{-1/d} y)\, dy$ satisfy

$$
\mathbb{E}_{\mathbb{P}_{N,\beta}}\Bigl[\exp\bigl(c\, \beta\, F_{Q_R}\bigr)\Bigr] \le \exp\bigl(C(\beta) R^d\bigr), \qquad \mathbb{E}_{\mathbb{P}_{N,\beta}}\Bigl[\exp\bigl(c\, \beta\, R^{2 - d} D_{Q_R}^2\bigr)\Bigr] \le \exp\bigl(C(\beta) R^d\bigr),
$$

proving optimal-order local charge neutrality ($|D_{Q_R}| \lesssim R^{d - 1}$ in fluctuations) and electric-energy control down to the microscopic inter-particle scale $O(1)$ in blown-up coordinates (equivalently $O(N^{-1/d})$ in macroscopic coordinates).

## Expansion

A good expansion starts by checking the statement against the source at the locators below, with its assumptions on $V$ and $U$ and the definition of the local energy. This node is still to be broken
down; the expansion then states and links the subadditivity of the Neumann and Dirichlet local free energies on mesoscopic cubes,
screening with a quantitative boundary error, and the bootstrap of the exponential bounds from the macroscopic scale $R = N^{1/d}$ down to $R = R_0(\beta)$.

## Depends on

- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)

## Proof depends on

- [Leblé–Serfaty large deviation principle for Coulomb and Riesz gases](leble-serfaty-ldp-for-coulomb-gases.md)
- [Next-order free energy expansion for log, Coulomb, and Riesz gases](leble-serfaty-next-order-free-energy-expansion.md)

## Sources

- S. Armstrong and S. Serfaty, *Local laws and rigidity for Coulomb gases at any temperature*, Ann. Probab. 49 (2021), no. 1, 46–121, [DOI](https://doi.org/10.1214/20-AOP1445), Section 1, Theorem 1 and Corollary 1.2 (not read; unverified).
