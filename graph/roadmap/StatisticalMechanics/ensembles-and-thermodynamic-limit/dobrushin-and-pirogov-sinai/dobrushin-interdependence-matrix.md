# Dobrushin interdependence matrix and contraction constant

For a lattice Gibbs specification $\gamma$, the Dobrushin interdependence entry $C_{ij}(\gamma)$ measures the worst-case total-variation influence of spin $j$ on the single-site conditional law at site $i$, and $\alpha(\gamma) = \sup_i \sum_j C_{ij}(\gamma)$ is Dobrushin's constant.

Let $\gamma = (\gamma_\Lambda)_{\Lambda \Subset \mathbb{Z}^d}$ be a Gibbs specification on $\Omega = E^{\mathbb{Z}^d}$ (with standard Borel single-spin space $E$). For any two sites $i, j \in \mathbb{Z}^d$, the $(i, j)$ entry of the *Dobrushin interdependence matrix* $C(\gamma)$ is

$$
C_{ij}(\gamma) = \sup\big\{ d_{\mathrm{TV}}\big(\gamma^{i}_{\{i\}}(\cdot \mid \eta),\, \gamma^{i}_{\{i\}}(\cdot \mid \zeta)\big) : \eta, \zeta \in \Omega,\; \eta_k = \zeta_k \text{ for all } k \neq j \big\},
$$

where $\gamma^{i}_{\{i\}}(\cdot \mid \eta)$ is the law on $E$ of the spin at $i$ under $\gamma_{\{i\}}(\cdot \mid \eta)$ (the projection of the kernel to the coordinate $i$, as in Georgii §8.2), and $d_{\mathrm{TV}}(\mu, \nu) = \sup_A |\mu(A) - \nu(A)|$ is the total-variation distance in $[0, 1]$. Notice that $C_{ii}(\gamma) = 0$ because $\gamma_{\{i\}}(\cdot \mid \eta)$ depends only on $\eta_{\{i\}^c}$.

*Dobrushin's contraction constant* is

$$
\alpha(\gamma) = \sup_{i \in \mathbb{Z}^d} \sum_{j \in \mathbb{Z}^d} C_{ij}(\gamma) \in [0, +\infty].
$$

The specification $\gamma$ satisfies *Dobrushin's uniqueness condition* if $\alpha(\gamma) < 1$. Writing $\operatorname{osc}(\Phi_A) = \sup \Phi_A - \inf \Phi_A$, for a Gibbs specification with uniformly absolutely summable potential $\Phi$ at inverse temperature $\beta > 0$ the elementary bound

$$
C_{ij}(\gamma) \le \frac{\beta}{2} \sum_{A \ni i, j} \operatorname{osc}(\Phi_A)
$$

holds. Summing it over $j$ gives $\sum_j C_{ij}(\gamma) \le \frac{\beta}{2} \sum_{A \ni i} (\lvert A \rvert - 1) \operatorname{osc}(\Phi_A)$, so Dobrushin's condition holds at sufficiently high temperature ($\beta$ small) whenever $\sup_i \sum_{A \ni i} (\lvert A \rvert - 1) \operatorname{osc}(\Phi_A) < \infty$.

## Depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): single-site kernels $\gamma_{\{i\}}(\cdot \mid \eta)$ of a Gibbs specification
- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md): total-variation distance $d_{\mathrm{TV}}(\mu, \nu)$ between probability measures

## Proof depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): single-site kernel dependence on exterior spins
- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md): total-variation distance convention $d_{\mathrm{TV}}(\mu,\nu)$

## Sources

- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., De Gruyter, 2011, Chapter 8, §8.2, Eq. (8.8), [doi:10.1515/9783110250329](https://doi.org/10.1515/9783110250329).
- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, §6.5.2, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
