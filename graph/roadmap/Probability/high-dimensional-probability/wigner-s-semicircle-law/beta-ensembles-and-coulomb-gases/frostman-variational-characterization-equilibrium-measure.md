# Frostman theorem and Euler–Lagrange characterization of the equilibrium measure

For every admissible external field $V$ on a closed set $\Sigma_0 \subseteq \mathbb{C}$, the weighted logarithmic energy $I_V$ has a unique minimizer $\mu_V$ with compact support and finite energy, uniquely characterized by the Frostman variational inequalities $U_{\mu_V}(x) + \frac{1}{2}V(x) \ge c_V$ quasi-everywhere on $\Sigma_0$ with equality on $\operatorname{supp}(\mu_V)$.

Let $\Sigma_0 \subseteq \mathbb{C}$ be closed of positive logarithmic capacity, and let $V : \Sigma_0 \to (-\infty, \infty]$ be an admissible external field. Let $U_\mu(x) = -\int \log|x - y|\, d\mu(y)$ be the logarithmic potential of $\mu \in \mathcal{P}(\Sigma_0)$. Then:

1. **Existence, uniqueness, and compact support:** There exists a unique probability measure $\mu_V \in \mathcal{P}(\Sigma_0)$ minimizing $I_V(\mu)$, its energy $I_V(\mu_V)$ is finite, and its support $S_V := \operatorname{supp}(\mu_V)$ is a compact subset of $\{x \in \Sigma_0 : V(x) < \infty\}$ of positive logarithmic capacity.
2. **Frostman (Euler–Lagrange) variational inequalities:** Set the modified Robin constant $c_V := I_V(\mu_V) - \frac{1}{2}\int V\, d\mu_V \in \mathbb{R}$. Then

    $$
    U_{\mu_V}(x) + \frac{1}{2} V(x) \ge c_V \quad \text{quasi-everywhere on } \Sigma_0,
    $$

    and

    $$
    U_{\mu_V}(x) + \frac{1}{2} V(x) \le c_V \quad \text{for every } x \in S_V,
    $$

    hence $U_{\mu_V}(x) + \frac{1}{2} V(x) = c_V$ quasi-everywhere on $S_V$ (everywhere on $S_V$ when $V$ is continuous). Here **quasi-everywhere** means outside a Borel set of zero logarithmic capacity.

3. **Uniqueness criterion:** Conversely, any compactly supported $\mu \in \mathcal{P}(\Sigma_0)$ of finite logarithmic energy satisfying $U_\mu + \frac{1}{2}V \ge C$ quasi-everywhere on $\Sigma_0$ and $U_\mu + \frac{1}{2}V \le C$ on $\operatorname{supp}(\mu)$ for some constant $C \in \mathbb{R}$ must equal $\mu_V$ (with $C = c_V$).

## Depends on

- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [Weighted logarithmic energy and equilibrium measure](weighted-logarithmic-energy-and-equilibrium-measure.md)

## Proof depends on

- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [The logarithmic potential recovers its measure](../spectral-laws-and-dyson-bm/laplacian-of-the-logarithmic-potential.md)
- [Weighted logarithmic energy and equilibrium measure](weighted-logarithmic-energy-and-equilibrium-measure.md)

## Sources

- E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Grundlehren der mathematischen Wissenschaften 316, Springer (1997), [Springer](https://doi.org/10.1007/978-3-662-03329-6), Chapter I, Theorem 1.3 and Theorem 3.3 (with $Q = V/2$).
- S. Serfaty, *Coulomb Gases and Ginzburg–Landau Vortices*, Zurich Lectures in Advanced Mathematics, European Mathematical Society (2015), [EMS](https://doi.org/10.4171/152), Chapter 2, Theorem 2.1.
