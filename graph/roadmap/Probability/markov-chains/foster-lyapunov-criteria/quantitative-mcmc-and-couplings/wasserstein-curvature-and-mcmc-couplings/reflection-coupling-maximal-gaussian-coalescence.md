# Exact coalescence probability of reflection-coupled Gaussians

The reflection-maximal coupling of $\mathcal{N}(\mu_1, \sigma^2 I_d)$ and $\mathcal{N}(\mu_2, \sigma^2 I_d)$ has exact marginal laws, achieves the maximal coalescence probability $1 - \|\mathcal{N}(\mu_1, \sigma^2 I_d) - \mathcal{N}(\mu_2, \sigma^2 I_d)\|_{\mathrm{TV}}$, and keeps the non-coalesced difference collinear with the unit separation vector $e$.

Let $\mu_1, \mu_2 \in \mathbb{R}^d$ ($d \ge 1$), $\sigma > 0$, and let $(X, Y)$ be the reflection-maximal coupling of $\mathcal{N}(\mu_1, \sigma^2 I_d)$ and $\mathcal{N}(\mu_2, \sigma^2 I_d)$. Write $r = \|\mu_1 - \mu_2\|_2$.

1. (Exact marginals) $X \sim \mathcal{N}(\mu_1, \sigma^2 I_d)$ and $Y \sim \mathcal{N}(\mu_2, \sigma^2 I_d)$.
2. (Maximal coalescence) The coupling meets with probability

$$
\mathbb{P}(X = Y) = 1 - \|\mathcal{N}(\mu_1, \sigma^2 I_d) - \mathcal{N}(\mu_2, \sigma^2 I_d)\|_{\mathrm{TV}}.
$$

3. (One-dimensional separation) Conditional on $X \ne Y$, the displacement $X - Y$ is collinear with $e = (\mu_1 - \mu_2)/r$ whenever $r > 0$, with $X - Y = (r + 2\sigma \langle e, \xi \rangle) e$, where $\xi = (X - \mu_1)/\sigma \sim \mathcal{N}(0, I_d)$ is the noise of the construction.

## Depends on

- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)
- [General-state maximal coupling construction](general-state-maximal-coupling-construction.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Reflection coupling of isotropic Gaussian proposals](reflection-coupling-for-gaussian-proposals.md)
- [General-state maximal coupling construction](general-state-maximal-coupling-construction.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Annals of Applied Probability 30(3) (2020), 1209–1250, §2.3.2, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528).
- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §4.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
