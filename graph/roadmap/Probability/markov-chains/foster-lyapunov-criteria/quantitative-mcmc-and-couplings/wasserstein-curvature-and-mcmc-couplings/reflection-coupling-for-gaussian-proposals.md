# Reflection coupling of isotropic Gaussian proposals

The reflection coupling of two isotropic Gaussian proposals $\mathcal{N}(\mu_1, \sigma^2 I_d)$ and $\mathcal{N}(\mu_2, \sigma^2 I_d)$ reflects the noise increment across the hyperplane orthogonal to $\mu_1 - \mu_2$ whenever the two proposals do not coalesce.

Let $\mu_1, \mu_2 \in \mathbb{R}^d$ ($d \ge 1$) and let $\sigma > 0$. If $\mu_1 = \mu_2$, define the coupled pair $(X, Y)$ synchronously by drawing $\xi \sim \mathcal{N}(0, I_d)$ and setting $X = Y = \mu_1 + \sigma \xi$. If $\mu_1 \ne \mu_2$, define the unit separation vector and normalized displacement

$$
e := \frac{\mu_1 - \mu_2}{\|\mu_1 - \mu_2\|_2}, \qquad z := \frac{\mu_1 - \mu_2}{\sigma}.
$$

Draw $\xi \sim \mathcal{N}(0, I_d)$ and an independent $U \sim \mathrm{Unif}[0, 1]$, and denote the standard normal density on $\mathbb{R}^d$ by $\varphi_d$. Set $X = \mu_1 + \sigma \xi$, and define the **reflection-maximal coupling** (reflection coupling with coalescence) $Y$ by:

- if $\varphi_d(\xi) \, U \le \varphi_d(\xi + z)$, set $Y = X = \mu_2 + \sigma(\xi + z)$ (coalescence);
- otherwise, set $Y = \mu_2 + \sigma \, (I_d - 2 e e^\top) \xi$ (Householder reflection across $e^\perp$).

The pure **reflection coupling** without the coalescence test sets $Y = \mu_2 + \sigma(I_d - 2 e e^\top)\xi$ unconditionally, which aligns the two proposals in all $(d - 1)$ orthogonal directions and opposes them along $e$.

## Depends on

- [Coupling of two probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)
- [General-state maximal coupling construction](general-state-maximal-coupling-construction.md)

## Proof depends on

- [Coupling of two probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)
- [General-state maximal coupling construction](general-state-maximal-coupling-construction.md)

## Sources

- N. Bou-Rabee, A. Eberle, and R. Zimmer, *Coupling and convergence for Hamiltonian Monte Carlo*, Annals of Applied Probability 30(3) (2020), 1209–1250, §2.1, [DOI:10.1214/19-AAP1528](https://doi.org/10.1214/19-AAP1528).
- A. Eberle, *Reflection couplings and contraction rates for diffusions*, Probability Theory and Related Fields 166 (2016), 851–886, §2, [DOI:10.1007/s00440-015-0673-1](https://doi.org/10.1007/s00440-015-0673-1).
- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §4.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
