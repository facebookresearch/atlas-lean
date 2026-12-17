# Uniqueness in law of stationary energy solutions to 1D stochastic Burgers and KPZ

Stationary energy solutions of the 1D stochastic Burgers equation with $\lambda \neq 0$ are unique in law and coincide with $(2\lambda)^{-1}\partial_x \log Z$, where $Z$ is the Cole–Hopf multiplicative stochastic heat solution, establishing universality across non-integrable particle models.

Let $\lambda \in \mathbb{R} \setminus \{0\}$ and let $(u_t)_{t \in [0, T]}$ be a stationary energy solution of $\partial_t u = \frac{1}{2}\partial_x^2 u + \lambda \partial_x(u^2) + \partial_x \xi$ on $\mathbb{R}$ (or on $\mathbb{T}^1$) with spatial white-noise stationary marginal $\mu$.

**Theorem (Gubinelli–Perkowski uniqueness in law of energy solutions).** The stationary energy solution $(u_t)_{t \in [0, T]}$ is **unique in law** in $C([0, T], \mathcal{S}'(\mathbb{R}))$. Specifically, letting $h_t$ be the spatial antiderivative solving the stationary KPZ equation $\partial_t h = \frac{1}{2}\partial_x^2 h + \lambda (\partial_x h)^2 + \xi$ ($\partial_x h = u$), the Cole–Hopf transform $Z_t := \exp(2\lambda h_t)$ is the unique mild solution of the multiplicative stochastic heat equation $\partial_t Z = \frac{1}{2}\partial_x^2 Z + 2\lambda Z \xi$, so

$$
u_t = \frac{1}{2\lambda}\, \partial_x \log Z_t
$$

in law. Consequently, for any conservative particle system whose rescaled equilibrium density fluctuation fields are tight and whose subsequential limit points are stationary energy solutions (for instance, via the second-order Boltzmann–Gibbs principle), the entire sequence converges in law to the stationary Cole–Hopf Burgers process.

## Depends on

- [Stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md)
- [Second-order Boltzmann–Gibbs principle and existence of energy solutions](second-order-boltzmann-gibbs-principle-and-energy-existence.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md)
- [Second-order Boltzmann–Gibbs principle and existence of energy solutions](second-order-boltzmann-gibbs-principle-and-energy-existence.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Expansion

Decompose the Gubinelli–Perkowski uniqueness theorem for energy solutions into four milestones:
1. **Kolmogorov backward equation in Wiener–Itô chaos:** solve the generator resolvent equation $(\mu_L - \mathcal{L}) \varphi = F$ for cylinder functionals $F$ of spatial white noise by decomposing $\mathcal{L} = \mathcal{L}_0 + \mathcal{A}_+ + \mathcal{A}_-$ on the Fock space $\bigoplus_{n \ge 0} \mathcal{H}_n$ (Gubinelli–Perkowski 2018, Sections 3–4).
2. **Graded sector condition and a priori $H^1$ resolvent bounds:** establish uniform energy control on finite-chaos Galerkin truncations $(\mu_L - \mathcal{L}_N) \varphi_N = F$ using the exact cancellation properties of the 1D Burgers nonlinearity (Section 5).
3. **Martingale problem uniqueness via approximate backward solutions:** apply Itô's formula for energy solutions to $\varphi_N(u_t)$ and pass to the limit $N \to \infty$ using the energy estimate to show all finite-dimensional distributions of $u$ match the Cole–Hopf semigroup (Section 6).
4. **Identification with $(2\lambda)^{-1}\partial_x \log Z$:** verify that the stationary Cole–Hopf process is an energy solution (Gonçalves–Jara Theorem 1.1) and therefore gives the unique law.

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Theorem 1.1 and Sections 3–6, [AMS](https://doi.org/10.1090/jams/889).
