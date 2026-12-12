# Brown's characterization of admissibility by recurrent diffusions

Brown showed that a generalized Bayes estimator of a normal mean is admissible exactly when an associated reversible diffusion, symmetric with respect to the marginal density, is recurrent.

**Theorem (Brown).** Let $X \sim N_p(\theta, I_p)$, squared error loss, and let $\pi$ be a (possibly improper) prior density on $\mathbb{R}^p$ with marginal density $m(x) = \int \varphi_p(x - \theta) \pi(\theta)\, d\theta$ finite everywhere, where $\varphi_p$ is the standard normal density, so that the generalized Bayes estimator is $\delta_\pi(x) = x + \nabla \log m(x)$. Assume $\|\nabla \log m\|$ is bounded. Then $\delta_\pi$ is admissible if and only if the diffusion on $\mathbb{R}^p$ with generator

$$
\mathcal{L} = \tfrac12 \Delta + \tfrac12 \nabla \log m \cdot \nabla = \frac{1}{2m}\nabla\cdot\bigl(m \nabla\bigr),
$$

which is reversible with respect to $m(x)\,dx$, is recurrent. If $\pi$ is spherically symmetric, this holds if and only if

$$
\int_1^\infty \frac{dr}{r^{p-1} \bar m(r)} = \infty, \qquad \bar m(r) = \text{the value of the radial function } m \text{ at radius } r .
$$

In particular $\delta_0(x) = x$ (flat prior, $m \equiv 1$) is admissible if and only if Brownian motion in $\mathbb{R}^p$ is recurrent, that is $p \le 2$.

## Expansion

The node decomposes into: Tweedie's formula $\delta_\pi = x + \nabla\log m$; the variational form of Blyth's method, in which the marginal-ratio energies of truncated priors are compared with capacity, that is, with Dirichlet energies $\int \|\nabla g\|^2 m\, dx$ of test functions $g$ equal to one on a ball and compactly supported; the equivalence between vanishing capacity of a ball for the Dirichlet form $\int\|\nabla g\|^2 m$ and recurrence of the diffusion it generates, which is the one with generator $\tfrac{1}{2m}\nabla\cdot(m\nabla)$ (a drift of $\nabla\log m$ without the factor one half would be reversible for $m^2$ and give a different criterion); and the radial scale-function test for spherically symmetric weights. Bounded $\nabla\log m$ ensures finite risk and well-posedness.

## Depends on

None.

## Proof depends on

- [Blyth's method for proving admissibility](blyth-method-for-admissibility.md)

## Sources

- L. D. Brown, "Admissible estimators, recurrent diffusions, and insoluble boundary value problems", *The Annals of Mathematical Statistics*, 1971, Sections 6 and 7, <https://doi.org/10.1214/aoms/1177693318>.
