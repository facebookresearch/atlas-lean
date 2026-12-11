# Second-order Boltzmann–Gibbs principle and existence of energy solutions

For stationary 1D weakly asymmetric conservative particle systems at diffusive scaling $n^2 t$ with asymmetry $n^{-1/2}$, the second-order Boltzmann–Gibbs principle replaces centered quadratic currents by squared moving-frame mesoscopic density fluctuations, proving tightness and existence of stationary energy solutions.

Consider a stationary one-dimensional weakly asymmetric exclusion process $\eta^n_t$ on $\mathbb{Z}$ with asymmetry of order $n^{-1/2}$ sped up by $n^2$ in equilibrium $\nu_\rho$ ($\rho \in (0, 1)$), and define the moving-frame density fluctuation field

$$
\mathcal{Y}^n_t(G) := \frac{1}{\sqrt{n}} \sum_{x \in \mathbb{Z}} \bigl(\eta^n_t(x) - \rho\bigr)\, G\!\left(\frac{x - c_n t}{n}\right), \qquad G \in \mathcal{S}(\mathbb{R}),
$$

where $c_n$ is the characteristic velocity (vanishing at $\rho = 1/2$ for WASEP). For a local function $f$ with $\psi(\rho) := \int f\,d\nu_\rho = 0$ and $\psi'(\rho) = 0$, set $\mathcal{A}^n_t(G) := \int_0^t \sum_{x \in \mathbb{Z}} \tau_x f(\eta^n_s)\,\nabla^n_x G\,ds$ with $\nabla^n_x G := n\bigl(G(\frac{x+1}{n}) - G(\frac{x}{n})\bigr)$, and let $\iota_\varepsilon(x)(y) := \varepsilon^{-1}\mathbf{1}_{[x, x+\varepsilon)}(y)$ be the box indicator of width $\varepsilon > 0$ anchored at $x$.

**Theorem (Gonçalves–Jara second-order Boltzmann–Gibbs principle and existence).** Under finite-box spectral gap ($\sim \ell^{-2}$) and canonical equivalence of ensembles:

1. *(Second-order Boltzmann–Gibbs principle.)* For every $G \in \mathcal{S}(\mathbb{R})$ and $t > 0$,

$$
\lim_{\varepsilon \downarrow 0} \limsup_{n \to \infty} \mathbb{E}_{\nu_\rho}\!\left[\left(\mathcal{A}^n_t(G) - \frac{\psi''(\rho)}{2} \int_0^t \sum_{x \in \varepsilon \mathbb{Z}} \mathcal{Y}^n_s\bigl(\iota_\varepsilon(x)\bigr)^2 \bigl(G(x + \varepsilon) - G(x)\bigr)\, ds\right)^2\right] = 0.
$$

2. *(Tightness and existence of energy solutions.)* The sequence $(\mathcal{Y}^n_t)_{t \in [0, T]}$ is tight in the Skorokhod space $D([0, T], \mathcal{S}'(\mathbb{R}))$, and every limit point is a stationary energy solution of the 1D stochastic Burgers equation.

## Depends on

- [Stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md)
- [Itô trick and Kipnis–Varadhan $H_{-1}$ bound for stationary processes](ito-trick-and-generator-resolvent-equation.md)

## Proof depends on

- [Stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md)
- [Itô trick and Kipnis–Varadhan $H_{-1}$ bound for stationary processes](ito-trick-and-generator-resolvent-equation.md)

## Sources

- P. Gonçalves and M. Jara, *Nonlinear fluctuations of weakly asymmetric interacting particle systems*, Arch. Ration. Mech. Anal. 212 (2014), 597–644, Theorem 1 and Theorem 2 (Section 3), [Springer](https://doi.org/10.1007/s00205-013-0693-x).
