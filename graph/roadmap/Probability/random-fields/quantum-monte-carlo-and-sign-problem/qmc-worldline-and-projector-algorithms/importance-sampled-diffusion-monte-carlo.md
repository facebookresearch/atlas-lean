# Importance-sampled diffusion Monte Carlo transformation

Multiplying the imaginary-time wavefunction $\psi(x, \tau)$ by a strictly positive guiding wavefunction $\psi_T(x)$ transforms the bare potential into the local energy $E_L(x) = (H\psi_T)/\psi_T$ and introduces a quantum drift velocity $\nabla \log \psi_T$, dramatically reducing branching variance.

Let $H = -\frac{1}{2}\Delta + V(x)$ on $\mathbb{R}^d$, let $\psi_T \in C^2(\mathbb{R}^d, (0, \infty))$ be a strictly positive trial (guiding) wavefunction, and define the **quantum drift velocity** and **local energy** by

$$
v_D(x) := \frac{\nabla \psi_T(x)}{\psi_T(x)} = \nabla \log \psi_T(x), \qquad E_L(x) := \frac{(H \psi_T)(x)}{\psi_T(x)} = -\frac{1}{2} \frac{\Delta \psi_T(x)}{\psi_T(x)} + V(x).
$$

If $\psi(x, \tau)$ solves the imaginary-time Schrödinger equation $\partial_\tau \psi = -(H - E_T)\psi$, then the **mixed distribution** $f(x, \tau) := \psi_T(x) \psi(x, \tau)$ satisfies the importance-sampled Fokker–Planck equation with branching

$$
\partial_\tau f(x, \tau) = \frac{1}{2} \Delta f(x, \tau) - \nabla \cdot \bigl(v_D(x) f(x, \tau)\bigr) - \bigl(E_L(x) - E_T\bigr) f(x, \tau).
$$

Because the branching rate depends only on $E_L(x) - E_T$, singularities of $V(x)$ that are canceled by $\psi_T$ (e.g., Kato cusp conditions) vanish from $E_L$, and when $\psi_T$ is an exact eigenstate with eigenvalue $E_0$, $E_L(x) \equiv E_0$ is constant and branching fluctuations vanish.

## Proof sketch

Compute $\frac{1}{2}\Delta(\psi_T \psi) - \nabla \cdot ((\nabla \log \psi_T) \psi_T \psi) = \frac{1}{2}(\psi \Delta \psi_T + 2 \nabla \psi_T \cdot \nabla \psi + \psi_T \Delta \psi) - (\psi \Delta \psi_T + \nabla \psi_T \cdot \nabla \psi) = \frac{1}{2} \psi_T \Delta \psi - \frac{1}{2} \psi \Delta \psi_T$. Adding $-(E_L - E_T)\psi_T \psi = (\frac{1}{2}\Delta \psi_T - V\psi_T + E_T \psi_T)\psi$ cancels $\frac{1}{2}\psi\Delta\psi_T$ and leaves $\psi_T(\frac{1}{2}\Delta - V + E_T)\psi = \psi_T \partial_\tau \psi = \partial_\tau f$.

## Depends on

- [Feynman–Kac branching random walk representation for diffusion Monte Carlo](feynman-kac-branching-random-walk-for-dmc.md)
- [Variational Monte Carlo local-energy estimator](variational-monte-carlo-local-energy-estimator.md)
- [Importance sampling is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Proof depends on

- [Feynman–Kac branching random walk representation for diffusion Monte Carlo](feynman-kac-branching-random-walk-for-dmc.md)
- [Variational Monte Carlo local-energy estimator](variational-monte-carlo-local-energy-estimator.md)

## Sources

- P. J. Reynolds, D. M. Ceperley, B. J. Alder, and W. A. Lester, *Fixed-node quantum Monte Carlo for molecules*, Journal of Chemical Physics 77(11) (1982), 5593–5603, §II.A–§II.B, [DOI:10.1063/1.443766](https://doi.org/10.1063/1.443766).
- D. M. Ceperley and B. J. Alder, *Ground state of the electron gas by a stochastic method*, Physical Review Letters 45(7) (1980), 566–569, [DOI:10.1103/PhysRevLett.45.566](https://doi.org/10.1103/PhysRevLett.45.566).
