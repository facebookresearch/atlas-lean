# Quenched invariance principle in stationary ergodic random media

For almost every realization $\omega$ of a uniformly elliptic stationary ergodic random medium, the diffusively rescaled diffusion $\varepsilon X_{t/\varepsilon^2}$ converges weakly under the quenched path measure $P_\omega$ to the deterministic homogenized Brownian motion $\sqrt{2 D_{\mathrm{eff}}} B_t$.

Let $(\Omega, \mathcal{F}, \mathbb{P}, (\tau_x)_{x \in \mathbb{R}^d})$ be a stationary ergodic uniformly elliptic random medium with $C^2$ conductivity field $a(\tau_x\omega)$ having uniformly bounded first and second derivatives and satisfying $\lambda I_d \le a(\omega) \le \Lambda I_d$ ($0 < \lambda \le \Lambda < \infty$). For each standard basis vector $e_i$ ($1 \le i \le d$), let $\chi_i(\omega, x)$ be the scalar harmonic corrector (the unique path-integral primitive of the stationary potential field $\Phi_{e_i}(\tau_x \omega)$ with $\chi_i(\omega, 0) = 0$) satisfying $\nabla \cdot \bigl(a(\tau_x\omega)(e_i + \nabla_x \chi_i(\omega, x))\bigr) = 0$, and assemble the vector corrector $\chi(\omega, x) := (\chi_1(\omega, x), \dots, \chi_d(\omega, x)) \in \mathbb{R}^d$.

**Theorem (Quenched stochastic homogenization for diffusions).** There exists a shift-invariant event $\Omega_0 \in \mathcal{F}$ with $\mathbb{P}(\Omega_0) = 1$ such that for every $\omega \in \Omega_0$:

1. the vector corrector $\chi(\omega, \cdot)$ is sublinear at large scales: for every $R > 0$,

$$
\lim_{\varepsilon \downarrow 0} \varepsilon \sup_{|x| \le R/\varepsilon} |\chi(\omega, x)| = 0;
$$

2. for every finite horizon $T > 0$, under the quenched diffusion law $P_\omega$ (with fixed environment $\omega$ and $X_0 = 0$), the rescaled path $(\varepsilon X_{t/\varepsilon^2})_{t \in [0, T]}$ converges weakly in $C([0, T], \mathbb{R}^d)$ to $(\sqrt{2 D_{\mathrm{eff}}} B_t)_{t \in [0, T]}$.

## Depends on

- [Annealed invariance principle for diffusions in stationary random media](annealed-homogenization-in-stationary-random-media.md)
- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)

## Proof depends on

- [Annealed invariance principle for diffusions in stationary random media](annealed-homogenization-in-stationary-random-media.md)
- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)

## Expansion

Break down the quenched invariance principle for diffusions into four concrete milestones:
1. **Path-integral construction of the harmonic corrector:** integrate each curl-free stationary field $\Phi_{e_i} \in L^2_{\mathrm{pot}}(\mathbb{P})$ into a cocycle $\chi_i(\omega, x)$ satisfying $\chi_i(\omega, x + y) - \chi_i(\omega, x) = \chi_i(\tau_x\omega, y)$ and $\mathcal{L}_\omega(x_i + \chi_i) = 0$.
2. **Sublinear growth in $L^2$ and pointwise Moser/Nash–Aronson control:** combine the spatial Birkhoff ergodic theorem for $\nabla \chi$ with De Giorgi–Nash–Moser Hölder and Harnack estimates for uniformly elliptic divergence-form operators to upgrade $L^2$-average sublinearity to uniform sublinearity $\varepsilon \sup_{|x| \le R/\varepsilon} |\chi(\omega, x)| \to 0$ $\mathbb{P}$-a.s.
3. **Quenched martingale CLT for harmonic coordinates:** apply the Lindeberg–Feller martingale functional CLT to the $P_\omega$-martingale $M_t = X_t + \chi(\omega, X_t)$, using the ergodic theorem along the environment process $\eta_t = \tau_{X_t}\omega$ to prove $\mathbb{P}$-a.s. convergence of $\varepsilon^2 \langle M \rangle_{t/\varepsilon^2} \to 2 t D_{\mathrm{eff}}$.
4. **Control of the corrector error:** combine the uniform sublinearity of $\chi$ with quenched Nash–Aronson heat-kernel exit-probability bounds for $X_t$ to conclude that $\sup_{0 \le t \le T} \varepsilon |\chi(\omega, X_{t/\varepsilon^2})| \to 0$ in $P_\omega$-probability for $\mathbb{P}$-a.e. $\omega$.

## Sources

- H. Osada, *Homogenization of diffusion processes with random stationary coefficients*, in *Probability Theory and Mathematical Statistics*, Lecture Notes in Math. 1021, Springer (1983), 507–517, Theorem 1 and Section 3, [Springer](https://doi.org/10.1007/BFb0072946).
- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 9, Section 9.7, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
