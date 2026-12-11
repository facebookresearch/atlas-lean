# Annealed invariance principle for diffusions in stationary random media

Averaged over both the stationary ergodic uniformly elliptic random environment and the driving Brownian motion, the diffusively rescaled trajectory $\varepsilon X_{t/\varepsilon^2}$ converges weakly to a non-degenerate Brownian motion with covariance $2 D_{\mathrm{eff}}$.

Let $(\Omega, \mathcal{F}, \mathbb{P}, (\tau_x)_{x \in \mathbb{R}^d})$ be a stationary ergodic uniformly elliptic random medium with $C^2$ conductivity field $a(\tau_x\omega)$ having uniformly bounded first and second derivatives and satisfying $\lambda I_d \le a(\omega) \le \Lambda I_d$ ($0 < \lambda \le \Lambda < \infty$), and let $(X_t)_{t \ge 0}$ be the divergence-form diffusion $dX_t = (\nabla \cdot a)(\tau_{X_t}\omega)\,dt + \sqrt{2 a(\tau_{X_t}\omega)}\,dW_t$ started at $X_0 = 0$. Let $D_{\mathrm{eff}}$ be the symmetric positive-definite homogenized diffusion tensor defined by the variational corrector problem.

**Theorem (Annealed stochastic homogenization).** Under the annealed probability measure $\mathbb{P} \otimes P_\omega$ (averaging first over the diffusion paths in environment $\omega$ and then over $\omega \sim \mathbb{P}$), for every finite horizon $T > 0$, as $\varepsilon \downarrow 0$ the rescaled process

$$
X^\varepsilon_t := \varepsilon X_{t/\varepsilon^2}, \qquad t \in [0, T],
$$

converges weakly in $C([0, T], \mathbb{R}^d)$ to $\sqrt{2 D_{\mathrm{eff}}} B_t$, where $B$ is a standard $d$-dimensional Brownian motion.

The proof writes the local drift $V(\eta_s) = (\nabla \cdot a)(\eta_s) = \sum_j D_j a_{\cdot j}(\eta_s)$ as an additive functional of the reversible environment process $\eta_s = \tau_{X_s}\omega$, verifies $V \in \mathcal{H}_{-1}$ via the uniform ellipticity bound $\|V\|_{-1}^2 \le \Lambda$, and applies the Kipnis–Varadhan invariance principle to identify the limiting covariance $2 D_{\mathrm{eff}}$.

## Depends on

- [Kipnis–Varadhan central limit theorem for reversible Markov processes](kipnis-varadhan-central-limit-theorem.md)
- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)

## Proof depends on

- [Kipnis–Varadhan central limit theorem for reversible Markov processes](kipnis-varadhan-central-limit-theorem.md)
- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)

## Sources

- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 9, Theorem 9.10 and Section 9.6, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
- H. Osada, *Homogenization of diffusion processes with random stationary coefficients*, in *Probability Theory and Mathematical Statistics*, Lecture Notes in Math. 1021, Springer (1983), 507–517, Theorem 1, [Springer](https://doi.org/10.1007/BFb0072946).
