# Random acceleration process (integrated Brownian motion)

The random acceleration process $X_t = x_0 + v_0 t + \int_0^t B_s\,ds$ is a $C^1$, non-Markovian $3/2$-self-similar Gaussian process whose phase-space pair $(X_t, v_0 + B_t)$ forms a degenerate two-dimensional Markov diffusion.

Let $(B_s)_{s \ge 0}$ be a standard real Brownian motion with continuous paths and $B_0 = 0$, and fix initial position $x_0 \in \mathbb{R}$ and initial velocity $v_0 \in \mathbb{R}$. The **random acceleration process** (or **integrated Brownian motion**) is the $C^1$ Gaussian process

$$
X_t = x_0 + v_0 t + \int_0^t B_s\,ds, \qquad V_t = v_0 + B_t \qquad (t \ge 0).
$$

For $x_0 = v_0 = 0$, $X$ is centered Gaussian with covariance

$$
\operatorname{Cov}(X_s, X_t) = \frac{s^2 (3t - s)}{6} \qquad (0 \le s \le t),
$$

and variance $\operatorname{Var}(X_t) = t^3 / 3$, so $X$ is $3/2$-self-similar. Its normalized Lamperti transform $Z_T = \sqrt{3}\,e^{-3T/2} X_{e^T}$ is a centered unit-variance stationary Gaussian process with strictly positive autocorrelation

$$
C(T) = \mathbb{E}[Z_0 Z_T] = \frac{3}{2} e^{-|T|/2} - \frac{1}{2} e^{-3|T|/2} > 0 \qquad (T \in \mathbb{R}).
$$

## Depends on

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Lamperti's correspondence for self-similar processes](lamperti-transform-for-self-similar-processes.md)

## Proof depends on

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Lamperti's correspondence for self-similar processes](lamperti-transform-for-self-similar-processes.md)

## Sources

- Ya. G. Sinai, *Distribution of some functionals of the integral of a random walk*, Theor. Math. Phys. 90(3) (1992), 219–241, [Springer](https://doi.org/10.1007/BF01036528).
- T. W. Burkhardt, *Semiflexible polymer in the half plane and statistics of the integral of a Brownian curve*, J. Phys. A: Math. Gen. 26(22) (1993), L1157–L1162, [IOP](https://doi.org/10.1088/0305-4470/26/22/005).
- A. J. Bray, S. N. Majumdar, and G. Schehr, *Persistence and first-passage properties in nonequilibrium systems*, Adv. Phys. 62(3) (2013), 225–361, Section 3.1, [Taylor & Francis](https://doi.org/10.1080/00018732.2013.803819).
