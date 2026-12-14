# Persistence exponents for fractional Brownian motion and non-Markovian Gaussian fields

Fractional Brownian motion of Hurst index $H \in (0, 1)$ has exact persistence exponent $\theta = 1 - H$, while general stationary Gaussian processes with nonnegative correlations satisfy rigorous persistence continuity and spectral-measure criteria.

**Molchan's theorem for fractional Brownian motion.** Let $(B_t^H)_{t \ge 0}$ be a standard fractional Brownian motion with Hurst parameter $H \in (0, 1)$ and covariance $\mathbb{E}[B_s^H B_t^H] = \frac{1}{2}(s^{2H} + t^{2H} - |t - s|^{2H})$. Then for every $x_0 > 0$,

$$
\lim_{T \to \infty} \frac{\ln \mathbb{P}\bigl(\sup_{0 \le t \le T} B_t^H < x_0\bigr)}{\ln T} = -(1 - H),
$$

so the persistence exponent of $B^H$ is exactly $\theta(H) = 1 - H$ (recovering $\theta(1/2) = 1/2$ for Brownian motion).

**Dembo–Mukherjee continuity of persistence exponents.** Let $(C_n)_{n \ge 1}$ and $C$ be continuous nonnegative correlation functions of centered unit-variance stationary Gaussian processes on $\mathbb{R}$ with $C_n(t) \to C(t)$ uniformly on compact sets, uniform integrability of tails ($\sup_n \int_M^{\infty} C_n(t)\,dt \to 0$ as $M \to \infty$), and a spectral density of $C$ strictly positive near the origin. Then the persistence exponents satisfy $\theta(C_n) \to \theta(C) \in (0, \infty)$, yielding rigorous bounds for the $d$-dimensional heat-equation persistence correlation $C_d(T) = (\operatorname{sech}(T/2))^{d/2}$.

## Depends on

- [Persistence probability and persistence exponent of Gaussian processes](stationary-gaussian-persistence-exponent.md)
- [Slepian's comparison inequality and existence of the persistence exponent](slepian-comparison-inequality-for-gaussian-persistence.md)
- [Lamperti's correspondence for self-similar processes](lamperti-transform-for-self-similar-processes.md)

## Proof depends on

- [Slepian's comparison inequality and existence of the persistence exponent](slepian-comparison-inequality-for-gaussian-persistence.md)
- [Lamperti's correspondence for self-similar processes](lamperti-transform-for-self-similar-processes.md)

## Expansion

Decompose into separate nodes:

1. Definition and existence of fractional Brownian motion $(B_t^H)_{t \ge 0}$ for $H \in (0, 1)$ via Kolmogorov continuity on the covariance $\frac{1}{2}(s^{2H} + t^{2H} - |t - s|^{2H})$.
2. Molchan's upper and lower bounds for $\mathbb{P}(\sup_{0 \le t \le T} B_t^H < 1)$ using the time-reversal / self-similarity scaling identity and the expectation of the maximum on $[0, 1]$.
3. Newell–Rosenblatt upper and lower persistence bounds for stationary Gaussian processes with $C(t) \ge 0$ and $\int_0^{\infty} C(t)\,dt < \infty$.
4. Continuity of $\theta(C)$ with respect to correlation perturbations and explicit Slepian comparison bounds for the $d$-dimensional diffusion-equation persistence correlation $(\operatorname{sech}(T/2))^{d/2}$.

## Sources

- G. M. Molchan, *Maximum of a fractional Brownian motion: probabilities of small values*, Commun. Math. Phys. 205 (1999), 97–111, Theorem 1, [Springer](https://doi.org/10.1007/s002200050669).
- G. F. Newell and M. Rosenblatt, *Zero crossing probabilities for Gaussian stationary processes*, Ann. Math. Statist. 33(4) (1962), 1306–1313, [Project Euclid](https://doi.org/10.1214/aoms/1177704363).
- A. Dembo and S. Mukherjee, *No zero-crossings for random polynomials and the heat equation*, Ann. Probab. 43(1) (2015), 85–118, Theorem 1.6, [Project Euclid](https://doi.org/10.1214/13-AOP878).
- F. Aurzada and T. Simon, *Persistence probabilities and exponents*, in *Lévy Matters V*, Lecture Notes in Mathematics 2149, Springer (2015), 183–224, Sections 2–4, [Springer](https://doi.org/10.1007/978-3-319-23138-9_3).
