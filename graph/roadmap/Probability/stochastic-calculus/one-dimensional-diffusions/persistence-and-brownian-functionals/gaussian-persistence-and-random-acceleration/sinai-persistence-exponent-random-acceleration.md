# Persistence exponent of the random acceleration process

For integrated Brownian motion started in the positive half-line or at the origin with positive velocity, the survival probability decays algebraically as $c(x_0, v_0)\,t^{-1/4}$, giving exact persistence exponent $\theta = 1/4$.

Let $(X_t, V_t)_{t \ge 0}$ be the random acceleration process $X_t = x_0 + v_0 t + \int_0^t B_s\,ds$, $V_t = v_0 + B_t$, with either $x_0 > 0$ and $v_0 \in \mathbb{R}$, or $x_0 = 0$ and $v_0 > 0$. Define the first hitting time of the nonpositive half-line by $T_0 = \inf\{t > 0 : X_t \le 0\}$.

**Exact $t^{-1/4}$ survival asymptotic.** There exists a strictly positive constant $c(x_0, v_0) > 0$ (characterized explicitly through McKean's half-line exit kernel) such that

$$
\mathbb{P}_{(x_0, v_0)}(T_0 > t) \sim c(x_0, v_0)\,t^{-1/4} \qquad (t \to \infty).
$$

**Persistence exponent.** In logarithmic time, the persistence exponent of the Lamperti-transformed integrated Brownian motion $Z_T = \sqrt{3}\,e^{-3T/2} X_{e^T}$ is exactly

$$
\theta = -\lim_{T \to \infty} \frac{1}{T} \ln \mathbb{P}\!\left(\inf_{0 \le u \le T} Z_u > 0\right) = \frac{1}{4}.
$$

## Depends on

- [Random acceleration process (integrated Brownian motion)](random-acceleration-process-integrated-brownian-motion.md)
- [Persistence probability and persistence exponent of Gaussian processes](stationary-gaussian-persistence-exponent.md)

## Proof depends on

- [Random acceleration process (integrated Brownian motion)](random-acceleration-process-integrated-brownian-motion.md)
- [Strong Markov property of Brownian motion](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)

## Sources

- H. P. McKean, *A winding problem for a resonator driven by a white noise*, J. Math. Kyoto Univ. 2(2) (1963), 227–235, [Project Euclid](https://doi.org/10.1215/kjm/1250524936).
- Ya. G. Sinai, *Distribution of some functionals of the integral of a random walk*, Theor. Math. Phys. 90(3) (1992), 219–241, [Springer](https://doi.org/10.1007/BF01036528).
- Y. Isozaki and S. Watanabe, *An asymptotic formula for the Kolmogorov diffusion and a refinement of Sinai's estimates for the integral of Brownian motion*, Proc. Japan Acad. Ser. A 70(9) (1994), 271–276, [Project Euclid](https://doi.org/10.3792/pjaa.70.271).
- F. Aurzada and T. Simon, *Persistence probabilities and exponents*, in *Lévy Matters V*, Lecture Notes in Mathematics 2149, Springer (2015), 183–224, Section 3.2, [Springer](https://doi.org/10.1007/978-3-319-23138-9_3).
