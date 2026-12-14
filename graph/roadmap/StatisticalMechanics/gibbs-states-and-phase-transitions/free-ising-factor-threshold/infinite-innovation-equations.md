# Infinite innovation equations for free Ising observations

In the planted observation law $X_v(t)=t\sigma_v+B_v(t)$, assume $d\ge3$ and $0<\theta=\tanh\beta\le(d-1)^{-1/2}$. Define

$$
W_v(t)=X_v(t)-\int_0^t m_v(s)\,ds.
$$

Every finite subvector of $(W_v)$ is standard vector Brownian motion in both the raw observation filtration and its usual augmentation; in particular, $W$ has product Wiener law. The posterior means have continuous versions starting at zero and satisfy

$$
m_v(t)=\sum_u\int_0^t C_{vu}(s)\,dW_u(s).
$$

The site and component fields have jointly Borel, progressively measurable versions that are continuous almost surely and retain component locality. With $A_v=\sum_uc_{vu}^2$, the site field satisfies

$$
h_v(t)=\sum_u\int_0^t c_{vu}(s)\,dW_u(s)
       +\int_0^t m_v(s)A_v(s)\,ds.
$$

The Brownian sums converge along every finite-set exhaustion in maximal $L^2$ on each finite time interval, and the drift is locally absolutely integrable almost surely and in expectation.

## Depends on

- [Posterior fields and response coefficients for free Ising observations](posterior-fields-and-response-coefficients.md)
- [Time-integrable response rows for free Ising posterior fields](time-integrable-response-rows.md)

## Sources

- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [Section 4 and Proposition 4.1, pp. 13–21](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
