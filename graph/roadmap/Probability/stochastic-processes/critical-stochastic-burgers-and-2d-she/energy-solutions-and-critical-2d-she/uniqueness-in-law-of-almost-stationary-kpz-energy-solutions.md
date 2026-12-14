# Uniqueness in law of almost-stationary energy solutions to the KPZ equation

Almost-stationary energy solutions of the one-dimensional Kardar–Parisi–Zhang equation are unique in law and equal the Cole–Hopf solution plus a deterministic linear drift.

Let $\lambda \in \mathbb{R} \setminus \{0\}$, let $W$ be space-time white noise, and let $\chi \in \mathcal{S}'(\mathbb{R})$ be random initial data whose spatial derivative is white noise. Consider

$$
dh_t = \Delta h_t\,dt
+ \lambda\left((\partial_x h_t)^2 - \infty\right)dt
+ \sqrt{2}\,dW_t,
\qquad h_0 = \chi.
$$

**Theorem (uniqueness of almost-stationary KPZ energy solutions).** The strong almost-stationary solution is unique up to indistinguishability and satisfies

$$
h_t = \lambda^{-1}\log Z_t + \frac{\lambda^3}{12}t,
$$

where $Z$ is the unique solution of the linear multiplicative stochastic heat equation

$$
dZ_t = \Delta Z_t\,dt + \sqrt{2}\lambda Z_t\,dW_t,
\qquad Z_0 = e^{\lambda\chi}.
$$

Consequently, any two almost-stationary energy solutions whose initial field has law $\operatorname{law}(\chi)$ have the same law. The deterministic drift shows that the energy solution is not itself the Cole–Hopf height $\lambda^{-1}\log Z$, although the two heights have the same spatial derivative.

## Depends on

- [Controlled processes and energy-solution notions for stochastic Burgers and KPZ](controlled-processes-and-energy-solution-notions.md)
- [Uniqueness in law of stationary energy solutions to the stochastic Burgers equation](uniqueness-in-law-of-stationary-burgers-energy-solutions.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Uniqueness in law of stationary energy solutions to the stochastic Burgers equation](uniqueness-in-law-of-stationary-burgers-energy-solutions.md)
- [Mollified Cole–Hopf map from stationary Burgers solutions to the stochastic heat equation](mollified-cole-hopf-map-from-burgers-to-the-stochastic-heat-equation.md)

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Theorem 2.10 and Remark 2.11, [AMS](https://doi.org/10.1090/jams/889).
