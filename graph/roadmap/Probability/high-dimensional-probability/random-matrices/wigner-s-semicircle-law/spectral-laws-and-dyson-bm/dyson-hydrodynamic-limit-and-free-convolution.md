# Hydrodynamic limit of Dyson Brownian motion

As $N \to \infty$, the empirical eigenvalue measure of Dyson Brownian motion converges almost surely to a deterministic measure-valued process whose Cauchy transform solves the complex Burgers equation.

Fix $\beta \ge 1$ and $T < \infty$. Let $\lambda^{(N)}(0) = (\lambda_1^{(N)}(0), \dots, \lambda_N^{(N)}(0)) \in \overline{\Delta_N}$ be initial configurations with

$$
C_0 := \sup_{N} \frac{1}{N}\sum_{i=1}^N \log\bigl(\lambda_i^{(N)}(0)^2 + 1\bigr) < \infty,
$$

whose empirical measures $L_N(0) = N^{-1}\sum_{i=1}^N \delta_{\lambda_i^{(N)}(0)}$ converge weakly to a probability measure $\mu$ on $\mathbb{R}$. Let $\lambda^{(N)}(t)$ be the Dyson Brownian motion with initial condition $\lambda^{(N)}(0)$ and $L_N(t) = N^{-1}\sum_{i=1}^N \delta_{\lambda_i^{(N)}(t)}$. Then $(L_N(t))_{t \in [0, T]}$ converges almost surely in $C([0, T], M_1(\mathbb{R}))$. Its limit is the unique measure-valued process $(\mu_t)_{t \in [0, T]}$ with $\mu_0 = \mu$ whose Cauchy transform $G_t(z) = \int (z - x)^{-1}\, d\mu_t(x)$ satisfies

$$
G_t(z) = G_0(z) - \int_0^t G_s(z)\, \partial_z G_s(z)\, ds, \qquad z \in \mathbb{C} \setminus \mathbb{R}.
$$

## Depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Stieltjes inversion formula](stieltjes-perron-inversion-and-weak-convergence.md)
- [Stieltjes transforms and weak convergence](stieltjes-transform-weak-convergence-criterion.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)

## Expansion

Decompose the hydrodynamic limit into three steps following Anderson–Guionnet–Zeitouni Section 4.3:
1. **Itô formula for empirical Cauchy transforms:** apply Itô's formula to $G_t^{(N)}(z) = N^{-1} \sum_i (z - \lambda_i(t))^{-1}$ to isolate the Burgers drift $-G_t^{(N)}(z) \partial_z G_t^{(N)}(z)$, the $O(N^{-1})$ vanishing correction, and an $O(N^{-1/2})$ martingale.
2. **Tightness in $C([0, T], \mathcal{P}(\mathbb{R}))$:** bound the martingale via BDG/Doob and control high-energy tails of $\mu_t^{(N)}$ using the Lyapunov function $\sum \lambda_i^2$.
3. **Uniqueness:** show that the integral equation for $G_t$ with $G_0$ given has at most one solution among Cauchy transforms of measure-valued processes.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Proposition 4.3.10.
