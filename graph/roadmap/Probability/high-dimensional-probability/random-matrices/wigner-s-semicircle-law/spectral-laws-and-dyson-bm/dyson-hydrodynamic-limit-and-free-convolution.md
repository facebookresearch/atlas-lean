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

The equation has no Ornstein–Uhlenbeck drift and does not depend on $\beta$.

## Depends on

- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)

## Proof depends on

- [Itô formula for the empirical measure of Dyson Brownian motion](ito-formula-for-dyson-empirical-measures.md)
- [Almost sure relative compactness of the empirical measures of Dyson Brownian motion](relative-compactness-of-dyson-empirical-measures.md)
- [Uniqueness for the complex Burgers equation among Cauchy transforms](uniqueness-for-the-burgers-equation-of-cauchy-transforms.md)
- [Stieltjes transforms and weak convergence](stieltjes-transform-weak-convergence-criterion.md)
- [First Borel–Cantelli lemma for outer measures](../../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Proof sketch

On the event of relative compactness take any convergent subsequence. For each point of a countable dense set of nonreal $z$, the martingale in the evolution equation of the empirical Cauchy transform tends to zero uniformly on $[0,T]$, almost surely, by its second-moment bound of order $N^{-2}$ and the Borel–Cantelli lemma. The term with the second derivative is of order $N^{-1}$. The kernel $(z-x)^{-1}$ and its derivative in $z$ are bounded continuous functions of $x$, so along the subsequence their integrals converge uniformly in time and the product in the drift passes to the limit. By continuity in $z$ the limit equation holds for every nonreal $z$.

So every subsequential limit starts at $\mu$ and solves the same equation. By the uniqueness result all of them agree, and relative compactness gives the convergence of the whole sequence. The limit is deterministic, as $\mu$ and the equation are.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Proposition 4.3.10.
- S. Andraus and M. Katori, [*Characterizations of the hydrodynamic limit of the Dyson model*](https://arxiv.org/abs/1602.00449v1), RIMS Kôkyûroku Bessatsu B59 (2016), 157–173, Theorem I.1 and (1.1), (1.4)–(1.6), which restates the proposition with this normalization.
