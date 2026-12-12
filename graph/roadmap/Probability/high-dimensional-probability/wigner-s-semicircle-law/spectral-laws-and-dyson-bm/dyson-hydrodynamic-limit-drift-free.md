# Hydrodynamic limit of drift-free Dyson Brownian motion

Fix $\beta\ge1$ and put the drift-free, $N$-particle Dyson Brownian motions on a common probability space. Use diffusion coefficient $\sqrt{2/(\beta N)}$ and pair drift coefficient $1/N$, and deterministic initial configurations in the closed Weyl chamber. Write $L_N(t)$ for the empirical measure. Suppose $L_N(0)$ converges weakly to $\mu$ and

$$
\sup_{N\ge2}\int\log(1+x^2)\,L_N(0,dx)<\infty.
$$

For every fixed $T<\infty$, the paths converge almost surely in $C([0,T],\mathcal P(\mathbb R))$, uniformly in time for the weak topology on measures, to a deterministic path with $\mu_0=\mu$. The limit is the unique weakly continuous measure-valued path with initial law $\mu$ whose Cauchy transform $G_t(z)=\int (z-x)^{-1}\,\mu_t(dx)$ satisfies

$$
G_t(z)=G_0(z)-\int_0^t G_s(z)\partial_zG_s(z)\,ds,\qquad z\in\mathbb C\setminus\mathbb R.
$$

The limiting equation has no Ornstein–Uhlenbeck drift and no dependence on $\beta$.

## Depends on

- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md) (with the opposite sign for $G$)

## Proof depends on

- [Pathwise compactness of the empirical Dyson measures](dyson-log-moment-pathwise-compactness.md)
- [Finite Dyson evolution of the empirical Cauchy transform](dyson-empirical-cauchy-transform-evolution.md)
- [First Borel–Cantelli lemma for outer measures](../../../foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Stieltjes transforms and weak convergence](stieltjes-transform-weak-convergence-criterion.md)
- [Uniqueness of the complex Burgers evolution of Cauchy transforms](dyson-complex-burgers-uniqueness.md)

## Proof sketch

On the pathwise compactness event, consider any convergent subsequence. At each point of a fixed countable dense set of nonreal $z$, the martingale in the finite transform identity tends uniformly to zero almost surely by the summable second-moment bound. Take the intersection of these events. The second-derivative term vanishes since $|\partial_z^2G_N(s,z)|\le2|\operatorname{Im}z|^{-3}$. Along the subsequence, the Cauchy kernel and its first derivative are bounded continuous tests, so their integrals converge uniformly in time, and the product drift passes to the limit. Continuity in $z$ away from the real line extends the equation from the dense set to every nonreal $z$.

Every subsequential limit has the prescribed initial law and solves the same integral equation. The uniqueness result identifies them; compactness then gives convergence of the entire sequence. Since the initial measure and equation are deterministic, so is the unique limit. The compactness step uses the logarithmic Lyapunov function, not a uniform quadratic moment.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, [*An Introduction to Random Matrices*](https://doi.org/10.1017/CBO9780511801334), Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), §4.3, Proposition 4.3.10.
- S. Andraus and M. Katori, [*Characterizations of the hydrodynamic limit of the Dyson model*](https://arxiv.org/abs/1602.00449v1), RIMS Kôkyûroku Bessatsu B59 (2016), 157–173, Theorem I.1 and equations (1.1), (1.4)–(1.6), for the exact assumptions and normalization.
