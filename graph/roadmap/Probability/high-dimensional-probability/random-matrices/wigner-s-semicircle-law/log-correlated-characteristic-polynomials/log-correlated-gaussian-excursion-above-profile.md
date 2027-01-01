# Excursion estimate above a regular profile for a 1D scale-invariant Gaussian field

In Madaule's one-dimensional scale-cutoff field, the probability of an excursion above a regular high profile is approximated by the integral of the profile against an exponential weight. The estimate is uniform over the profiles in the stated class.

Let $(X_t(x))_{t\ge0,\,x\in\mathbb R}$ be the continuous, centered Gaussian cutoff field with covariance

$$
\mathbb E[X_s(x)X_t(y)]=\int_0^{\min(s,t)} k(e^u(x-y))\,du,
$$

where $k$ is even, positive definite and $C^1$, $k(0)=1$, and $k$ vanishes outside $[-1,1]$. Set $Y_t(x)=X_t(x)-\sqrt{2}\,t$, $a_t=-3\log t/(2\sqrt{2})$, and $\kappa=1/(4\sqrt{2})$.

There is a constant $C_*>0$ depending on the kernel such that for every $R\ge1$ and error tolerance $\eta>0$ there are $l>0$ and $T_0>0$ with the following property. For every $t>T_0$ and every continuous positive profile $\rho$ on $[0,R]$ satisfying

$$
\kappa\log l<\min_{[0,R]}\rho,\qquad \max_{[0,R]}\rho<\log t,\qquad
|\rho(x)-\rho(y)|\le |x-y|^{1/3}\quad\text{if }0<|x-y|\le1/l,
$$

write $I(\rho)=\int_0^R \rho(x)e^{-\sqrt{2}\rho(x)}\,dx$. Then

$$
\left|\mathbb P\bigl(\exists x\in[0,R]:Y_t(x)\ge a_t+\rho(x)\bigr)-C_* I(\rho)\right|\le \eta I(\rho).
$$

## Depends on

- [Log-correlated Gaussian field](../../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)

## Proof depends on

- [Girsanov's theorem for bounded progressive drift](../../../../stochastic-calculus/it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md)

## Expansion

For fixed $x$, $X_t(x)$ is a standard Brownian motion in scale time. The proof uses a change of measure to remove the drift from the path at a candidate excursion point, then bounds the error from paths that do not stay below the early and late barriers. It localizes the spatial set of near-excursions around that point and estimates the contribution of the localized excursion volume. The localization and error estimates in Sections 4–6 give the uniform bound above; a one-point Gaussian tail alone does not yield it.

## Sources

- T. Madaule, *Maximum of a log-correlated Gaussian field*, Ann. Inst. Henri Poincaré Probab. Stat. 51 (2015), no. 4, 1369–1431, [DOI](https://doi.org/10.1214/14-AIHP633), Section 1.1 and Eq. (2.5) (scale cutoff and increments), Proposition 1.2 and Eqs. (1.11)–(1.13) (profile estimate), and Sections 4–6 (proof). [Manuscript, arXiv:1307.1365v3](https://arxiv.org/abs/1307.1365v3).
