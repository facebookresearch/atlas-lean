# Doob-Meyer decomposition theorem

A right-continuous submartingale of class (D) is uniquely the sum of a uniformly integrable martingale and a predictable increasing process that starts at zero.

**Theorem (Doob–Meyer decomposition).** Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\Pr)$ satisfy the usual conditions and let $X$ be a right-continuous $(\mathcal F_t)$-submartingale of class (D), i.e. $\{X_\tau:\tau\text{ a finite stopping time}\}$ is uniformly integrable. Then there exist a uniformly integrable right-continuous martingale $M$ and a predictable right-continuous increasing process $A$ with $A_0=0$ and $\mathbb E[A_\infty]<\infty$ such that $X=M+A$; this decomposition is unique up to indistinguishability. If $X$ is only of class (DL) (class (D) on every $[0,t]$), the same holds with $M$ a martingale and $A$ integrable on bounded intervals. If $X$ is continuous, then $M$ and $A$ are continuous.

## Expansion

Construct discrete Doob decompositions along dyadic grids and show that the compensators at a fixed time are uniformly integrable using class (D). Extract weak L^1 limits by the Dunford-Pettis theorem and show they define an increasing process, which is predictable by its characterization through integration against bounded martingales. For uniqueness, the difference of two decompositions is a predictable finite-variation martingale: first show it has no jumps, because the jumps of a predictable process occur at predictable times T, where the jump is F_{T-}-measurable and has conditional mean zero, hence vanishes; then apply the result that a continuous finite-variation local martingale is constant.

## Depends on

- [Filtrations and stopping times](../filtrations-and-stopping-times.md)
- [Equivalent conditions for uniform integrability of a submartingale](../../martingale-convergence-theorems/uniform-integrable-tfae.md)

## Proof depends on

- [Optional stopping for right-continuous martingales](../optional-stopping-right-continuous.md)
- [Equivalent conditions for uniform integrability of a submartingale](../../martingale-convergence-theorems/uniform-integrable-tfae.md)
- [A continuous local martingale of finite variation is constant](../../quadratic-variation-of-continuous-local-martingales/finite-variation-local-martingale-is-constant.md)

## Sources

- P.-A. Meyer, A decomposition theorem for supermartingales, Illinois Journal of Mathematics 6 (1962), 193-205, <https://doi.org/10.1215/ijm/1255632318>.
- I. Karatzas and S. E. Shreve, Brownian Motion and Stochastic Calculus, 2nd ed., Springer (1991), Chapter 1, Theorem 1.4.10, <https://doi.org/10.1007/978-1-4612-0949-2>.
