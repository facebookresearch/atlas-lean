# Martingale central limit theorem for bounded increments

Let $(M_n)_{n\ge0}$ be a real martingale with respect to a filtration $(\mathcal F_n)_{n\ge0}$, with $M_0=0$ and increments $\xi_k=M_k-M_{k-1}$ bounded by a constant: $\lvert\xi_k\rvert\le c$ almost surely for all $k\ge1$. Suppose that for a constant $\sigma^2\ge0$

$$\frac1n\sum_{k=1}^n\mathbb E\bigl[\xi_k^2\bigm|\mathcal F_{k-1}\bigr]\longrightarrow\sigma^2\quad\text{in probability}.$$

Then $M_n/\sqrt n\to\mathcal N(0,\sigma^2)$ in distribution, where $\mathcal N(0,0)$ is the point mass at $0$.

## Depends on

- [Probability measure](../foundations/probability-measures/is-probability-measure.md)
- [Martingales indexed by a preordered set](../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Predictable quadratic variation](../martingales/doob-s-maximal-inequalities/predictable-quadratic-variation.md)
- [Gaussian distribution on the real line](../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Martingale CLT under the conditional-variance normalization](martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)
- [Expectation of the predictable quadratic variation](../martingales/doob-s-maximal-inequalities/integral-predictable-quadratic-variation.md)

## Sources

- P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 35.
- P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press, 1980, Chapter 3.
