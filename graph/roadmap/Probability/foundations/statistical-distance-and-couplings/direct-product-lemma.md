# Direct product lemma for statistical distance

Let $\mu, \nu$ be probability measures on a measurable space, and let $\delta = \delta(\mu, \nu)$ be their [total variation distance](../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md), also called statistical distance: the supremum of $|\mu(B) - \nu(B)|$ over all measurable sets $B$. For every natural number $k$, the laws $\mu^{\otimes k}$ and $\nu^{\otimes k}$ of $k$ independent samples satisfy

$$
1 - 2\exp\Big(-\frac{k\delta^2}{2}\Big) \le \delta\big(\mu^{\otimes k}, \nu^{\otimes k}\big) \le k\,\delta.
$$

For $k = 0$ the two bounds are $-1$ and $0$.

## Sources

- A. Sahai and S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", Journal of the ACM 50(2), 2003, Lemma 3.4, pp. 209–210 (discrete distributions). The version for every measurable space is derived here, with a Hahn set and Hoeffding's inequality.
- W. Hoeffding, "Probability Inequalities for Sums of Bounded Random Variables", Journal of the American Statistical Association 58(301), 1963.
