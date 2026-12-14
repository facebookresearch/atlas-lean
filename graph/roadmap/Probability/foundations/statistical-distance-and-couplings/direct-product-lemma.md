# Direct product lemma for statistical distance

Let $\mu, \nu$ be probability measures on a measurable space, let $\delta(\cdot, \cdot)$ be the [total variation distance](../../convergence-of-measures/total-variation-distance/total-variation-dist.md), put $\delta = \delta(\mu, \nu)$, and let $k \ge 0$ be an integer. Then the laws $\mu^{\otimes k}, \nu^{\otimes k}$ of $k$ independent samples satisfy

$$
1 - 2\exp\Big(-\frac{k\delta^2}{2}\Big) \le \delta\big(\mu^{\otimes k}, \nu^{\otimes k}\big) \le k\,\delta.
$$

## Sources

- A. Sahai and S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", Journal of the ACM 50(2), 2003, Lemma 3.4, pp. 209–210, for discrete distributions; the version for probability measures on a measurable space is derived here.
