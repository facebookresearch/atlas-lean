# Negative moments of martingale Gaussian multiplicative chaos on balls

For a kernel of $\sigma$-positive type with a logarithmic singularity, the subcritical martingale chaos mass of a compact ball of positive radius has all negative moments.

Let $d$ be a positive integer and $D$ a bounded nonempty open subset of $\mathbb R^d$. Let $K$ be of $\sigma$-positive type in the sense of the martingale construction and have the form

$$
K(x,y)=\log_+\frac{T}{|x-y|}+g(x,y),\qquad x\ne y,
$$

where $T>0$, $g$ is bounded and continuous on $D\times D$, $\log_+(t)=\max(0,\log t)$, and $K(x,x)=+\infty$. Let $0<\gamma<\sqrt{2d}$ and let $M_\gamma$ be the martingale Gaussian multiplicative chaos of this kernel with Lebesgue reference measure.

For a negative real exponent $q$, use $0^q=+\infty$ and take the expectation as the nonnegative extended integral over the underlying probability space.

For every closed Euclidean ball $A=\overline B(a,r)\subseteq D$ with $r>0$ and every $q<0$,

$$
\mathbb E[M_\gamma(A)^q]<\infty.
$$

## Depends on

- [Kahane’s martingale Gaussian multiplicative chaos](gmc-martingale-chaos.md)
- [Nonnegative Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Real logarithm on positive arguments](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Real power of a strictly positive mass](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Kahane’s martingale Gaussian multiplicative chaos](gmc-martingale-chaos.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](../kahane-convexity-inequality.md)
- [Convexity of negative powers](../../../../MeasureTheory/optimal-transport/displacement-convexity/convex-on-rpow-neg.md)
- [Monotone convergence for nonnegative integrals](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)

## Expansion

Link the reference cone-chaos bound on the negative powers of ball masses, and the covariance comparison for the limiting negative moments in this martingale construction (Theorem 2.12 and its attribution following the statement). Link the convergence for the masses to which the comparison is applied.

## Sources

- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [DOI](https://doi.org/10.1214/13-PS218); locators in the [authors’ version](https://arxiv.org/abs/1305.6221v1): Section 1.2, (2.1)–(2.2), (2.5), the Euclidean setting after Theorem 2.10, and Theorem 2.12 and its attribution, pp. 11–12.
- R. Robert and V. Vargas, *Gaussian multiplicative chaos revisited*, Ann. Probab. 38 (2010), 605–631, [DOI](https://doi.org/10.1214/09-AOP490); locators in the [authors’ version](https://arxiv.org/abs/0807.1030v1): Example 2.2, Proposition 3.6, Section 5.3 and Corollary 6.2, for the comparison model and its negative-moment bound.
