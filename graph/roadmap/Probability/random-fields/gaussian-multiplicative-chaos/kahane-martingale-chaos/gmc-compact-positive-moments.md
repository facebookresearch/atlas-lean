# Positive moments of martingale Gaussian multiplicative chaos on compact sets

For a kernel of $\sigma$-positive type with a logarithmic singularity, the subcritical martingale chaos mass of a compact set has finite positive moments below $2d/\gamma^2$.

Let $d$ be a positive integer and $D$ a bounded nonempty open subset of $\mathbb R^d$. Let $K$ be of $\sigma$-positive type in the sense of the martingale construction and have the form

$$
K(x,y)=\log_+\frac{T}{|x-y|}+g(x,y),\qquad x\ne y,
$$

where $T>0$, $g$ is bounded and continuous on $D\times D$, $\log_+(t)=\max(0,\log t)$, and $K(x,x)=+\infty$. Let $0<\gamma<\sqrt{2d}$ and let $M_\gamma$ be the martingale Gaussian multiplicative chaos of this kernel with Lebesgue reference measure.

For every compact $A\subseteq D$, including the empty set, and every $0<q<2d/\gamma^2$,

$$
\mathbb E[M_\gamma(A)^q]<\infty.
$$

## Depends on

- [Kahane’s martingale Gaussian multiplicative chaos](gmc-martingale-chaos.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm on positive arguments](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Real power](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Nonnegative Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Kahane’s martingale Gaussian multiplicative chaos](gmc-martingale-chaos.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](../kahane-convexity-inequality.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Expansion

Link a positive-moment bound for a reference logarithmic kernel throughout the subcritical range and the covariance comparison that transfers the bound to the limiting masses on compact sets (the paragraph after Theorem 2.11). Link the convergence of compact-set masses needed for that comparison.

## Sources

- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [DOI](https://doi.org/10.1214/13-PS218); locators in the [authors’ version](https://arxiv.org/abs/1305.6221v1): Section 1.2, (2.1)–(2.2), (2.5), the Euclidean setting after Theorem 2.10, and Theorem 2.11, p. 11 (credited to Kahane, 1985).
