# A low false-alarm probability on a disjoint window

Let $T$ be a stopping time for the observations, with values in $\{1,2,\ldots\}\cup\{\infty\}$. Write $\mathbb P_\infty$ for the law with no change. Suppose $\mathbb E_\infty T\ge\gamma$ for a real $\gamma>1$, allowing infinite mean.

For every integer $m\ge 1$ there exists an integer $j\ge 0$ such that, for $\nu=1+jm$,

$$
\mathbb P_\infty(T\ge\nu)>0,
\qquad
\mathbb P_\infty(T<\nu+m\mid T\ge\nu)\le \frac{m}{\gamma}.
$$

Thus the window can be chosen from the fixed partition into blocks of $m$ consecutive observation times.

## Expansion

Separate the bound on survival at block boundaries from the comparison of the full mean with the sum of those survival probabilities. Include the case of zero survival at later boundaries and the strict comparison needed when the mean equals $\gamma$.

## Depends on

- [Filtration of the first $n$ observations](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)

## Proof depends on

- [Tail-sum formula for a random time](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md)

## Sources

- V. V. Veeravalli and T. Banerjee, *Quickest Change Detection*, [arXiv:1210.5552v1](https://arxiv.org/abs/1210.5552v1) (2012), §IV, (50) and (52), for the false-alarm convention $\alpha=1/\gamma$ only. The result for the fixed partition is derived here.
