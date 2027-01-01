# A quadratic self-bound for the sample variance

Let $n\ge 2$ be an integer and $x_1,\ldots,x_n\in[0,1]$. Write $\bar x$ for their
arithmetic mean and $\bar x_{-i}$ for the mean of the $n-1$ entries other than $x_i$.
Let $F$ be $n$ times the divide-by-$n$ sample variance and $F_i$ the sum of squared
deviations after deleting entry $i$ and recomputing the mean. Thus

$$
F=\sum_{j=1}^n (x_j-\bar x)^2,\qquad
F_i=\sum_{j\ne i}(x_j-\bar x_{-i})^2,\qquad D_i=F-F_i.
$$

The decreases on deletion satisfy

$$
0\le D_i\le 1\quad(1\le i\le n),\qquad
\sum_{i=1}^n D_i^2\le F.
$$

## Depends on

- [Divide-by-n sample variance](../../moments/finite-probability-moments-least-squares-and-mod/sample-var.md)

## Proof depends on

- [Sum of squared deviations about a point](../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sum-sq-sub-eq-sum-sq-sub-sample-mean-add.md)

## Expansion

It remains to check the exact change in the sum of squares when the mean moves,
and the coefficient one in the bound on the sum of squared decreases, including
when $n=2$ or all entries coincide.

## Sources

This result is derived here. The citation below identifies the empirical Bernstein bound and its conventions.

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", arXiv:2307.13586v4, the version read: Appendix A, Lemma 19 (p. 23), stated there after Theorem 4 of A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", COLT 2009. [arXiv](https://arxiv.org/abs/2307.13586v4)
