# Stabilization of maximum likelihood under max–min sampling

In the [adaptive experiment model](adaptive-experiments-and-sequential-tests.md), suppose that for each distinct pair $i,j$ at least one experiment $e$ has $D_{ij}(e)>0$. Run [max–min sampling](max-min-experiment-selection.md) indefinitely. Thus after the initial experiment the conditional distribution of $U_{n+1}$ is $\lambda_{\hat i_n}$, where $\hat i_n$ maximizes the likelihood after $n$ observations and each $\lambda_j$ is a fixed maximizing distribution for hypothesis $j$.

Under each true hypothesis $i$, there exist constants $C_i,\gamma_i>0$ such that for every integer $n\ge1$,

$$
\mathbb P_i\{\hat i_t\ne i\text{ for some }t\ge n\}\le C_i e^{-\gamma_i n}.
$$

Moreover, almost surely under $i$, the realized experiment frequencies satisfy

$$
\lim_{n\to\infty}\frac1n\sum_{t=1}^n\mathbf 1_{\{U_t=e\}}=\lambda_i(e)
\qquad\text{for every }e\in\mathcal E.
$$

## Expansion

Separate a bound on repeated selections of a wrong likelihood maximizer from the convergence of counts for an experiment whose selection probabilities eventually become constant.

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Max–min information and experiment selection](max-min-experiment-selection.md)

## Proof depends on

- [Stopped likelihood ratios and Wald's identity for adaptive experiments](stopped-adaptive-likelihood-ratios.md)
- [Positivity and attainment of the information rate](adaptive-test-sample-size-lower-bound.md)
- [Markov's inequality](../../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Azuma's inequality](../../../concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [First Borel–Cantelli lemma](../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §IV.A, pp. 5–6, (13), and Appendix B.2, p. 12, (62) and the definition of the stabilization time preceding (63), for the sampling rule, separation and time conventions. The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (listing read 2026-12-22). The result for the rule without scheduled uniform sampling under pairwise separation is derived here.
