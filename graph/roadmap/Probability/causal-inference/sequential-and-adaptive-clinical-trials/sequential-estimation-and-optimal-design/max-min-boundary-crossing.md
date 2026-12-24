# Crossing a strict likelihood boundary under max–min sampling

Consider $k\ge2$ hypotheses in the [adaptive experiment model](adaptive-experiments-and-sequential-tests.md) with $\max_e D_{ij}(e)>0$ for every $i\ne j$. Use [max–min sampling](max-min-experiment-selection.md) with fixed maximizing distributions. Write $I_i$ for the max–min information rate at $i$, $\hat i_n$ for the maximum likelihood estimate after $n$ observations and $Z_{ij}(n)=\log(L_i(n)/L_j(n))$ for the log ratio of history likelihoods.

For $b>0$ let

$$
N_b=\inf\left\{n\ge1:\min_{j\ne\hat i_n}Z_{\hat i_n j}(n)>b\right\},
\qquad \inf\varnothing=\infty.
$$

For each $i$ and each $\eta>0$ there are $C,\gamma>0$, independent of $b$ and $n$, such that for all $b>0$ and integers $n\ge (1+\eta)b/I_i$,

$$
\mathbb P_i(N_b>n)\le C e^{-\gamma n}.
$$

Under every $i$, $N_b$ has finite expectation. The decision $d_b=\hat i_{N_b}$ at stopping satisfies

$$
\mathbb P_i(d_b\ne i)\le (k-1)e^{-b},\qquad
\limsup_{b\to\infty}\frac{\mathbb E_i N_b}{b}\le\frac1{I_i}.
$$

## Expansion

Separate the one-sided exponential moment estimate for likelihood increments, the upper tail of the crossing time, and the error bound for decisions made across a likelihood boundary.

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Max–min information and experiment selection](max-min-experiment-selection.md)

## Proof depends on

- [Positivity and attainment of the information rate](adaptive-test-sample-size-lower-bound.md)
- [Stabilization of maximum likelihood under max–min sampling](max-min-likelihood-stabilization.md)
- [Stopped likelihood ratios and Wald's identity for adaptive experiments](stopped-adaptive-likelihood-ratios.md)
- [Dominated convergence theorem](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Markov's inequality](../../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Tail-sum formula for a random time](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md)

## Sources

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §IV.A, pp. 5–6, (13)–(14), and Appendix B.2, p. 12, (62), for the allocation, likelihood comparison and separation conventions. The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (listing read 2026-12-22). The bounds for strict crossing without scheduled uniform sampling are derived here; (14) uses a non-strict comparison.
