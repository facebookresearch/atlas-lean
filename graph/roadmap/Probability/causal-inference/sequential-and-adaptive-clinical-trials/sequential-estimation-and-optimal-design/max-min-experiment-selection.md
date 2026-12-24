# Max–min information and experiment selection

In the [adaptive experiment model](adaptive-experiments-and-sequential-tests.md), let $D_{ij}(e)$ be the divergence of the observation law under hypothesis $i$ from that under $j$ for experiment $e$. Assume pairwise separation: for each $i\ne j$ some $e\in\mathcal E$ satisfies $D_{ij}(e)>0$.

For $i\in\Theta$ the max–min information rate is

$$
I_i=\max_{q\in\Delta(\mathcal E)}\ \min_{j\ne i}\sum_{e\in\mathcal E} q(e)D_{ij}(e),
\qquad
\Delta(\mathcal E)=\left\{q:\mathcal E\to[0,1]:\sum_e q(e)=1\right\}.
$$

Fix one maximizing distribution $\lambda_i$ for each $i$. After the first $n\ge1$ observations, let $\hat i_n$ maximize the history likelihood $L_i(n)$ over $i\in\Theta$, breaking ties by a fixed ordering. The max–min sampling rule draws $U_{n+1}$ conditionally on the history from $\lambda_{\hat i_n}$. The first experiment has a fixed distribution independent of the hypothesis. The rule here uses no scheduled rounds of uniform sampling.

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/the-standard-simplex/nonnegative-coordinates-with-unit-sum.md)

## Proof depends on

None.

## Sources

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §III.B.2, p. 4, footnote 3 (ties); §IV.A, pp. 5–6, (13) and the distinction from the modified policy; Appendix B.1, p. 11, definition of $d_i^*$, and B.2, p. 12, (62) (separation). The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (listing read 2026-12-22).
