# Stopped likelihood ratios and Wald's identity for adaptive experiments

Fix a possibly randomized policy in the [adaptive experiment model](adaptive-experiments-and-sequential-tests.md) and two distinct hypotheses $i,j$. Write $Z_{ij}(n)=\log(L_i(n)/L_j(n))$ for the log ratio of their history likelihoods. Under $i$, almost surely,

$$
Z_{ij}(n)=\sum_{t=1}^n X_t,\qquad X_t=\ell_{ij}^{U_t}(Y_t),\qquad
\mathbb E_i[X_t\mid\mathcal F_{t-1},U_t]=D_{ij}(U_t).
$$

Here $U_t$ is the experiment, $Y_t$ its observation, $\ell_{ij}^e$ the single-observation log density ratio and $D_{ij}(e)$ its mean under $i$. Given $U_t$, the increment $X_t$ is independent of the preceding history under $i$.

Let $N$ be a stopping time finite almost surely under both hypotheses. For every event $A$ observable at $N$ (that is, $A\cap\{N=n\}\in\mathcal F_n$ for each finite $n$),

$$
\mathbb P_j(A)=\mathbb E_i[\mathbf 1_A\exp(-Z_{ij}(N))].
$$

If $\mathbb E_i N<\infty$, then $Z_{ij}(N)$ is integrable under $i$ and, writing $T_e(N)=\sum_{t=1}^N\mathbf 1_{\{U_t=e\}}$,

$$
\mathbb E_i Z_{ij}(N)=\sum_{e\in\mathcal E}\mathbb E_i[T_e(N)]D_{ij}(e).
$$

## Expansion

Separate the likelihood identity on each finite history from the integrability and summation statement for stopped increments with experiment-dependent means.

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Integrals of the conditional expectation over conditioning events](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Integrating a countable sum of nonnegative functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Tail-sum formula for a random time](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md)

## Sources

- S. Nitinawarat, G. Atia and V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing* (2013), §§II–III, pp. 2–3, (1)–(3), and Appendix B.1, p. 11, definition of $Z_{ij}$ (model and notation). The [arXiv:1205.0858v6 listing](https://arxiv.org/abs/1205.0858v6) records acceptance for *Transactions on Automatic Control* (listing read 2026-12-22).
- E. Kaufmann, O. Cappé and A. Garivier, *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models* (2016), §1, pp. 1–2, §2, p. 7, and Appendix A–A.1, pp. 24–25, Lemma 18 and (18), for the count and stopped-likelihood conventions with predictable arm choices and real observations. The [arXiv:1407.4443v2 listing](https://arxiv.org/abs/1407.4443v2) records publication in *Journal of Machine Learning Research* (listing read 2026-12-22). The result for randomized policies on the stated observation space is derived here.
