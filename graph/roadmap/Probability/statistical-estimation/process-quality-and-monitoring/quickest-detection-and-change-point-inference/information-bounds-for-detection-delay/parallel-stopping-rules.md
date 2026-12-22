# Lorden's bound for parallel stopping rules

Let the observations $X_1,X_2,\ldots$ be i.i.d. with density $f_0$ under $\mathbb P_\infty$ and i.i.d. with density $f_1$ under $\mathbb P_1$. Write $\mathbb E_\infty,\mathbb E_1$ for the corresponding expectations. Let $\tau$ be a stopping rule for the observation filtration, taking values in $\{1,2,\ldots\}\cup\{\infty\}$. Suppose that for some $0<\alpha<1$,

$$
\mathbb P_\infty(\tau<\infty)\le\alpha.
$$

For each integer $k\ge 0$, let $\tau_k$ be the number of observations used by the same rule applied to $X_{k+1},X_{k+2},\ldots$, so that $\tau_0=\tau$. The first signal among these tests,

$$
\tau^*=\min_{k\ge 0}(k+\tau_k),
$$

is a stopping time for the original observation filtration, with value $\infty$ if no test signals. It satisfies

$$
\mathbb E_\infty\tau^*\ge 1/\alpha,\qquad \mathbb E_1\tau^*\le\mathbb E_1\tau.
$$

## Depends on

- [Filtration of the first $n$ observations](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)
- [Law of the observations with a change point](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/change-point-law.md)

## Proof depends on

- [Independence of disjoint blocks of σ-algebras](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Tail-sum formula for a random time](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lintegral-enat-eq-tsum.md)

## Sources

- J. Bartroff and A. G. Tartakovsky, *Beyond boundaries: Gary Lorden's groundbreaking contributions to sequential analysis*, [arXiv:2403.18782v2](https://arxiv.org/abs/2403.18782v2) (2024), §3, (52), (58) and Theorem 6, (59)–(60), pp. 29–31. Their $\mathbb P_0$ denotes the law with every observation changed, written $\mathbb P_1$ here.
