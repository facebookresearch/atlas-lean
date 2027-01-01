# CUSUM as parallel tests and its minimax delay

For each positive integer $\nu$, under $\mathbb P_\nu$ the observations $X_1,X_2,\ldots$ are independent with density $f_0$ before observation $\nu$ and density $f_1$ from $\nu$ on. Write $\mathbb P_\infty$ for no change, $\mathbb E_\nu$ for expectation and $\mathcal F_n=\sigma(X_1,\ldots,X_n)$, with $\mathcal F_0$ trivial. Suppose

$$
0<K=\int f_1\log(f_1/f_0)\,d\mu<\infty
$$

for the common reference measure $\mu$. Set $Z_i=\log(f_1(X_i)/f_0(X_i))$, taking $\log 0=-\infty$ and assigning arbitrary values on common null sets.

For $\gamma>1$, let $W_0=0$, $W_n=\max\{0,W_{n-1}+Z_n\}$ and $T_\gamma=\inf\{n\ge 1:W_n\ge\log\gamma\}$. For each integer $k\ge 0$ start a one-sided test at observation $k+1$ with duration

$$
\tau_{\gamma,k}=\inf\left\{r\ge 1:\sum_{i=k+1}^{k+r} Z_i\ge\log\gamma\right\}.
$$

Empty infima are $\infty$. The CUSUM alarm satisfies

$$
T_\gamma=\min_{k\ge 0}(k+\tau_{\gamma,k}),\qquad \mathbb E_\infty T_\gamma\ge\gamma.
$$

For stopping times $T$ of this filtration taking positive integer values or $\infty$, write

$$
D(T)=\sup_{\nu\ge 1}\operatorname*{ess\,sup}\mathbb E_\nu[(T-\nu+1)^+\mid\mathcal F_{\nu-1}].
$$

Then $D(T_\gamma)=\mathbb E_1 T_\gamma$ and, as $\gamma\to\infty$,

$$
\inf_{T:\,\mathbb E_\infty T\ge\gamma}D(T)\sim D(T_\gamma)\sim\frac{\log\gamma}{K}.
$$

## Depends on

- [Filtration of the first $n$ observations](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)
- [Law of the observations with a change point](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/change-point-law.md)
- [Lorden's worst-case detection delay](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lorden-delay.md)

## Proof depends on

- [A low false-alarm probability on a disjoint window](aligned-false-alarm-window.md)
- [Change of measure for an alarm in a short window](stopped-likelihood-window.md)
- [Maximum post-change log-likelihood ratio for independent observations](post-change-maximum.md)
- [Lorden's bound for parallel stopping rules](parallel-stopping-rules.md)
- [Error and mean passage time of a one-sided likelihood-ratio test](one-sided-sprt.md)
- [Independence of disjoint blocks of σ-algebras](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)

## Sources

- J. Bartroff and A. G. Tartakovsky, *Beyond boundaries: Gary Lorden's groundbreaking contributions to sequential analysis*, [arXiv:2403.18782v2](https://arxiv.org/abs/2403.18782v2) (2024), §3, pp. 29–32, (52)–(56), the application of Theorem 6 to the one-sided test, (61) and the display following it. Their change index is $\nu-1$, the number of observations before the change.
