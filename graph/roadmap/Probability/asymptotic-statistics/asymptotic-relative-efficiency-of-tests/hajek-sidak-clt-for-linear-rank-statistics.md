# Hájek–Šidák central limit theorem for linear rank statistics

Linear rank statistics, weighted sums of scores of ranks, are asymptotically normal under the null hypothesis as soon as the regression weights satisfy Noether's condition and the score function has positive variance, for exact scores or the restricted approximate scores below.

**Theorem (Hájek–Šidák).** Let $X_1, \dots, X_N$ be i.i.d. with a continuous distribution, let $R_i$ be the rank of $X_i$, and let $c_{N1}, \dots, c_{NN}$ be real constants with $\sum_i (c_{Ni} - \bar c_N)^2 > 0$ for all large $N$ and

$$
\frac{\max_{1 \le i \le N} (c_{Ni} - \bar c_N)^2}{\sum_{i=1}^N (c_{Ni} - \bar c_N)^2} \to 0 \quad (N \to \infty).
$$

Let $\varphi \in L^2(0,1)$ satisfy $\int_0^1 (\varphi(u) - \bar\varphi)^2\, du > 0$ with $\bar\varphi = \int_0^1 \varphi$, and use either the exact scores $a_N(i) = \mathbb{E}\,\varphi(U_{N(i)})$, $U_{N(1)} < \dots < U_{N(N)}$ the order statistics of $N$ i.i.d. uniforms, or the approximate scores $a_N(i) = \varphi\bigl(\tfrac{i}{N+1}\bigr)$ when $\varphi$ is a difference of two nondecreasing square-integrable functions. Then $S_N = \sum_{i=1}^N c_{Ni} a_N(R_i)$ satisfies $\operatorname{Var} S_N > 0$ for all large $N$ and

$$
\frac{S_N - \mathbb{E} S_N}{\sqrt{\operatorname{Var} S_N}} \rightsquigarrow N(0, 1), \qquad \mathbb{E} S_N = N \bar c_N \bar a_N, \quad \operatorname{Var} S_N = \frac{1}{N-1}\sum_i (c_{Ni} - \bar c_N)^2 \sum_i (a_N(i) - \bar a_N)^2 .
$$

## Expansion

Formalization requires the exact permutation mean and variance of $S_N$; the $L^2(0,1)$ convergence of the step function $u \mapsto a_N(1 + \lfloor N u \rfloor)$ to $\varphi$ (for exact scores by a martingale or conditional-expectation argument, for approximate scores using monotonicity), which together with $\int(\varphi - \bar\varphi)^2 > 0$ makes the score variance eventually positive; Hájek's projection lemma $\mathbb{E}(S_N - \mathbb{E}S_N - T_N)^2/\operatorname{Var}T_N \to 0$ for $T_N = \sum_i (c_{Ni} - \bar c_N)\varphi(U_i)$, $U_i = F(X_i)$; and the Lindeberg–Feller theorem for $T_N$, with the Noether condition giving the Lindeberg condition.

## Depends on

- [Exact null law of the signed-rank statistic](../../nonparametric-survival/distribution-freeness-of-ranks/wilcoxon-signed-rank/measure-real-signed-rank-statistic-eq.md)
- [Mann–Whitney U statistic](../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/mann-whitney-u.md)

## Proof depends on

- [Exact null law of the signed-rank statistic](../../nonparametric-survival/distribution-freeness-of-ranks/wilcoxon-signed-rank/measure-real-signed-rank-statistic-eq.md)
- [Mann–Whitney U statistic](../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/mann-whitney-u.md)
- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- J. Hajek, "Some extensions of the Wald-Wolfowitz-Noether theorem", *The Annals of Mathematical Statistics*, 1961, Section 2, <https://doi.org/10.1214/aoms/1177705057>.
- J. Hajek, "Asymptotic normality of simple linear rank statistics under alternatives", *The Annals of Mathematical Statistics*, 1968, Theorem 2.1, <https://doi.org/10.1214/aoms/1177698394>.
