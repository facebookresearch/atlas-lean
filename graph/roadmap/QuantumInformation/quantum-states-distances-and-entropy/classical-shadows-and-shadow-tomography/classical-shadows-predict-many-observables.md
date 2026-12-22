# Huang-Kueng-Preskill: classical shadows predict many properties from few measurements

Let $O_1, \dots, O_M$ be observables, $\varepsilon, \delta \in (0,1)$, and

$$
N = O\!\left( \frac{\log(2M/\delta)}{\varepsilon^2} \max_{i} \left\| O_i - \tfrac{\mathrm{Tr}(O_i)}{2^n} I \right\|^2_{\mathrm{shadow}} \right).
$$

From $N$ independent classical shadow snapshots of $\rho$, split into $K$ batches of equal size with $K$ of order $\log(2M/\delta)$, the median-of-means estimators $\hat o_i$ satisfy $|\hat o_i - \mathrm{Tr}(O_i\rho)| \le \varepsilon$ for all $i \le M$ simultaneously with probability at least $1 - \delta$. The observables may be chosen after the measurements are performed.

## Proof sketch

Split the $N$ snapshots into $K = O(\log(2M/\delta))$ batches, average within each batch, and take medians. Chebyshev's inequality with the shadow-norm variance bound makes each batch mean $\varepsilon$-accurate with probability at least $7/8$ when each batch has at least $8V/\varepsilon^2$ snapshots ($V$ the maximum in the display above), median-of-means amplification brings the failure probability for one observable to $\delta/M$, and a union bound covers all observables.

## Depends on

- [Classical shadows from randomized measurements](randomized-measurement-classical-shadow.md)
- [The shadow norm of an observable](shadow-norm-of-an-observable.md)
- [Univariate median-of-means estimator](../../../ComputerScience/machine-learning/distribution-shift-and-robustness/heavy-tailed-robust-estimation/univariate-median-of-means-estimator.md)

## Proof depends on

- [Variance bound for single-snapshot estimators](variance-of-classical-shadow-estimators.md)
- [Median amplification](../../../Probability/concentration-inequalities/median-of-means-amplification/measure-real-sample-median-not-mem-icc-l.md)

## Sources

- Hsin-Yuan Huang, Richard Kueng, John Preskill, "Predicting many properties of a quantum system from very few measurements", Nature Physics 16 (2020); arXiv:2002.08953v2, Theorem 1 with equations (S13) and (S14), p. 13. The theorem has explicit constants: $2\log(2M/\delta)$ batches, each of $34/\varepsilon^2$ times the maximum in the display above. The statement above gives only the order of the number of batches and of the number of snapshots; equation (S15), p. 13, gives the latter without the dependence on $\delta$. The last sentence of the statement is from the abstract, p. 1, and from p. 33.
