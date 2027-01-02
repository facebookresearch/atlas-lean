# Lai's information lower bound for detection delay

No change-detection rule with a controlled false-alarm rate can, in the worst case, detect a change faster than about $\log\gamma / I$, where $I$ bounds the post-change information growth; in the i.i.d. case CUSUM attains the bound with $I$ the Kullback–Leibler information.

**Theorem (Lai).** Let $X_1, X_2, \dots$ have conditional densities $f_0(X_t \mid X_1, \dots, X_{t-1})$ before a change at time $\nu$ and $f_1(X_t \mid X_1, \dots, X_{t-1})$ from time $\nu$ on, and let $Z_t = \log\bigl(f_1(X_t \mid \cdot)/f_0(X_t \mid \cdot)\bigr)$. Suppose there is $I \in (0, \infty)$ such that for every $\delta > 0$

$$
\lim_{n \to \infty} \sup_{\nu \ge 1} \operatorname*{ess\,sup} \mathbb{P}_\nu\Bigl( \max_{t \le n} \sum_{i=\nu}^{\nu+t} Z_i \ge I(1+\delta) n \,\Big|\, X_1, \dots, X_{\nu-1} \Bigr) = 0 .
$$

Then as $\gamma \to \infty$, every stopping time $T$ with $\mathbb{E}_\infty T \ge \gamma$ satisfies

$$
\sup_{\nu \ge 1} \operatorname*{ess\,sup} \mathbb{E}_\nu\bigl[(T - \nu + 1)^+ \mid X_1, \dots, X_{\nu-1}\bigr] \ \ge\ \bigl(1 + o(1)\bigr)\frac{\log\gamma}{I}.
$$

Attainment (Lorden): if the observations are i.i.d. with densities $f_0$, $f_1$ before and after the change and $K = \int f_1\log(f_1/f_0) \in (0, \infty)$, the condition holds with $I = K$, and Page's CUSUM rule with threshold $\log\gamma$ has $\mathbb{E}_\infty T \ge \gamma$ and worst-case conditional delay $(1 + o(1))\log\gamma/K$, so the bound with $I = K$ is attained.

## Depends on

- [Filtration of the first $n$ observations](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)
- [Lorden's worst-case detection delay](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lorden-delay.md)
- [Law of the observations with a change point](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/change-point-law.md)

## Proof depends on

- [Lorden's worst-case detection delay](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lorden-delay.md)
- [Law of the observations with a change point](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/change-point-law.md)
- [Page's CUSUM statistic](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/page-cusum.md)
- [A low false-alarm probability on a disjoint window](information-bounds-for-detection-delay/aligned-false-alarm-window.md)
- [Change of measure for an alarm in a short window](information-bounds-for-detection-delay/stopped-likelihood-window.md)
- [Maximum post-change log-likelihood ratio for independent observations](information-bounds-for-detection-delay/post-change-maximum.md)
- [Independence of disjoint blocks of σ-algebras](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [CUSUM as parallel tests and its minimax delay](information-bounds-for-detection-delay/cusum-by-parallel-tests.md)

## Sources

- T. L. Lai, "Information bounds and quick detection of parameter changes in stochastic systems", *IEEE Transactions on Information Theory*, 1998, Theorem 1, <https://doi.org/10.1109/18.737522>.
- G. Lorden, "Procedures for reacting to a change in distribution", *The Annals of Mathematical Statistics*, 1971, Sections 2 and 3, <https://doi.org/10.1214/aoms/1177693055>.
- V. V. Veeravalli and T. Banerjee, *Quickest Change Detection*, [arXiv:1210.5552v1](https://arxiv.org/abs/1210.5552v1) (2012), §IV-C, proof of Theorem 4.3, pp. 34–35, for the conditional window estimates and likelihood cutoff; §IV, (51) and footnote 3, for the difference in delay conventions.
- J. Bartroff and A. G. Tartakovsky, *Beyond boundaries: Gary Lorden's groundbreaking contributions to sequential analysis*, [arXiv:2403.18782v2](https://arxiv.org/abs/2403.18782v2) (2024), §3, pp. 29–32, (52)–(56), Theorem 6 and its application, (61)–(62), for the i.i.d. case.
