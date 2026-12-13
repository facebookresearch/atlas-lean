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

## Expansion

The lower bound needs a change-of-measure argument: if $T$ stopped within $(1-\delta)\log\gamma/I$ steps after $\nu$ with non-negligible conditional probability, then on that window the likelihood ratio between post- and pre-change laws is at most $\gamma^{1-\delta'}$ with high probability (by the growth condition), forcing a pre-change stopping probability incompatible with $\mathbb{E}_\infty T \ge \gamma$; a pigeonhole argument over disjoint windows reduces the run-length constraint to windowed false-alarm probabilities. The bound is stated for the given $I$; since the growth condition also holds for any larger constant, attainment is asserted only with $I$ equal to the actual information $K$, using Lorden's analysis of CUSUM (run length via the SPRT renewal argument and delay via the random-walk drift $K$).

## Depends on

- [Lorden's worst-case detection delay](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lorden-delay.md)
- [Law of the observations with a change point](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/change-point-law.md)

## Proof depends on

- [Lorden's worst-case detection delay](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/lorden-delay.md)
- [Law of the observations with a change point](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/change-point-law.md)
- [Page's CUSUM statistic](../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/page-cusum.md)

## Sources

- T. L. Lai, "Information bounds and quick detection of parameter changes in stochastic systems", *IEEE Transactions on Information Theory*, 1998, Theorem 1, <https://doi.org/10.1109/18.737522>.
- G. Lorden, "Procedures for reacting to a change in distribution", *The Annals of Mathematical Statistics*, 1971, Sections 2 and 3, <https://doi.org/10.1214/aoms/1177693055>.
