# Failure of naive static large-deviations importance sampling (Glasserman–Wang counterexample)

Tilting a rare-event simulation using a static exponential change of measure matched to a single dominating large-deviation point can lose asymptotic optimality or suffer exponential variance blow-up, performing strictly worse than crude Monte Carlo.

Let $Y_0, Y_1, \dots$ be i.i.d. $\mathcal{N}(1, 1)$ under $\mathbb{P}$, let $S_n := Y_0 + \dots + Y_{n-1}$, let $b > 1$, and let $A := (-\infty, -b] \cup [b, \infty)$. Then the cumulant generating function is $H(\alpha) = \alpha + \frac{1}{2}\alpha^2$, its Legendre transform is $L(\beta) = \frac{1}{2}(\beta - 1)^2$, and $\inf_{\beta \in A} L(\beta) = L(b) < L(-b)$, so the unique dominating point is $+b$ and the static large-deviations exponential tilt $\alpha^* = b - 1$ shifts the step mean to $b$.

**Lemma (Dupuis–Wang, after Glasserman–Wang).** For the unbiased importance sampling estimator $\mathbf{1}\{\bar{S}_n / n \in A\}\, \exp\bigl(n(-\alpha^* \bar{S}_n / n + H(\alpha^*))\bigr)$, where $\bar{S}_n$ is the sum of $n$ i.i.d. $\mathcal{N}(b, 1)$ samples, the contribution of the opposite tail $\{\bar{S}_n / n \le -b\}$ to the second moment satisfies

$$
-\frac{1}{n} \log \mathbb{E}\!\left[\mathbf{1}\{\bar{S}_n / n \le -b\}\, e^{2n(-\alpha^* \bar{S}_n / n + H(\alpha^*))}\right] \to -b^2 + 2b + 1,
$$

which is strictly smaller than the optimal decay rate $2 L(b) = b^2 - 2b + 1$ whenever $b > 2$ (and strictly negative, causing exponential variance blow-up, whenever $b > 1 + \sqrt{2}$). Thus the static large-deviations tilt fails to be asymptotically optimal.

## Depends on

- [Importance sampling estimator and asymptotic optimality for rare events](importance-sampling-estimator-and-asymptotic-efficiency.md)
- [Cramér's theorem in ℝᵈ](../../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Proof depends on

- [Importance sampling estimator and asymptotic optimality for rare events](importance-sampling-estimator-and-asymptotic-efficiency.md)
- [Cramér's theorem in ℝᵈ](../../cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Sources

- P. Glasserman and Y. Wang, *Counterexamples in importance sampling for large deviations probabilities*, Ann. Appl. Probab. 7 (1997), 731–746, Section 3, Theorem 1(iii) and the second example following it, [Project Euclid](https://doi.org/10.1214/aoap/1034801251).
- P. Dupuis and H. Wang, *Importance sampling, large deviations, and differential games*, Stoch. Stoch. Rep. 76 (2004), 481–508, Section 1 and Section 3.4 (Example 1), [Taylor & Francis](https://doi.org/10.1080/10451120410001733845).
