# Strong-mixing functional central limit theorem

**Setting.** Let $\{u_t\}_{t \ge 1}$ be a sequence of real random variables with partial sums $S_n = \sum_{t=1}^{n} u_t$ and strong mixing coefficients $\alpha_m$, and let $W$ be a standard Brownian motion on $[0,1]$.

**Theorem (Herrndorf).** Suppose that

- $\mathbb{E}[u_t] = 0$ for all $t$ and $\sup_t \mathbb{E}|u_t|^{\beta} \lt \infty$ for some $\beta \gt 2$;
- the long-run variance $\sigma^2 = \lim_{n\to\infty} n^{-1}\mathbb{E}[S_n^2]$ exists and $\sigma^2 \gt 0$;
- $\sum_{m=1}^{\infty} \alpha_m^{1 - 2/\beta} \lt \infty$.

Then the partial-sum process

$$
X_n(r) = \frac{1}{\sigma\sqrt{n}}\, S_{\lfloor nr \rfloor}, \qquad 0 \le r \le 1,
$$

converges weakly to $W$ in the Skorokhod space $D[0,1]$.

## Depends on

- [Strong and uniform mixing coefficients](strong-and-uniform-mixing-coefficients.md)
- [Skorokhod space](../martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)
- [Long-run variance](../../../Economics/econometric-theory/hac-and-time-series-asymptotics/long-run-variance.md)
- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

None.

## Expansion

- **Finite-dimensional distributions.** Show that the increments of $X_n$ over disjoint intervals are asymptotically independent Gaussian with variances equal to the interval lengths, using a central limit theorem for strong-mixing sequences under the stated moment and mixing conditions together with the covariance inequality for strong-mixing variables.
- **Tightness.** Bound $\mathbb{E}\max_{k \le n}|S_{j+k} - S_j|^{2}$ uniformly in $j$, with the $n$-dependent scaling and tail control needed for tightness, by moment inequalities for partial sums of strong-mixing sequences, and conclude tightness in $D[0,1]$.
- **Intended sub-pages.** *Central limit theorem for strong-mixing sequences*, *Covariance inequality for strong-mixing variables*, and *Tightness of partial-sum processes of strong-mixing sequences in the Skorokhod space*.

## Remarks

- These are the conditions of Phillips (1987, Assumption 2.1), which rests the unit-root limit theory on this invariance principle of Herrndorf (1984).
- For independent and identically distributed $u_t$, $\alpha_m = 0$ and the theorem gives Donsker's invariance principle under a finite $\beta$-th moment, $\beta \gt 2$; Donsker's theorem itself needs only a finite variance.

## Sources

- Norbert Herrndorf, *A Functional Central Limit Theorem for Weakly Dependent Sequences of Random Variables*, *The Annals of Probability* 12(1):141–153, 1984, [doi:10.1214/aop/1176993379](https://doi.org/10.1214/aop/1176993379).
- P. C. B. Phillips, *Time Series Regression with a Unit Root*, *Econometrica* 55(2):277–301, 1987, [doi:10.2307/1913237](https://doi.org/10.2307/1913237).
