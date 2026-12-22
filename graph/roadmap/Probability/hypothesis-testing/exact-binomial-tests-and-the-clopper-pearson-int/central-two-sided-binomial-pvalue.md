# Central two-sided p-value of the exact binomial test

Let $n \in \mathbb{N}$ and $p_0 \in [0, 1]$, and let $X$ have the [binomial law](../../central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md) $\mathrm{Bin}(n, p_0)$. For $x \in \{0, 1, \dots, n\}$ write

$$F_{p_0}(x) = P(X \le x) = \sum_{k=0}^{x} \binom{n}{k} p_0^k (1 - p_0)^{n-k}, \qquad \bar F_{p_0}(x) = P(X \ge x) = \sum_{k=x}^{n} \binom{n}{k} p_0^k (1 - p_0)^{n-k}$$

for its [lower tail](binomial-real-iic.md) and its [upper tail](upper-tail-binomial.md), with $0^0 = 1$. After $x$ successes in $n$ trials, the central two-sided p-value of the null hypothesis $H_0 : p = p_0$ on the success probability $p$ is

$$p_c(x) = \min\bigl\{1,\ 2 \min\bigl(F_{p_0}(x), \bar F_{p_0}(x)\bigr)\bigr\},$$

twice the smaller of the two one-sided p-values of $\mathrm{Bin}(n, p_0)$, the [lower-tail p-value](../multiple-testing/valid-p-values-and-false-discovery-proportion/lower-tail-pvalue.md) $F_{p_0}(x)$ and the [upper-tail p-value](../multiple-testing/valid-p-values-and-false-discovery-proportion/upper-tail-pvalue.md) $\bar F_{p_0}(x)$, capped at $1$. At a level $\alpha \in \mathbb{R}$, the central two-sided exact binomial test rejects $H_0$ after $x$ successes when $p_c(x) \le \alpha$.

## Depends on

- [Binomial law as a probability measure](../../central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Lower tail of the binomial law](binomial-real-iic.md)
- [Upper tail of the binomial law](upper-tail-binomial.md)
- [Lower-tail p-value of a count](../multiple-testing/valid-p-values-and-false-discovery-proportion/lower-tail-pvalue.md)
- [Exact upper-tail p-value](../multiple-testing/valid-p-values-and-false-discovery-proportion/upper-tail-pvalue.md)

## Remarks

The source's claims beyond the statement above. Fay notes that Hirji (2006) calls this p-value TST, an abbreviation for taking twice the smaller tail (p. 53). Fay states that for a binomial count the central exact confidence interval coincides with the Clopper–Pearson interval (p. 54).

## Sources

- M. P. Fay, "Two-sided exact tests and matching confidence intervals for discrete data", *The R Journal* 2(1) (2010), 53–58, doi:10.32614/RJ-2010-008, <https://journal.r-project.org/archive/2010/RJ-2010-008/>: section *Overview of two-sided exact tests*, p. 53 (the one-sided p-values $F_{\theta_0}(t)$ and $\bar F_{\theta_0}(t)$, the rule of rejecting when the p-value is at most $\alpha$, and the central p-value $p_c$), and section *Binomial: one-sample*, p. 54.
