# Renyi divergence of discrete distributions

Let $p, q$ be probability mass functions on a measurable space $X$ with measurable singletons (for any set $X$, one can take its discrete σ-algebra), and let $\alpha > 1$. Then the Rényi moment $M_\alpha(p \,\|\, q)$ and the Rényi divergence $D_\alpha(p \,\|\, q)$ are those of the induced measures: the [Rényi moment](../r-nyi-divergence/renyi-moment.md) and the [Rényi divergence](../r-nyi-divergence/renyi-div.md) $D_\alpha = \frac{1}{\alpha - 1} \ln M_\alpha$, in nats, with $\ln \infty = \infty$. They are atomic sums:

- [Rényi moment as a sum over the whole space](../../not-yet-classified/part-02/countable-renyi-divergence/renyi-moment-to-measure-eq-tsum.md): $M_\alpha(p \,\|\, q) = \sum_{x \in X} p(x) \big(p(x)/q(x)\big)^{\alpha - 1} \in [0, \infty]$, where a term with $p(x) > 0 = q(x)$ is $+\infty$ and a term with $p(x) = 0$ is $0$; $X$ need not be countable.
- [Rényi divergence as the logarithm of an atomic sum](../../not-yet-classified/part-02/countable-renyi-divergence/renyi-div-to-measure-eq-log-tsum.md): $D_\alpha(p \,\|\, q)$ is $\frac{1}{\alpha - 1}$ times the natural logarithm of that sum.
- [Rényi moment on the reference support](../../not-yet-classified/part-02/countable-renyi-divergence/renyi-moment-to-measure-eq-tsum-support.md): when the support of $p$ lies in that of $q$, $M_\alpha(p \,\|\, q) = \sum_{x \,:\, q(x) > 0} p(x)^\alpha q(x)^{1 - \alpha}$.

The divergence is $+\infty$ when the induced measure of $p$ is not absolutely continuous with respect to that of $q$ ([divergence without absolute continuity](../r-nyi-divergence/renyi-div-of-not-ac.md)), which for probability mass functions [means](../../../Probability/distributions/discrete/radon-nikodym-derivatives-of-probability-mass-fu/to-measure-absolutely-continuous-iff.md) that the support of $p$ is not contained in that of $q$. Between probability measures it is [nonnegative](../r-nyi-divergence/renyi-div-nonneg.md).

## Sources

- A. Renyi, "On Measures of Entropy and Information", Proceedings of the Fourth Berkeley Symposium on Mathematical Statistics and Probability, Vol. 1, University of California Press, 1961.
- I. Mironov, "Renyi Differential Privacy", IEEE 30th Computer Security Foundations Symposium (CSF), 2017.
