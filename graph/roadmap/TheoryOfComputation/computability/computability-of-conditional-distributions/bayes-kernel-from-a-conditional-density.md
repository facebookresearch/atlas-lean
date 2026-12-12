# The Bayes kernel from a conditional density

Let $X$ take values in a Polish space $S$ and $Y$ in a measurable space $T$. Suppose $X$ given $Y$ has a conditional density $p(x\mid y)$ with respect to a σ-finite measure $\nu$ on $S$: $p$ is jointly measurable and nonnegative, and integrating $p(\cdot\mid y)$ against $\nu$ gives the conditional probability kernel at $y$. Fix an arbitrary probability distribution $\eta$ on $T$. For measurable $B\subseteq T$, set

$$
K(x,B)=\frac{\int_B p(x\mid y)\,\Pr_Y(dy)}{\int_T p(x\mid y)\,\Pr_Y(dy)}
$$

when the denominator is positive and finite, and put $K(x,\cdot)=\eta$ otherwise. Then $K$ is a probability kernel and $K(X,\cdot)$ is a regular version of the conditional distribution of $Y$ given $X$. Here $\Pr_Y$ denotes the law of $Y$.

## Depends on

- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../../../Probability/foundations/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §3.2, Definitions 3.9–3.10 and Lemma 3.11 with its proof.
