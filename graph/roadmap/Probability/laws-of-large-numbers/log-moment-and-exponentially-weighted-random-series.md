# A logarithmic moment and exponentially weighted random series

On a common probability space let $(\xi_t)_{t\in T}$ be real random variables and $(V_t)_{t\in T}$ identically distributed random elements of a separable Banach space, where $T=\{0,1,\ldots\}$ or $T=\mathbb Z$. Assume that $\xi_t$ tends to zero exponentially fast almost surely as $t\to+\infty$ and that

$$
\mathbb E\bigl[\log^+\|V_0\|\bigr]<\infty,
\qquad \log^+ x=\log(\max\{1,x\})\quad(x\ge 0).
$$

Then the series $\sum_{t=0}^\infty \xi_t V_t$ converges almost surely in the Banach space. Both sequences

$$
\left(\xi_n\sum_{t=0}^n V_t\right)_{n\ge 0}
\quad\text{and}\quad (\xi_n V_n)_{n\ge 0}
$$

tend to zero exponentially fast almost surely.

## Depends on

- [Exponentially fast almost sure decay](exponentially-fast-almost-sure-decay.md)
- [Law of a random element](../foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Normed vector space](../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../Topology/uniform-spaces/complete-space.md)
- [Separable space](../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Real logarithm](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Truncated curtate expectation as a tail sum](../moments/integral-min-nat-floor-eq-sum.md): apply the finite tail sum to a positive rescaling of the logarithm.
- [First Borel–Cantelli lemma for outer measures](../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md): control the events on which the logarithm exceeds a linear threshold.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)
- [Absolute summability in a complete seminormed group](../../Analysis/sequences-and-series/convergence/convergence-tests/summable-norms-imply-summability/absolute-summability-in-a-complete-seminormed-gr.md)

## Sources

- D. Straumann and T. Mikosch, [*Quasi-maximum-likelihood estimation in conditionally heteroscedastic time series: A stochastic recurrence equations approach*](https://arxiv.org/pdf/math/0702692v1), IMS electronic reprint, arXiv:math/0702692v1 (2007), §2.1, Lemma 2.1 and its proof, pp. 5–6.
