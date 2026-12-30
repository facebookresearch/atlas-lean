# The exponential supermartingale for Freedman's inequality

Let $n\ge 0$ be an integer and $\mathcal F_0\subseteq\cdots\subseteq
\mathcal F_n$ a filtration on a probability space. Let $b>0$. For each
$1\le i\le n$, let $D_i$ be a square-integrable real
$\mathcal F_i$-measurable random variable satisfying $D_i\le b$ and
$\mathbb E[D_i\mid\mathcal F_{i-1}]=0$ almost surely. Define the partial
sums and their predictable quadratic variation by

$$
X_k=\sum_{i=1}^k D_i,\qquad
W_k=\sum_{i=1}^k\mathbb E[D_i^2\mid\mathcal F_{i-1}]
\qquad (0\le k\le n).
$$

For each real $s\ge 0$, use the [Bennett coefficient](conditional-bennett-bound.md)
$c_b(s)=(e^{sb}-1-sb)/b^2$. Then

$$
M_k=\exp\!\bigl(sX_k-c_b(s)W_k\bigr),\qquad 0\le k\le n,
$$

is a positive supermartingale for this filtration. Each $M_k$ is
integrable and $\mathcal F_k$-measurable, and
$\mathbb E[M_k\mid\mathcal F_j]\le M_j$ almost surely for
$0\le j\le k\le n$. The empty sums give $X_0=W_0=0$ and $M_0=1$,
including when $n=0$. At $s=0$ the process is constant at one.

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Square integrability and the squared norm](../../../MeasureTheory/lp-spaces/criteria-for-lp-membership/square-integrability-and-the-squared-norm.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Predictable quadratic variation](../../martingales/doob-s-maximal-inequalities/predictable-quadratic-variation.md)
- [Supermartingales](../../martingales/martingales-submartingales-and-supermartingales/martingale.md)
- [Bennett's conditional exponential moment bound](conditional-bennett-bound.md) for the coefficient $c_b(s)$

## Proof depends on

- [Bennett's conditional exponential moment bound](conditional-bennett-bound.md)
- [Measurability of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/strongly-measurable-cond-exp.md)
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Tower property of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)

## Expansion

The one-step estimate uses a predictable second moment that can be
unbounded. The process needs an integrable upper bound at each time
and the conditional inequality for arbitrary pairs of times.

## Sources

The supermartingale property is derived here.
