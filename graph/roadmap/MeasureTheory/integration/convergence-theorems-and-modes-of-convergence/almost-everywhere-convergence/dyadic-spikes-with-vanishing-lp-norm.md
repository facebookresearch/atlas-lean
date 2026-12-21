# Dyadic spikes with vanishing $L^p$ norm

For integers $k\ge0$ and $0\le j<2^k$, define a real function on $\mathbb R$ by

$$
f_{2^k+j}(x)=k\,\mathbf 1_{[j2^{-k},\,(j+1)2^{-k}]}(x).
$$

The intervals are **closed**. Each block of $2^k$ consecutive terms moves a spike of height $k$ across $[0,1]$. For every fixed $1\le p<\infty$, with respect to Lebesgue measure,

$$
\|f_{2^k+j}\|_{L^p(\mathbb R)}=k\,2^{-k/p},
\qquad f_m\longrightarrow0\quad\text{in }L^p(\mathbb R).
$$

For the displayed representatives, however, at **every** $x\in[0,1]$ one has

$$
\limsup_{m\to\infty} f_m(x)=+\infty,
\qquad \liminf_{m\to\infty} f_m(x)=0.
$$

In particular the full sequence does not converge almost everywhere.

## Depends on

- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Lebesgue measure on the real line](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Lebesgue measure of a closed interval](../../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): gives the length of every dyadic support interval.
- [Integral of a constant on a set](../../nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): each interval has length $2^{-k}$, so the integral of $|f_{2^k+j}|^p$ is $k^p2^{-k}$. Taking its $p$-th root gives the same norm throughout the block. Exponential decay dominates the factor $k$, and $m\to\infty$ forces its block index to tend to infinity.
- [Dyadic interval](../../../../Analysis/harmonic-analysis/real-variable-methods/dyadic-maximal-function/dyadic-interval.md): take the closures of the level-$k$ intervals between zero and one. Every $x\in[0,1]$ lies in at least one and at most two of these closures, including at shared endpoints. For $k\ge2$ the block therefore contains a term equal to $k$ at $x$ and another equal to zero there.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026; 153-page author PDF, creation metadata 2 April 2026), [§1.4, Example 1.36(3), printed p. 19](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=22).
