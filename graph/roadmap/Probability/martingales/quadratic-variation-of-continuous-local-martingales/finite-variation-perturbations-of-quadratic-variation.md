# Finite-variation perturbations of quadratic variation

Let $x,a:[0,\infty)\to\mathbb R$ be continuous, with $a$ of bounded variation on every compact interval. For each $n$ let $\pi_n$ be a partition $0=s_0<s_1<\cdots$ with $s_i\to\infty$. Suppose the mesh $\sup_i(s_{i+1}-s_i)$ tends to zero as $n\to\infty$.

Fix $t\ge 0$. For a path $y$ and consecutive points $s<s'$ of $\pi_n$ with $s<t$, put $\Delta_s y=y(s'\wedge t)-y(s)$. Then

$$
\lim_{n\to\infty}\sum_{s\in\pi_n,\ s<t}\Delta_s x\,\Delta_s a=0,
\qquad
\lim_{n\to\infty}\sum_{s\in\pi_n,\ s<t}(\Delta_s a)^2=0.
$$

If $\sum_{s\in\pi_n,\ s<t}(\Delta_s x)^2$ has a finite limit $q$ as $n\to\infty$, then

$$
\lim_{n\to\infty}\sum_{s\in\pi_n,\ s<t}\bigl(\Delta_s(x+a)\bigr)^2=q.
$$

## Depends on

- [Function of bounded variation on a set](../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Proof depends on

- [Continuity on a compact uniform space implies uniform continuity](../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Increments along a partition are bounded by the variation](../../../Analysis/real-functions/integration/riemann-stieltjes-and-gauge-integrals/the-riemann-stieltjes-integral/sum-abs-sub-le-variation.md)

## Sources

- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=124), University of Bonn lecture notes, 15 April 2019, §5.1, p. 96 (partitions and increments), §6.2, Definition 6.4 and Examples (i)–(ii), p. 120 (quadratic sums and perturbations), and §6.4, Example (i) after Lemma 6.17, p. 134 (mixed sums).
