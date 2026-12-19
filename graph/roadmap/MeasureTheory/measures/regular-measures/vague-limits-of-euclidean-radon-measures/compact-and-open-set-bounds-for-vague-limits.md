# Compact and open set bounds for vague limits

Suppose positive Radon measures $\mu_j$ on $\mathbb R^n$ converge to a positive Radon measure $\mu$ against every real continuous function of compact support. Then

$$
\limsup_{j\to\infty}\mu_j(K)\le\mu(K)\quad\text{for every compact }K\subseteq\mathbb R^n,
$$

and

$$
\mu(U)\le\liminf_{j\to\infty}\mu_j(U)\quad\text{for every open }U\subseteq\mathbb R^n.
$$

## Depends on

- [Vague convergence on compactly supported tests](vague-convergence-on-compactly-supported-tests.md)
- [Regular measure](../radon-measures/regular.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Urysohn's lemma](../../../../Topology/general-topology/urysohn-lemma.md): for compact $K$ inside open $U$, choose a bounded open neighborhood $V$ of $K$ with $\overline V\subset U$ and separate $K$ from $\mathbb R^n\setminus V$ by a cutoff between zero and one.
- [Monotonicity of the integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): compare the cutoff with the indicators of $K$ and $U$ before taking limits.
- [Integral of a constant on a set](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the integral of each indicator is the corresponding set mass.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.3, Lemma 5.14(1)–(2) and proof, p. 132](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=135).
