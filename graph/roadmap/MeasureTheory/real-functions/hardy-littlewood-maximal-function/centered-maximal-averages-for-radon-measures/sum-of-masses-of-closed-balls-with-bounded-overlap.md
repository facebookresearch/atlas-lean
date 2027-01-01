# Sum of masses of closed balls with bounded overlap

Let $n\ge1$ and let $\nu$ be a positive Radon measure on $\mathbb R^n$. Let $\mathcal G$ be an at most countable family of closed Euclidean balls $C(x,r)=\{y:|y-x|\le r\}$ of positive radius. Suppose each point of $\mathbb R^n$ belongs to at most $P$ members of $\mathcal G$, where $P$ is a positive integer. Then

$$
\sum_{C\in\mathcal G}\nu(C)\le P\,\nu\left(\bigcup_{C\in\mathcal G}C\right).
$$

The sum is nonnegative and may be infinite. The empty family gives zero on both sides.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Regular measure](../../../measures/regular-measures/radon-measures/regular.md)
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Integrating a countable sum of nonnegative functions](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Integral of a constant on a set](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Monotonicity of the integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§4.1, display following Theorem 4.2, p. 88](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=91), from the sum of the measures of the selected balls to the multiplicity bound times the measure of their union. This part uses only countability and the displayed bound on the sum of the indicators, not the selection of the balls. The [theorem on p. 87](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=90) specifies closed balls.
