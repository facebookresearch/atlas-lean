# Monge–Ampère measure of a convex function

Let $U\subseteq\mathbb R^n$ be open and convex, and let $u:U\to\mathbb R$ be convex. Identify linear functionals with vectors by the Euclidean inner product. For $x\in U$ put

$$
\partial u(x)=\{p\in\mathbb R^n : u(z)\ge u(x)+p\cdot(z-x)\text{ for every }z\in U\}.
$$

The Monge–Ampère measure $\mu_u$ on $U$ is given on Borel sets $E\subseteq U$ by

$$
\mu_u(E)=|\partial u(E)|,\qquad \partial u(E)=\bigcup_{x\in E}\partial u(x),
$$

where $|\cdot|$ denotes Lebesgue volume in $\mathbb R^n$.

## Depends on

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Convex and strictly convex functions](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Subdifferential of a convex function](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Sources

- G. De Philippis and A. Figalli, [*The Monge–Ampère equation and its link to optimal transportation*](https://arxiv.org/pdf/1310.6167v1), Bull. Amer. Math. Soc. 51 (2014), arXiv:1310.6167v1, §2.1, p. 4, (2.2).
