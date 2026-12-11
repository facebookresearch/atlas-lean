# Tangent disks and length measure on a line

Let $H=\mathbb R\times\{0\}$ and give the plane the Radon measure $\mu$ obtained by placing one-dimensional Lebesgue measure $m$ on $H$: for Borel $S\subseteq\mathbb R^2$,

$$
\mu(S)=m\bigl(\{a\in\mathbb R:(a,0)\in S\}\bigr).
$$

For every $a\in\mathbb R$ and $b>0$, take the **closed** disk with center $(a,b)$ and radius $b$. This family covers $H$, although each disk meets $H$ only at $(a,0)$. For every countable subfamily $\mathcal G$,

$$
\mu\!\left(H\cap\bigcup_{D\in\mathcal G}D\right)=0.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Lebesgue measure on the real line](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)

## Proof depends on

- [Atomless measures have null singletons](../../measures/atomless-measures/null-singleton-class.md): each tangency point has zero one-dimensional Lebesgue measure.
- [Countable subadditivity of a measure](../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the union of countably many such intersections is still null.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.1, Example 4.3, p. 88](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=91).
