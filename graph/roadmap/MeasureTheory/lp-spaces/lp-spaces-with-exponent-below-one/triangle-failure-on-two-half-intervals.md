# Failure of the triangle inequality on two half-intervals

Fix $0<p<1$. For a Lebesgue-measurable $h:\mathbb R\to\mathbb R$ with $\int_{\mathbb R}|h|^p\,dx<\infty$, write $Q_p(h)=(\int_{\mathbb R}|h|^p\,dx)^{1/p}$. Take $f=\mathbf 1_{[0,1/2)}$ and $g=\mathbf 1_{[1/2,1]}$. The half-intervals are disjoint and $f+g=\mathbf 1_{[0,1]}$. Hence

$$
Q_p(f)=Q_p(g)=2^{-1/p},\qquad Q_p(f)+Q_p(g)=2^{1-1/p}<1=Q_p(f+g).
$$

The functional $Q_p$ has ordinary homogeneity, $Q_p(ah)=|a|Q_p(h)$, but fails the norm triangle inequality. On the almost-everywhere classes in $L^p(\mathbb R)$ it is instead

$$
d_p(u,v)=Q_p(u-v)^p=\int_{\mathbb R}|u-v|^p\,dx
$$

that is a metric. For real scalars $a$, it satisfies $d_p(au,av)=|a|^p d_p(u,v)$, so this particular distance is not the distance of a norm on this vector space.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Indicator function of a set](../../../Algebra/algebraic-identities/indicator-one.md)
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Metric on a set, as a function](../../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/is-metric-fn.md): apply the metric axioms to the set of almost-everywhere classes.

## Proof depends on

- [Additivity of the integral when one function is measurable](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Lebesgue measure of a closed interval](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Lebesgue measure with the left endpoint included](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/left-closed-interval.md)
- [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): each half-interval has Lebesgue length $1/2$ and their union has length one. A positive power of an indicator is the same indicator, so their $p$-th power integrals are $1/2$, $1/2$ and $1$.
- [Monotonicity of the integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): apply the ordinary absolute-value triangle inequality, monotonicity of the positive power, and $(s+t)^p\le s^p+t^p$ for $s,t\ge0$ from (1.30). Integrating gives $d_p(u,w)\le d_p(u,v)+d_p(v,w)$; taking $v=0$ bounds the distance by two finite integrals. The integrands are measurable and changing representatives leaves them unchanged almost everywhere. Symmetry and the scalar law follow from absolute values.
- [A nonnegative function with integral zero vanishes almost everywhere](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): $d_p(u,v)=0$ holds exactly when $|u-v|^p=0$ almost everywhere, that is, when $u$ and $v$ are the same class. For two distinct classes, doubling both arguments scales the distance by $2^p$, rather than by $2$.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§1.3, disjoint half-interval example, Lemma 1.29, inequality (1.30) and the following metric discussion, printed pp. 13–14](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=17).
- Pinned Mathlib supplies the [scalar subadditivity of powers between zero and one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/MeanInequalitiesPow.lean#L209-L214). Its [inhomogeneous quantity equals the powered $L^p$ quantity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean#L267-L274) for $0<p\le1$, and [satisfies the triangle bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean#L93-L95). These cover the powered inequality, not the strict counterexample for the unpowered quantity.

## Related topics

- [An integral inequality for $p$-th powers with $0 < p < 1$](integral-abs-rpow-sub-rpow-le-integral-r.md)
