# Fefferman–Graham expansion of Poincaré–Einstein metrics

Given a Riemannian metric $g_{(0)}$ on an $n$-manifold, $n\ge3$, the Einstein equation for $\rho^{-2}(d\rho^2+g_\rho)$ with boundary metric $g_{(0)}$ admits a formal expansion $g_\rho=g_{(0)}+\rho^2g_{(2)}+\cdots$ that $g_{(0)}$ determines locally at every power below $n$, with a possible $\rho^n\log\rho$ obstruction term when $n$ is even.

**Setting.** Let $M$ be a smooth manifold of dimension $n\ge3$ and $g_{(0)}$ a smooth Riemannian metric on $M$. On $M\times(0,\varepsilon)$ consider metrics in **normal form**

$$
g_+=\rho^{-2}\big(d\rho^2+g_\rho\big),
$$

where $g_\rho$ is a one-parameter family of Riemannian metrics on $M$ with $g_\rho\to g_{(0)}$ as $\rho\to0$. If $\rho^2g_+$ extends smoothly and nondegenerately to $\rho=0$, then $g_+$ has smooth conformal infinity $[g_{(0)}]$ there. Mere convergence does not imply smooth compactification. The **Poincaré–Einstein** condition is that $g_+$ is [Einstein](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/is-einstein.md) with [Ricci curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md) $\mathrm{Ric}(g_+)=-n\,g_+$, the normalization of hyperbolic space, whose sectional curvatures are $-1$. Write $P$ for the [Schouten tensor](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/schouten.md) of $g_{(0)}$, $P=\frac{1}{n-2}\big(\mathrm{Ric}-\frac{R}{2(n-1)}g_{(0)}\big)$.

**Theorem.**

1. **Odd $n$.** There is a family $g_\rho$, smooth in $\rho\in[0,\varepsilon)$, with $\mathrm{Ric}(g_+)+n\,g_+=O(\rho^\infty)$ and

    $$
    g_\rho=g_{(0)}+\rho^2g_{(2)}+\rho^4g_{(4)}+\cdots+\rho^{n-1}g_{(n-1)}+\rho^ng_{(n)}+O(\rho^{n+1}),
    $$

    with no odd powers below $\rho^n$. The coefficients $g_{(2j)}$ with $2j<n$ are determined by $g_{(0)}$ through natural tensors built from its curvature and covariant derivatives; $g_{(n)}$ is trace-free and divergence-free with respect to $g_{(0)}$ and otherwise arbitrary; and $g_{(0)}$ and $g_{(n)}$ together determine the whole Taylor expansion of $g_\rho$ at $\rho=0$.
2. **Even $n$.** The Einstein condition, imposed order by order in $\rho$, uniquely determines all coefficients of powers below $n$ from $g_{(0)}$, and the determined part is even in $\rho$: $g_\rho=g_{(0)}+\rho^2g_{(2)}+\cdots+\rho^{n-2}g_{(n-2)}+O(\rho^n(1+|\log\rho|))$. Without a logarithmic term at order $n$, the remainder is $O(\rho^n)$. At order $\rho^n$ the equations have a solution with $g_\rho$ smooth in $\rho$ if and only if the obstruction tensor of $g_{(0)}$ vanishes. In general there is a formal solution to infinite order of the form

    $$
    g_\rho=g_{(0)}+\rho^2g_{(2)}+\cdots+\rho^{n-2}g_{(n-2)}+\rho^n\big(g_{(n)}+h\log\rho\big)+\cdots,
    $$

    where the omitted terms involve higher powers of $\rho$ and of $\log\rho$. The trace-free tensor $h$ is a nonzero constant multiple of the obstruction tensor, and $h$ and the trace of $g_{(n)}$ are determined locally by $g_{(0)}$. The trace-free part of $g_{(n)}$ is free subject to a divergence condition determined by $g_{(0)}$, and with it all higher coefficients are determined.
3. **First coefficient.** For every $n\ge3$, $g_{(2)}=-P$.
4. **Invariance.** The normal form is attached to the representative $g_{(0)}$: replacing $g_{(0)}$ by another metric in its conformal class changes $g_+$, to the orders determined above, by a diffeomorphism that restricts to the identity on $M\times\{0\}$.

In holographic models the coefficients $g_{(0)}$ and $g_{(n)}$ are read as a boundary metric and a stress tensor; that interpretation is outside the statement, which concerns Einstein metrics only. The case $n=2$ is outside this statement.

## Depends on

- [Einstein metric](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/is-einstein.md)
- [Ricci curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)
- [Schouten](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/schouten.md)
- [Conformal infinity of a conformally compact metric](conformal-infinity-of-a-conformally-compact-metric.md)
- [Ambient obstruction tensor in even dimensions](ambient-obstruction-tensor-in-even-dimensions.md)

## Proof depends on

- [Einstein metric](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/is-einstein.md)
- [Ricci curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)
- [Schouten](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/schouten.md)
- [Geodesic normal form of an asymptotically hyperbolic metric](geodesic-normal-form-of-an-asymptotically-hyperbolic-metric.md)
- [Quadratic coefficient of a Poincaré metric in normal form](quadratic-coefficient-of-a-poincare-metric.md)

## Expansion


The [conformal infinity](conformal-infinity-of-a-conformally-compact-metric.md) and [geodesic normal form](geodesic-normal-form-of-an-asymptotically-hyperbolic-metric.md) pages specify the boundary data and collar gauge. The [quadratic coefficient](quadratic-coefficient-of-a-poincare-metric.md) page records the first step of the expansion, and the [ambient obstruction tensor](ambient-obstruction-tensor-in-even-dimensions.md) page defines the tensor and states its properties. The remaining steps are to specify the formal power and logarithmic series, establish odd-dimensional existence and uniqueness with the trace and divergence constraints, derive the even-dimensional logarithmic term and its relation to the obstruction tensor and free data, and show how the formal expansion changes with the boundary representative.

## Sources

- C. Fefferman and C. R. Graham, *The Ambient Metric*, Annals of Mathematics Studies 178, Princeton University Press, 2012 ([arXiv:0710.0919v2](https://arxiv.org/abs/0710.0919v2)), Theorem 3.8, Proposition 4.3, Theorem 4.5 and Theorem 4.8.
- C. R. Graham, "Volume and area renormalizations for conformally compact Einstein metrics", *Rendiconti del Circolo Matematico di Palermo, Serie II, Supplemento* 63 (2000), 31–42 ([arXiv:math/9909042v1](https://arxiv.org/abs/math/9909042v1)), §2, equations (2.7)–(2.10).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.16 (not read; unverified).
