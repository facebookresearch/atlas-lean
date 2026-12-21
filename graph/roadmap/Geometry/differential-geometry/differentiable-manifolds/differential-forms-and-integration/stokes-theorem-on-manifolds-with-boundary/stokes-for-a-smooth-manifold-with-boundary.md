# Stokes’ theorem for a smooth manifold with boundary

Let $M$ be an oriented, Hausdorff, second-countable smooth real manifold of dimension $n\geq 1$, with smooth boundary and no corners. Let $\omega$ be a real $(n-1)$-form of class $C^1$ up to the boundary, with compact support in $M$. Give $\partial M$ the outward-first orientation and write $j:\partial M\hookrightarrow M$ for the inclusion. Then

$$\int_M d\omega=\int_{\partial M}j^*\omega.$$

Here $j^*\omega$ acts on tangent vectors to the boundary, not on an additional normal vector. In dimension one the boundary integral is a signed sum of values at points. Compactness of $M$ itself is unnecessary; if $M$ is compact the support condition is automatic.

## Proof

Choose a smooth partition of unity subordinate to interior charts and boundary charts. Only finitely many of its functions meet the compact support of $\omega$. The forms $\rho_i\omega$ therefore give a finite sum equal to $\omega$, and the sum of their exterior derivatives is $d\omega$. In particular the terms involving $d\rho_i$ do not contribute to the sum.

In a boundary chart, pull a summand back to the parameter half-space. Its support is a compact subset of the relative chart domain, so it extends by zero **within the half-space** across the edge of that domain. There is no zero extension across the manifold boundary. Differentiation commutes with this coordinate calculation: use the usual chain rule and alternation in the interior, then continuity of the coefficients and their first derivatives up to the boundary. Apply the coordinate half-space formula. The chart’s orientation sign multiplies both integrals, because an outward vector is carried to an outward vector under a boundary chart. An interior summand has zero boundary integral; each coordinate derivative of its compactly supported coefficient also integrates to zero. Sum the local identities.

For an increasing interval $[a,b]$, this gives $\int_a^b df=f(b)-f(a)$. By contrast the constant $0$-form $1$ on the noncompact ray $[0,\infty)$ has $d1=0$ but signed boundary integral $-1$: the support hypothesis cannot simply be dropped.

## Depends on

- [Real differential forms up to a smooth boundary](real-differential-forms-up-to-a-smooth-boundary.md)
- [Outward-first orientation of the boundary](outward-first-boundary-orientation.md)
- [Integral of a compactly supported top form](integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Stokes’ formula on a coordinate half-space](stokes-on-a-coordinate-half-space.md)
- [Existence of smooth partitions of unity](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)

## Sources

- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/abs/1604.07862v1), chapter 2, §2, Theorem 2.1 and the compact-support discussion, pp. 14–15.
- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, §9.2, Theorem 9.9.
- [Tau Ceti differential-geometry roadmap, §5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1735-L1749), for the $C^1$, compact-support formulation and the boundary inclusion.
