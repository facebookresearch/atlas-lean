# Stokes’ formula on a coordinate half-space

Write $H^n=\mathbb R^{n-1}\times[0,\infty)$ with its standard orientation, $n\geq1$, and let $i(x')=(x',0)$. For a real $(n-1)$-form $\omega$ of class $C^1$ up to the boundary and compactly supported in $H^n$, the exterior derivative has integral

$$\int_{H^n}d\omega=\int_{\partial H^n}i^*\omega.$$

The right-hand integral uses the outward-first orientation. In the standard order on the first $n-1$ coordinates its sign is $(-1)^n$. Coefficients need only have local $C^1$ extensions at the boundary: the formula does **not** require a zero extension through $x_n=0$ to be differentiable.

## Proof

Write $\omega=\sum_{j=1}^n f_j\,dx_1\wedge\cdots\wedge\widehat{dx_j}\wedge\cdots\wedge dx_n$, with the unomitted factors in increasing order. The coefficient of the volume form in $d\omega$ is $\sum_j(-1)^{j-1}\partial_j f_j$. Take a rectangle large enough that the supports miss all its exterior faces except possibly $x_n=0$. Fubini allows the differentiated coordinate to be integrated first. If $j<n$, its two endpoint values vanish and the corresponding form also restricts to zero on the boundary because it contains $dx_n$. If $j=n$, integration from $0$ to the top of the rectangle gives $-f_n(x',0)$. Multiplying by $(-1)^{n-1}$ leaves $(-1)^n f_n(x',0)$, exactly the boundary density. Compact support justifies the one-dimensional endpoint evaluations and all the changes of order.

## Depends on

- [Real differential forms up to a smooth boundary](real-differential-forms-up-to-a-smooth-boundary.md)
- [Outward-first orientation of the boundary](outward-first-boundary-orientation.md)
- [Integral of a compactly supported top form](integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Interchanging the order of iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Integral of an integrable derivative](../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/abs/1604.07862v1), chapter 2, §1, Theorem 1.1, pp. 13–14, for the coordinate calculation.
- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, §9.1, Example 9.6, for the sign of the boundary of the upper half-space.
- [Tau Ceti differential-geometry roadmap, §5.3](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1735-L1743), where the local half-space formula enters the manifold proof.
