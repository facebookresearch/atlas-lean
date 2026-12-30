# 1:2:3 scaling invariance of the KPZ fixed point

The KPZ fixed point is invariant in law under the 1:2:3 rescaling of height, space and time.

Let $\mathfrak{h}(t,x;\mathfrak{h}_0)$ denote the height at time $t\ge 0$ and position $x\in\mathbb R$ of the KPZ fixed point started from $\mathfrak{h}_0\in\mathrm{UC}$. For each $\alpha>0$ the following equality in law holds jointly in $t$ and $x$:

$$
\alpha\, \mathfrak{h}\bigl(\alpha^{-3} t,\; \alpha^{-2} x;\; \alpha^{-1} \mathfrak{h}_0(\alpha^2 \cdot)\bigr) \stackrel{d}{=} \mathfrak{h}(t, x; \mathfrak{h}_0).
$$

The initial profile on the left sends $y$ to $\alpha^{-1}\mathfrak{h}_0(\alpha^2 y)$, with $-\infty$ unchanged by multiplication by a positive number.

## Depends on

- [Upper semicontinuous height profiles $\mathrm{UC}$](uc.md)
- [KPZ fixed point](kpz-fixed-point.md)

## Proof depends on

- [KPZ fixed point data](kpzfixed-point.md): the transition formula on [height cylinders](height-cylinder.md), support on [continuous profiles](is-continuous-profile.md) at positive times and the [Markov law](is-markov-law.md).
- [Brownian scaling](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/brownian-scaling.md) and [the Borel σ-algebra on continuous paths](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/borel-sigma-algebra-of-continuous-maps.md).
- [Brownian paths with variance rate two](brownian-path.md) and [hypograph hitting times](hypograph-hitting-time.md).
- [Airy kernel](airy-kernel.md), [Brownian hitting integrand](brownian-hitting-integrand.md) and [Brownian hitting kernel](brownian-hitting-kernel.md).
- [Scattering integrand](scattering-integrand.md) and [extended scattering kernel](extended-scattering-kernel.md).
- [Fredholm integrand](fredholm-integrand.md), [Fredholm coefficients](fredholm-coefficient.md) and [the Matetski–Quastel–Remenik probability formula](mqr-probability.md).
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md) and [Haar integral under scalar dilation](../../../Combinatorics/elementary-enumeration/analytic-combinatorics/smooth-multiple-and-cone-point-asymptotics/cone-point-asymptotics/haar-integral-under-scalar-dilation.md).
- [Uniqueness of finite measures on $\mathbb R^d$ from lower orthants](../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/ext-of-iic-pi.md).
- [Local convergence of profiles](locally-ucconverges.md) in terms of [restricted hypographs](local-hypograph.md).

## Sources

- K. Matetski, J. Quastel, and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, Theorem 4.5(i).
