# Airy sheet variational formula for the KPZ fixed point

For $h_0\in\mathrm{UC}$, let $\mathfrak h(t,x;h_0)$ denote the KPZ fixed point. For each $u\in\mathbb R$ let $\mathfrak d_u$ be the profile that equals $0$ at $u$ and $-\infty$ elsewhere. The Airy sheet $\mathcal A$ is normalized as in the common narrow-wedge evolution of Example 4.17: $\mathcal A(u,v)=\mathfrak h(1,v;\mathfrak d_u)+(u-v)^2$, with the wedge evolutions coupled as in §4.5, not independent for different $u$.

For every fixed $t>0$, as processes in the spatial variable $x$,

$$
\mathfrak h(t,x;h_0)\ \overset{\mathrm{law}}=\ \sup_{y\in\mathbb R}\left\{t^{1/3}\mathcal A(t^{-2/3}x,t^{-2/3}y)-\frac{(x-y)^2}{t}+h_0(y)\right\}.
$$

The equality is at fixed $t$; it does not assert equality as processes in time for a single time-independent sheet.

## Depends on

- [Upper semicontinuous profiles, UC](../uc.md)
- [KPZ fixed point](../kpz-fixed-point.md)

## Proof depends on

- [Convergence of TASEP to the KPZ fixed point](multi-time-convergence.md)
- [Spatial Hölder bound and tightness of rescaled TASEP](spatial-tightness.md)
- [1:2:3 scaling invariance of the KPZ fixed point](../kpz-fixed-point-123-scaling-invariance.md)

## Expansion

Link the coupled narrow-wedge limit (Example 4.17 and Remark 4.21), the fixed point’s preservation of finite maxima (Theorem 4.5(vii)), and the extension from finite-support profiles to general UC profiles in §4.5.

## Remarks

The source's claims beyond the statement above. “The directed landscape was recently constructed in [23] as a (non-explicit) functional of the Airy line ensemble” (Remark 4.23, p. 165).

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); §4.4, (4.14), p. 160 for the narrow-wedge convention; Example 4.17, pp. 162–163 and Remark 4.21, p. 164 for the Airy sheet; Theorem 4.18, (4.18), p. 163, and Remarks 4.19 and 4.23, pp. 164–165.
