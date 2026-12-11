# Airy sheet variational formula for the KPZ fixed point

For $h_0\in\mathrm{UC}$, let $\mathfrak h(t,x;h_0)$ denote the KPZ fixed point. For each $u\in\mathbb R$ let $\mathfrak d_u$ be the profile that equals $0$ at $u$ and $-\infty$ elsewhere. Use the common narrow-wedge evolution of Example 4.17 and Remark 4.21: evolve the microscopic TASEP wedges, with height equal to zero at each wedge's starting site and decreasing at unit slope on both sides of that site, using the same background family of independent rate-one Poisson site clocks for all starts. In the rescaling (3.1), the wedge's starting site tends to $u$ in the scaled spatial coordinate. Take any joint subsequential limit in distribution of the rescaled wedge height fields at time $1$, as random continuous functions of the two spatial variables with locally uniform convergence, so that $\mathfrak h(1,v;\mathfrak d_u)$ denotes the coupled height in this limit. With the parabola removed from the height, the Airy sheet in the convention of Example 4.17 is $\mathcal A(u,v)=\mathfrak h(1,v;\mathfrak d_u)+(u-v)^2$.

For every fixed $t>0$, as processes in the spatial variable $x$,

$$
\mathfrak h(t,x;h_0)\ \overset{\mathrm{law}}=\ \sup_{y\in\mathbb R}\left\{t^{1/3}\mathcal A(t^{-2/3}x,t^{-2/3}y)-\frac{(x-y)^2}{t}+h_0(y)\right\}.
$$

The equality is at fixed $t$; it does not assert equality as processes in time for a single time-independent sheet.

## Depends on

- [Upper semicontinuous profiles, UC](../uc.md)
- [KPZ fixed point](../kpz-fixed-point.md)
- [The 1:2:3 rescaled TASEP height function](rescaled-tasep-height.md)
- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Independence of sigma-algebras](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Weak convergence of probability laws via bounded continuous tests](../../../convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Convergence of TASEP to the KPZ fixed point](multi-time-convergence.md)
- [Spatial Hölder bound and tightness of rescaled TASEP](spatial-tightness.md)
- [1:2:3 scaling invariance of the KPZ fixed point](../kpz-fixed-point-123-scaling-invariance.md)

## Expansion

Link the coupled narrow-wedge limit (Example 4.17 and Remark 4.21), the fixed point’s preservation of finite maxima (Theorem 4.5(vii)), and the extension from finite-support profiles to general UC profiles in §4.5.

## Remarks

The source's claims beyond the statement above. “The directed landscape was recently constructed in [23] as a (non-explicit) functional of the Airy line ensemble” (Remark 4.23, p. 165).

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); §4.4, (4.14), p. 160 for the narrow-wedge convention; Example 4.17, pp. 162–163, and Remark 4.21 with footnote 29, p. 164, for the shared-clock limit, the parabola convention and the validity for every such limit; Theorem 4.5(vii), p. 154, for preservation of maxima; Theorem 4.18, (4.18), p. 163, and Remarks 4.19 and 4.23, pp. 164–165.
