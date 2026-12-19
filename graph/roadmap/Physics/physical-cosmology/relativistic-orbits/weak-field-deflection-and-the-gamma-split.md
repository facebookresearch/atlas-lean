# First-order light deflection in a weak isotropic field and its split

In a static, spherically symmetric weak field $-(1-2M/r'+\dots)\,dt^2 + (1+2\gamma M/r'+\dots)\,|d\mathbf x|^2$, a light ray with impact parameter $b$ is deflected by $2(1+\gamma)M/b$ to first order; general relativity has $\gamma = 1$, giving $4M/b$.

Work in geometric units. Consider a static, spherically symmetric, asymptotically flat metric in isotropic coordinates,

$$ds^2 = -A'(r')\,dt^2 + B'(r')\big(dr'^2 + r'^2\,d\Omega^2\big),$$

with $A'$, $B'$ positive and smooth outside the body, and with weak-field expansions

$$A'(r') = 1 - \frac{2M}{r'} + O\Big(\frac{M^2}{r'^2}\Big),\qquad B'(r') = 1 + \frac{2\gamma M}{r'} + O\Big(\frac{M^2}{r'^2}\Big),$$

for a mass parameter $M>0$ and a constant $\gamma$, the Eddington–Robertson parameter. For a null geodesic that comes from and returns to infinity, staying outside the body, with impact parameter $b$, let $\alpha$ be the angle between its asymptotic directions, the bending integral of the metric. Then, as $M/b\to0$ with $\gamma$ and the higher coefficients fixed,

$$\alpha = 2(1+\gamma)\frac{M}{b} + O\Big(\frac{M^2}{b^2}\Big).$$

For the [Schwarzschild metric](../black-holes/schwarzschild-metric.md), $\gamma = 1$ and $\alpha = 4M/b + O(M^2/b^2)$.

**The split of the first-order term.** The part $2M/b$ is the deflection when the spatial part is flat ($\gamma = 0$), so it comes from $g_{tt}$ alone. It is what a derivation from the equivalence principle produces (Einstein 1911). The other $2\gamma M/b$ comes from the spatial curvature $g_{ij}$. This split depends on the coordinates; only the total angle between the asymptotic directions is invariant.

## Remarks

The bending integral of a static spherically symmetric metric comes as for Schwarzschild: on the equatorial plane $t$ and $\varphi$ are cyclic, which gives the constants $E$ and $L$, and the null condition gives $d\varphi/dr$, as on [the null orbit page](geodesics-of-the-schwarzschild-metric/null-orbit-equation.md) with general $A$, $B$. Rewrite the metric in the standard form $-A(r)\,dt^2 + B(r)\,dr^2 + r^2\,d\Omega^2$ with $r^2 = B'(r')r'^2$; then $A = 1 - 2a_1M/r + O(M^2/r^2)$ and $B = 1 + 2b_1M/r + O(M^2/r^2)$ with $a_1 = 1$ and $b_1 = \gamma$. Insert these into the bending integral $2\int_{r_0}^\infty r^{-2}\sqrt{AB/(b^{-2}-A/r^2)}\,dr - \pi$ and expand to first order in $M/r_0$; then express $r_0$ in terms of $b$. The first-order coefficient is $2(a_1+b_1)$.

## Depends on

- [Schwarzschild metric](../black-holes/schwarzschild-metric.md)

## Proof depends on

- [Bending integral of a static spherically symmetric metric](bending-integral-of-a-static-spherically-symmetric-metric.md), for the bending angle $\alpha$ as an integral
- [First-order coefficients of the standard and isotropic forms of a weak static field](standard-and-isotropic-first-order-coefficients.md), for $a_1 = \alpha' = 1$ and $b_1 = \gamma$
- [First-order bending angle of a weak static spherically symmetric field](first-order-bending-angle-of-a-weak-static-field.md), for the first-order coefficient $2(a_1+b_1)$

## Sources

- C. R. Keeton and A. O. Petters, Formalism for testing theories of gravity using lensing by compact objects: Static, spherically symmetric case, *Physical Review D* 72 (2005) 104006, [arXiv:gr-qc/0511019v1](https://arxiv.org/abs/gr-qc/0511019v1), pp. 4–7 of the arXiv version: the bending integral (15) of a static spherically symmetric metric, the PPN series (26)–(31) in standard and isotropic form, the correspondence $a_1 = \alpha'$, $b_1 = \gamma'$ (35)–(36), with $\alpha' = 1$ by normalization, and the first-order coefficient $A_1 = 2(a_1+b_1)$, Eqs. (47)–(48), [doi:10.1103/PhysRevD.72.104006](https://doi.org/10.1103/PhysRevD.72.104006).
- C. M. Will, The Confrontation between General Relativity and Experiment, *Living Reviews in Relativity* 17 (2014) 4, [arXiv:1403.7377v1](https://arxiv.org/abs/1403.7377v1), §4.1.1, Eq. (59) and the paragraph after Eq. (61), p. 40: the deflection $\tfrac12(1+\gamma)\,4M/d$, and the equivalence-principle derivation (Einstein 1911) giving only the "1/2" part, the rest coming from space curvature, [doi:10.12942/lrr-2014-4](https://doi.org/10.12942/lrr-2014-4).
