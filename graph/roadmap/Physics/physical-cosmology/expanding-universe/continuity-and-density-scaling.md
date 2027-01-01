# Cosmological continuity and density scaling at constant $w$

On an open time interval $I$, take a smooth Robertson–Walker metric $g=-dt^2+a(t)^2\gamma_k$, where $a>0$ and the spatial three-metric $\gamma_k$ has constant sectional curvature $k\in\{-1,0,1\}$. Set the light speed to one. Write $H=\dot a/a$, with dots denoting derivatives in cosmic time $t$.

Consider a perfect fluid moving with $u=\partial_t$. Let $\rho(t)>0$ be its smooth rest energy density and impose $p(t)=w\rho(t)$ on its pressure, with $w\in\mathbb R$ constant. Assume separate conservation of its stress-energy tensor $T$: $\nabla^a T_{ab}=0$, where $\nabla$ denotes Levi-Civita differentiation for $g$.

Then the continuity law takes the following differential and integrated forms:

$$
\dot\rho+3H(\rho+p)=0,\qquad
\rho(t)=\rho(t_0)\left(\frac{a(t_0)}{a(t)}\right)^{3(1+w)}
\quad(t,t_0\in I).
$$

This includes $w=-1$, for which the energy density is constant.

## Depends on

- [Sectional curvature](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md): the curvature of each tangent two-plane for $\gamma_k$.
- [Perfect-fluid stress tensor](../general-relativity-foundations/perfect-fluid-stress-energy.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Coordinate Christoffel symbols](../rotating-black-holes/coord-christoffel.md): for the divergence of $\partial_t$.
- [Energy projection of fluid conservation](../general-relativity-foundations/perfect-fluid-conservation-projections.md)
- [Derivative of a power law on positive arguments](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Related reading

- [Conformal flatness of Robertson–Walker spacetimes](../../relativity-and-mathematical-physics/conformal-infinity-and-cosmology/flrw-conformally-flat.md)

## Sources

- C. G. Tsagas, A. Challinor and R. Maartens, [*Relativistic cosmology and large-scale structure*](https://arxiv.org/pdf/0705.4397v3#page=22), Physics Reports 465 (2008), 61–147, authors' in-press manuscript [arXiv:0705.4397v3](https://arxiv.org/abs/0705.4397v3) (3 July 2008), §§1.4.1–1.4.2, pp. 21–22, (1.4.1)–(1.4.3); §1.4.4, pp. 24–25, (1.4.14), the $w=-1$ case and the paragraph before (1.4.16) extending the scaling to every curvature. Here $a_0$ and $\rho_0$ refer to $t_0$. The factor three in $H=3\dot a/a$ just after (1.4.1) is a typo: §1.4.2 uses $H=\dot a/a$ and expansion scalar $3H$.
- For comparison, S. M. Carroll, [*The Cosmological Constant*](https://arxiv.org/pdf/astro-ph/0004075v2#page=8), [Living Reviews in Relativity 4 (2001), 1](https://link.springer.com/article/10.12942/lrr-2001-1) (not read; unverified). The locator is for the manuscript, arXiv:astro-ph/0004075v2, §2.1, p. 8, (24)–(26), for a conserved component.
- D. Tong, [*General Relativity*](https://davidtong.org/pdfs/teaching/general-relativity/gr.pdf#page=210), Cambridge, Michaelmas 2019, PDF dated 24 November 2026, §§4.6.1–4.6.2, pp. 200, 203, the connection coefficients between (4.63) and (4.64), the comoving divergence calculation and (4.65).
