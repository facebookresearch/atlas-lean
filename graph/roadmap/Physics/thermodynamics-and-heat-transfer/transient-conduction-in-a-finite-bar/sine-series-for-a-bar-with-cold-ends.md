# Sine series for a bar with cold ends

Consider a thin, uniform bar of length $L>0$ with insulated lateral surface, no internal heat source, and both ends held at temperature zero. Let $a^2>0$ be its constant thermal diffusivity. For real initial temperature $g\in L^2(0,L)$ (Lebesgue measure), put

$$
b_j=\frac{2}{L}\int_0^L g(y)\sin(j\pi y/L)\,dy,\qquad j=1,2,\ldots .
$$

At positive time the temperature is

$$
u(x,t)=\sum_{j=1}^{\infty} b_j e^{-a^2(j\pi/L)^2t}\sin(j\pi x/L),\qquad 0\le x\le L,\quad t>0.
$$

It satisfies $u_t=a^2u_{xx}$ for $0<x<L$, $u(0,t)=u(L,t)=0$ for $t>0$, and $u(\cdot,t)\to g$ in $L^2(0,L)$ as $t\downarrow0$. No endpoint values of the initial $L^2$ class are required.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sine basis functions on $[0, 1]$](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale to the physical interval to obtain the coefficients and the square-sum identity.
- [Second spatial derivative of a heat mode](../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/continuum-balances/iterated-deriv-two-heat-mode.md): rescale the spatial coordinate and diffusivity for each separated mode.
- [Has Deriv At heat Mode time](../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/continuum-balances/has-deriv-at-heat-mode-time.md): at diffusivity $a^2$ the time derivative of the $j$th rescaled mode is $-a^2(j\pi/L)^2$ times the mode.
- [Absolute convergence of the cold-end heat series](absolute-convergence-of-the-cold-end-heat-series.md)

## Expansion


The absolute convergence estimate gives a summable majorant for the undifferentiated series at every positive time. Establish summable bounds for the first time derivative and the first two spatial derivatives of the terms on strips bounded away from $t=0$, then use those bounds to justify termwise differentiation in Theorem 2.66. Verify the initial trace in $L^2(0,L)$ using the eigenfunction expansion (5.12).

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§2.12, Theorem 2.66, p. 53](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=56); [§5.4, eigenfunction expansion (5.12) and its square-integrable initial data, pp. 156–157](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=159). Theorem 2.66 states the interval formula and assigns its separation-of-variables proof to the exercises. The $L^2$ interpretation uses (5.12); no pointwise assertion at $t=0$ for arbitrary $L^2$ data is intended.

## Related topics

- [Single-mode solution of the Dirichlet heat equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md)
