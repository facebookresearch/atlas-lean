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
- [Sine basis functions on $[0, 1]$](../../../Analysis/ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)

## Proof sketch

Rescale the orthonormal sine basis on the unit interval to $\sqrt{2/L}\sin(j\pi x/L)$. Projecting $g$ gives the coefficients $b_j$ in the unnormalized sine series. Each mode has second derivative $-(j\pi/L)^2$ times itself, so its initial coefficient acquires the displayed exponential factor. On $t\ge\tau>0$, even after one time derivative or two spatial derivatives the series converges uniformly: by Cauchy–Schwarz the coefficients are bounded and the Gaussian factor dominates each resulting power of $j$. Thus the PDE and the end conditions hold termwise. For the initial trace, Parseval gives the squared error as $(L/2)\sum_j |b_j|^2|e^{-a^2(j\pi/L)^2t}-1|^2$. The coefficient squares are summable and each multiplier tends to zero, so the error tends to zero.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../Analysis/ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale to the physical interval to obtain the coefficients and the square-sum identity.
- [Second spatial derivative of a heat mode](../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/continuum-balances/iterated-deriv-two-heat-mode.md): rescale the spatial coordinate and diffusivity for each separated mode.

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§2.12, Theorem 2.66, p. 53](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=56); [§5.4, eigenfunction expansion (5.12) and its square-integrable initial data, pp. 156–157](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=159).

## Related topics

- [Single-mode solution of the Dirichlet heat equation](../../../Analysis/partial-differential-equations/heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md)
