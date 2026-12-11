# Spatial regularity of Hairer’s periodic KPZ solution

Use the [rough-path KPZ solution map](../hairer-kpz-regularity-and-renormalized-solution.md), with $h_t=\mathcal S_{\rm R}(h_0,\psi)(t)$ and lifetime $T_\star(h_0,\psi)$ for $h_0\in C^\beta$ and $\psi\in\mathcal X$. Here $\beta>0$ is arbitrarily small as in Theorem 1.3. Let $X$ be the mean-zero part of the base component $Y^b$ of $\psi$ and $\Phi$ the [associated heat convolution](kpz-enhanced-data-space.md). For the stochastic lift these are the centered stationary fields satisfying $(\partial_t-\partial_x^2)X=\Pi_0^\perp\xi$ and $(\partial_t-\partial_x^2)\Phi=\partial_x^2X$.

For each $0<t<T_\star(h_0,\psi)$ one has $h_t-X_t\in C^{1-\beta}$. There is a continuous map $Q:\mathcal X\to C([0,\infty),C^{-\beta})$, independent of the initial condition, such that in the same time range

$$
e^{-2\lambda\Phi_t}\,\partial_x(h_t-X_t)-Q(\psi)_t\in C^{1-\beta}.
$$

The product is the distributional Hölder product in Appendix A.3. The spaces $C^{-\beta}$ use the negative Hölder convention of §1.1: for smooth functions the seminorm uses increments of a spatial primitive divided by $|y-x|^{1-\beta}$, with the space obtained by completion as in that section.

## Depends on

- [Rough-path solution map for the 1D KPZ equation](../hairer-kpz-regularity-and-renormalized-solution.md)
- [Hairer’s KPZ enhanced data space](kpz-enhanced-data-space.md)

## Proof depends on

- [Hairer’s local fixed point for the periodic KPZ remainder](kpz-controlled-remainder-fixed-point.md)
- [Integration of controlled spatial rough paths](controlled-spatial-rough-integration.md)

## Expansion

Record the conjugation identity of Proposition 4.9, the controlled regularity needed in its integral, and the ordinary Hölder product estimate of Proposition A.8. Identify the initial-condition-independent correction displayed in the proof of Theorem 1.3, and keep the assertion at positive times before explosion.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), Theorem 1.3, (11) and Remarks 1.7–1.8, p. 567; §1.1, p. 570; Proposition 4.9 and (88), pp. 604–605; Proposition A.8, p. 659.
