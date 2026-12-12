# Non-reversible divergence-free shear-flow diffusion on $\mathbb{T}^2$

A periodic shear flow $b(y_1, y_2) = (u(y_2), 0)$ on $\mathbb{T}^2$ with mean-zero $u$ is divergence-free and preserves uniform Lebesgue measure, yet breaks reversibility because its drift is non-gradient whenever $u$ is non-constant.

Let $u \in C^\infty(\mathbb{T}^1, \mathbb{R})$ satisfy the centering condition $\int_0^1 u(y_2)\,dy_2 = 0$, and define the periodic shear velocity field $b : \mathbb{T}^2 \to \mathbb{R}^2$ by

$$
b(y_1, y_2) := \bigl(u(y_2),\, 0\bigr).
$$

For $\varepsilon > 0$, initial point $x_0 = (x_0^{(1)}, x_0^{(2)}) \in \mathbb{R}^2$, and a standard two-dimensional Brownian motion $W_t = (W_t^{(1)}, W_t^{(2)})$, the **periodic shear-flow diffusion** $X^\varepsilon_t = (X_t^{\varepsilon,1}, X_t^{\varepsilon,2}) \in \mathbb{R}^2$ solves

$$
dX_t^{\varepsilon,1} = \frac{1}{\varepsilon} u\!\left(\frac{X_t^{\varepsilon,2}}{\varepsilon}\right) dt + \sqrt{2}\, dW_t^{(1)}, \qquad dX_t^{\varepsilon,2} = \sqrt{2}\, dW_t^{(2)}, \qquad X^\varepsilon_0 = x_0.
$$

Its fast torus generator $\mathcal{L} = \Delta_y + u(y_2)\partial_{y_1}$ satisfies $\nabla_y \cdot b = \partial_{y_1} u(y_2) = 0$, so the uniform probability measure $dy_1\,dy_2$ on $\mathbb{T}^2$ is invariant ($\mathcal{L}^* 1 = 0$). However, the vorticity $\partial_{y_1} b_2 - \partial_{y_2} b_1 = -u'(y_2)$ does not vanish when $u$ is non-constant; hence $b$ is not a gradient field, the stationary probability flux $J = b$ is nonzero, and $\mathcal{L}$ is **not** reversible with respect to $dy_1\,dy_2$.

## Depends on

- [Centering condition and diffusive homogenization scaling](../fast-slow-averaging-and-homogenization/centering-condition-and-diffusive-scaling.md)
- [Rotational drifts share the Gibbs stationary density](../../../stochastic-calculus/fokker-planck-equation/divergence-flux-rotational-gibbs.md)
- [An explicit rotational drift with nonzero flux](../../../stochastic-calculus/fokker-planck-equation/exists-rotational-flux-ne-zero.md)

## Proof depends on

- [Centering condition and diffusive homogenization scaling](../fast-slow-averaging-and-homogenization/centering-condition-and-diffusive-scaling.md)
- [Rotational drifts share the Gibbs stationary density](../../../stochastic-calculus/fokker-planck-equation/divergence-flux-rotational-gibbs.md)
- [An explicit rotational drift with nonzero flux](../../../stochastic-calculus/fokker-planck-equation/exists-rotational-flux-ne-zero.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 13, Section 13.6.2, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- M. Avellaneda and A. J. Majda, *An integral representation and bounds on the effective diffusivity in passive advection by laminar and turbulent flows*, Comm. Math. Phys. 138 (1991), 339–391, Section 2, [Springer](https://doi.org/10.1007/BF02099496).
