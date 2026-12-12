# Caffarelli's contraction theorem

The Brenier optimal transport map from the standard Gaussian onto a measure whose potential is more convex than the Gaussian one is 1-Lipschitz, so Gaussian functional inequalities transfer with the same constants.

**Theorem (Caffarelli's contraction theorem).** Let $\gamma_n$ be the standard Gaussian measure on $\mathbb{R}^n$ and let $\mu(dx)=e^{-V(x)}dx$ be a probability measure such that $x\mapsto V(x)-|x|^2/2$ is convex (for $V\in C^2$ this means $\nabla^2V\ge I$). Let $T=\nabla\varphi$ be the Brenier map pushing $\gamma_n$ forward to $\mu$, the $\gamma_n$-almost everywhere defined gradient of a convex function $\varphi$. Then $T$ has a representative that is $1$-Lipschitz on $\mathbb{R}^n$:

$$
|T(x)-T(y)|\le|x-y|\qquad\text{for all }x,y\in\mathbb{R}^n .
$$

Consequently, if $F$ is $L$-Lipschitz then $F\circ T$ is $L$-Lipschitz, so the Gaussian isoperimetric inequality, the Poincaré inequality with constant $1$ and the logarithmic Sobolev inequality with constant $2$ hold for $\mu$.

## Expansion

The Brenier potential solves the Monge-Ampère equation $e^{-|x|^2/2}(2\pi)^{-n/2}=e^{-V(\nabla\varphi)}\det\nabla^2\varphi$. Caffarelli applies a maximum principle to the second directional derivative $\partial_{ee}\varphi$ at its maximum point, using the convexity assumption on $V$ to show $\partial_{ee}\varphi\le1$, which is the Lipschitz bound; regularity theory for Monge-Ampère justifies the computation, and approximation handles the general case. Pages needed: Brenier's theorem, the Monge-Ampère equation for the transport potential and the maximum-principle computation.

## Depends on

- [Gaussian Poincaré inequality](gaussian-poincare-inequality.md)
- [Gross' logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/kl-div-with-density-std-gaussian-le.md)

## Proof depends on

- [Gaussian Poincaré inequality](gaussian-poincare-inequality.md)
- [Gross' logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/kl-div-with-density-std-gaussian-le.md)
- [Gaussian isoperimetric inequality](../isoperimetric-and-correlation-inequalities/gaussian-isoperimetric-inequality.md)

## Sources

- L. A. Caffarelli, Monotonicity properties of optimal transportation and the FKG and related inequalities, Communications in Mathematical Physics 214 (2000), 547-563, main theorem, <https://doi.org/10.1007/s002200000257>
