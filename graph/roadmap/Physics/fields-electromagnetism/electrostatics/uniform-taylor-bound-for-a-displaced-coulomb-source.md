# Uniform Taylor bound for a displaced Coulomb source

Let $\Sigma$ be the smooth compact boundary of a bounded open set in $\mathbb R^3$ with outward unit normal $n$. Put $F_t(y)=y+t n(y)$ and let $J_t(y)$ be its positive area factor for small $t$, with $J_0=1$. Write $H(y)=\operatorname{tr}(dn_y|_{T_y\Sigma})$ for the full trace. For $x\ne y$ set $K(x,y)=1/(4\pi|x-y|)$ and, for $b\in\{0,1\}$, put

$$
L_b(x,y)=n(y)\cdot\nabla_y K(x,y)+bH(y)K(x,y).
$$

For each compact $E\subset\mathbb R^3\setminus\Sigma$ and each integer $k\ge0$ there exist $C\ge0$ and $\delta>0$ such that $F_t(\Sigma)$ misses $E$ for $0<t<\delta$ and

$$
\left|\partial_x^\alpha\left(
 J_t(y)^b K(x,F_t(y))-K(x,y)-tL_b(x,y)
\right)\right|\le C t^2
$$

for all such $t$, all $x\in E$ and $y\in\Sigma$, both choices of $b$, and all triples $\alpha$ of nonnegative integers with sum $|\alpha|\le k$. Here $\partial_x^\alpha$ takes the indicated coordinate derivatives in the observation point, including order zero.

## Depends on

- [Pulling back charge from a parallel surface](charge-pullback-on-a-parallel-surface.md)
- [Free-space fundamental solution of the negative Laplacian](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [How a changing tangent space determines the shape operator](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/normal-derivative.md)

## Proof depends on

- [Gradient of the free-space fundamental solution](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/gradient-of-the-free-space-kernel.md)
- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Expansion

Verify the first derivative at $t=0$ with the gradient in the source variable. Bound the second $t$ derivative after each observation derivative on the whole displaced segment, uniformly in the two points. The bound must use the separation from the diagonal.

## Sources

This result is derived here. See the [comparison theorem](two-limits-of-parallel-charge-layers.md#sources) for the source of the layer conventions.
