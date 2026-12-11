# The radius function has infinite maximal average everywhere

Fix $n\ge1$ and put $f(y)=|y|$ on $\mathbb R^n$. For $x\in\mathbb R^n$, let $B(x,r)$ be the open Euclidean ball with center $x$ and radius $r>0$. With $|B|$ denoting Lebesgue volume, the centered maximal function is

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy.
$$

For every $x$ and every fixed finite $r>0$ the average is finite, but $Mf(x)=+\infty$ for **every** $x\in\mathbb R^n$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Spatial mean](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): fix $x$, including $x=0$. For every $r>2|x|$, the inclusion $B(0,r/2)\subset B(x,r)$ bounds the integral below by $\int_{B(0,r/2)}|y|\,dy$.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): in polar coordinates this lower bound is $n\omega_n\int_0^{r/2}\rho^n\,d\rho$, where $\omega_n=|B(0,1)|$. Dividing by $\omega_n r^n$ gives a positive dimensional multiple of $r$, unbounded as $r\to\infty$. For any fixed radius the integrand is bounded by $|x|+r$ on the ball.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§2.1, Definition 2.1 and Remarks 2.2(1), (3), pp. 33–34](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=37).
