# Centered maximal average of an inverse radial power

Let $n\ge1$ and $0<\alpha<n$. On $\mathbb R^n\setminus\{0\}$ put $f(y)=|y|^{-\alpha}$; its value at the single missing point does not affect any ball integral. For $x\in\mathbb R^n$, let $B(x,r)$ be the open Euclidean ball with center $x$ and radius $r>0$. With $|B|$ denoting Lebesgue volume, the centered maximal function is

$$
Mf(x)=\sup_{r>0}\frac{1}{|B(x,r)|}\int_{B(x,r)}|f(y)|\,dy.
$$

There is a finite positive constant $C(n,\alpha)$, independent of $x$, such that

$$
Mf(x)=C(n,\alpha)|x|^{-\alpha}\qquad (x\ne0).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Radial functions on $\mathbb{R}^n$](../../../../Analysis/function-spaces/radial-sobolev-embedding/is-radial.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Spatial mean](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Radial functions on $\mathbb{R}^n$](../../../../Analysis/function-spaces/radial-sobolev-embedding/is-radial.md): for $x\ne0$ put $t=|x|$ and $z=x/t$. Dilation $y=t w$ takes the ball with center $x$ and radius $r$ to the one in $w$ with center $z$ and radius $r/t$; after dividing by volume the average gains exactly $t^{-\alpha}$. The rescaled radii still range over all positive numbers. Orthogonal maps preserve the balls, the integrand and volume, so $Mf(z)$ is constant on the unit sphere, also in dimension one by reflection.
- [Monotonicity of the integral of integrable functions](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): at $|z|=1$, if $0<r<1/2$, then $|y|>1/2$ on $B(z,r)$, so its average is at most $2^\alpha$. For $r\ge1/2$, enlarge the integration region to $B(0,r+1)$ but keep track of the original denominator.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the volume ratio $|B(0,r+1)|/|B(z,r)|=(1+1/r)^n\le3^n$ for $r\ge1/2$. The origin-centered average is $n(r+1)^{-n}\int_0^{r+1}\rho^{n-1-\alpha}\,d\rho=\frac{n}{n-\alpha}(r+1)^{-\alpha}$. This is uniformly bounded in this range and the integral is finite at its lower endpoint because $\alpha<n$. Every ball of positive radius has a positive average, so the common supremum on the sphere is positive.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§2.2, Example 2.8, p. 38](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=41); [Lemma 2.7(3), (5), pp. 37–38, stated homogeneity and dilation rules (proof assigned)](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=40).
