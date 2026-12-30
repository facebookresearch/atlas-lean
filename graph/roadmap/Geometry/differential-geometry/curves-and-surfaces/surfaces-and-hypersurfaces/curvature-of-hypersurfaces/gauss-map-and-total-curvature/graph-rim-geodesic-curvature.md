# Signed geodesic curvature of a lifted plane rim

Let $D$ be a bounded plane domain whose boundary is a smooth simple closed curve, and let $f$ be smooth near $\overline D$. Parametrize $\partial D$ by plane arclength $s$, with $D$ on the left, and write the parametrization as $c(s)$. Let $\nu$ be the outward plane unit normal, and take the signed plane curvature $\kappa_0$ with convention $c''=-\kappa_0\nu$. Put $\varphi(s)=f(c(s))$, $b(s)=\nabla f(c(s))\cdot\nu(s)$, and $Y(s)=(c(s),\varphi(s))$. Along the lifted curve let $N$ be the upward unit normal of the graph, $\ell$ its arclength increasing with $s$, and $T=dY/d\ell$ its unit tangent. Define the signed geodesic curvature by $\kappa_g=(dT/d\ell)\cdot(N\times T)$. At the point $Y(s)$ it is

$$
\kappa_g=\frac{\kappa_0(s)(1+\varphi'(s)^2)-b(s)\varphi''(s)}{\sqrt{1+\varphi'(s)^2+b(s)^2}\,(1+\varphi'(s)^2)^{3/2}},
$$

where primes denote differentiation in $s$. For constant $\varphi$, the lift is a vertical translate, so $d\ell=ds$, and the formula reads $\kappa_g=\kappa_0\cos\alpha$, where $\alpha$ is the angle between $N$ and the upward vertical. This includes $b=0$.

## Depends on

- [Signed curvature](../../../plane-and-space-curves/hopf-s-umlaufsatz/signed-curvature.md)

## Proof depends on

None.

## Sources

- K. Deckelnick, H.-Ch. Grunau and M. Röger, *Minimising a relaxed Willmore functional for graphs*, Interfaces and Free Boundaries 19 (2017), doi:10.4171/IFB/378; arXiv:1503.01275v1, §2, Remark 1, p. 9.
