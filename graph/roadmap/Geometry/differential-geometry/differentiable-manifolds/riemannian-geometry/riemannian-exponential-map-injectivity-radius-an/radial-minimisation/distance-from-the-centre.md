# Distance from the centre of a normal ball

Let $M\subset\mathbb R^n$ be a smooth $m$-dimensional submanifold with the induced metric, and fix $p\in M$. For $q\in M$ let $d(p,q)$ be the infimum of the lengths $L(\gamma)=\int_0^1|\dot\gamma(t)|\,dt$ of the smooth paths $\gamma:[0,1]\to M$ with $\gamma(0)=p$ and $\gamma(1)=q$. Let $r>0$ be smaller than the injectivity radius of $M$ at $p$, the supremum of the radii $\rho>0$ for which the exponential $E_p$ restricted to the open ball $B_\rho(0)\subset T_pM$ is a diffeomorphism onto its image. Let $v\in T_pM$ with $|v|<r$ and put $q=E_p(v)$. Then

$$d(p,q)=|v|,$$

and a smooth path $\gamma:[0,1]\to M$ from $p$ to $q$ has minimal length $L(\gamma)=|v|$ if and only if there is a smooth map $\beta:[0,1]\to[0,1]$ with $\beta(0)=0$, $\beta(1)=1$ and $\dot\beta\ge0$ such that $\gamma(t)=E_p(\beta(t)v)$ for all $t$.

## Expansion

Derived here, not stated by the cited sources: the same holds on an abstract manifold, for finite piecewise $C^1$ competitors that may leave the normal ball. Let $p$ belong to a finite-dimensional Hausdorff, second-countable smooth Riemannian manifold without boundary. Write $E=E_p$ for the time-one exponential. There exists a finite $R>0$ such that $B_R(0)\subset D_p$ and $E$ maps this ball diffeomorphically onto an open set $U_R$. For **any** such $R$, take $v\in B_R(0)$, put $q=E(v)$ and $\ell=\|v\|_p$. Then the radial segment $\sigma(t)=E(tv)$, $0\le t\le1$, has length $\ell$, and

$$d_g(p,q)=\ell\le L_g(c)$$

for every continuous finite piecewise $C^1$ path $c$ from $p$ to $q$ in $M$, whether or not it stays in $U_R$. Here each piece on its closed interval is $C^1$ up to its one-sided endpoints, $L_g$ is the sum of the integrals of speed, and $d_g$ is the infimum of these lengths (infinite for an empty path class). The infimum over $C^1$ paths on the unit interval and the infimum over finite piecewise smooth paths have the same value for these endpoints. For $0<s<R$ the image $U_s=E(B_s(0))$ is exactly the open $d_g$-ball about $p$ of radius $s$.

For $v\ne0$, the paths attaining equality are exactly the radial segment traced with a nondecreasing finite piecewise $C^1$ clock from zero to one; for $v=0$ only a constant path attains equality. With the intrinsic extended distance as the distance on $M$, the radial segment is a metric geodesic of speed $\ell$ on $[0,1]$: the distance between its values at $t_1,t_2$ is $\ell\,|t_2-t_1|$.

To prove it, the differential at zero gives the required normal chart. Within $U_R$, write $z=E^{-1}\circ c$. To control radial motion even through zero, use $h_\delta=(\|z\|_p^2+\delta^2)^{1/2}$ with $\delta>0$. On each differentiable piece, Gauss’s lemma and Cauchy–Schwarz give

$$|h_\delta'|=\frac{|g_{c}(dE_z z,c')|}{(\|z\|_p^2+\delta^2)^{1/2}}\le\frac{\|z\|_p\,\|c'\|_g}{(\|z\|_p^2+\delta^2)^{1/2}}\le\|c'\|_g.$$

Here $c'=dE_z z'$ and $\|dE_z z\|=\|z\|_p$. Integrate over the pieces of any closed subarc in $U_R$ and sum. Taking $\delta\downarrow0$ in the **endpoint values** bounds the absolute change in $\|z\|_p$ by the length of the subarc. This argument allows infinitely many visits to $p$ without adding any breakpoints.

Choose $b$ strictly between $\ell$ and $R$. The closed tangent ball of radius $b$ is compact by finite dimensionality; its image $K$ is compact, hence closed in $M$, and contained in $U_R$. Thus $\overline{U_b}=K$: the reverse inclusion follows by approaching each sphere vector from inside the ball. Since $E$ is injective on $B_R$, the boundary of $U_b$ in $M$ is $E(\{w:\|w\|_p=b\})$. If $c$ stays in $U_b$, the radial change is $\ell$. Otherwise take the first time in the closed preimage of $M\setminus U_b$. The entire prefix through that time lies in $K$, so its length is at least $b>\ell$. No inverse chart is being used at the boundary of $U_R$.

The geodesic $\sigma$ has speed $\ell$: for $t>0$ this is the radial norm identity at $tv$ divided by $t$, and at zero it is the initial velocity condition. Consequently its length gives the matching upper bound, also when $v=0$. Each of the other two path classes satisfies the same lower bound and contains this smooth segment. This proves equality of the infima here without identifying the path classes. A path from $p$ to a point outside $U_s$ must reach its boundary and pay at least $s$, by the same prefix argument with $s$ in place of $b$. Inside $U_s$ the distance formula gives the reverse inclusion of balls.

For $v\ne0$, equality of length requires a nondecreasing radial clock; retracing the same image does not suffice. Indeed equality excludes exit, and accumulated length minus radius is nondecreasing by the subarc estimate and zero at both ends. Thus radius equals accumulated length. Where the radius $h$ is positive write $z=h e$ with $\|e\|_p=1$. The radial and angular derivatives are orthogonal by Gauss’s lemma, so equality of speed and $h'$ forces $dE_z(h e')=0$. The normal chart has invertible differential; $e$ is constant on the positive-radius part by piecewise differentiation and continuity. Since $h$ is nondecreasing this part is a single terminal interval, hence $e=v/\ell$. The clock is $g_p(z,v)/\ell^2$ even at zero, so it has the same finite piecewise $C^1$ regularity as $z$. Conversely any finite piecewise $C^1$ nondecreasing clock from zero to one traces the radial segment with length $\ell$, pauses included. For $v=0$, only constant paths have zero length.

In the intrinsic extended distance, for $0\le t_1\le t_2\le1$ the triangle inequality gives a lower bound $(t_2-t_1)\ell$ for the distance between $\sigma(t_1)$ and $\sigma(t_2)$ by subtracting their distances from $p$. The radial subarc gives the upper bound. Thus this one ray is a metric geodesic of speed $\ell$ on the interval; it is a [geodesic of speed $\ell$ on a set of times](../../../../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-on-with-speed.md) for $[0,1]$. This is not a distance formula between arbitrary points of the normal ball.

## Depends on

- [The exponential on its time-one domain](../normal-coordinates/time-one-domain.md)

## Proof depends on

- [The differential at zero and a normal chart](../normal-coordinates/differential-at-zero.md)
- [Gauss’s lemma on the domain of the exponential](radial-gauss-lemma.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Heine–Borel in a proper metric space](../../../../../../Topology/metric-spaces/heine-borel.md)
- [The continuous image of a compact space is compact](../../../../../../Topology/compactness/compact-image.md)
- [A compact subset of a Hausdorff space is closed](../../../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), author manuscript of 12 January 2011 (archived copy of the second author's former ETH page), Theorem 2.44, printed p. 108 (PDF p. 116), and its proof, printed pp. 110–111 (PDF pp. 118–119); (2.2)–(2.3), printed p. 82 (PDF p. 90), for the smooth paths and the intrinsic distance; Corollary 2.38 and Definition 2.39, printed p. 107 (PDF p. 115), for the normal balls and the injectivity radius.
- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Definitions 16.1 and 16.3 (pp. 442–443), Proposition 16.5 (p. 449), Proposition 16.10 and Theorem 16.11 (pp. 454–455) and Proposition 16.14 (p. 457): piecewise smooth curves and their length, the radial lower bound in a normal ball, the minimality of short geodesics between two points of a neighbourhood $W$, and the Riemannian distance, which the expansion combines on an abstract manifold.
