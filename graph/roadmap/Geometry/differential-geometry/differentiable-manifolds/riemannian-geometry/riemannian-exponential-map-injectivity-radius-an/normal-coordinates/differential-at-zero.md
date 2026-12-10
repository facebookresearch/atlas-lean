# The differential at zero and a normal chart

For a finite-dimensional Hausdorff, second-countable smooth Riemannian manifold without boundary, fix $p$ and let $E_p:D_p\to M$ be the time-one exponential. Identify $T_0(T_pM)$ with $T_pM$ by translation and $T_{E_p(0)}M$ with $T_pM$ since $E_p(0)=p$. The differential $(dE_p)_0$ is the identity. For some finite $R>0$ the tangent ball $B_R(0)\subset D_p$ maps diffeomorphically onto an open neighbourhood $U$ of $p$. The normal chart is the **inverse** $U\to B_R(0)$, followed by a choice of linear coordinates if desired.

## Proof

The partial exponential is smooth on an open neighbourhood of zero, so it already has a linear differential there. For any $w\in T_pM$, the curve $t\mapsto E_p(tw)$ agrees near zero with the geodesic having initial velocity $w$, even if $w$ itself is outside $D_p$. Differentiation at zero gives $(dE_p)_0w=w$.

In positive dimension take linear coordinates in the fibre and a manifold chart about $p$. The resulting smooth map has invertible derivative at zero. Apply the $C^1$ inverse function theorem there. Its inverse $h$ on the open image satisfies $Dh(y)=(Df(h(y)))^{-1}$ in coordinates. Since matrix inversion on invertible matrices is smooth, this formula inductively upgrades $h$ to every finite order on the **same** open set. Restrict the source to a ball about zero within this branch; its image is still open. In dimension zero both coordinate neighbourhoods are singletons and the assertion is immediate.

## Depends on

- [The exponential on its time-one domain](time-one-domain.md)

## Proof depends on

- [Inverse function theorem](../../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Proposition 16.4 (p. 448).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011 author manuscript, Corollaries 2.37–2.38 (pp. 106–107), in the embedded setting.
- [Tau Ceti, Hopf–Rinow roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/HopfRinow/README.md#layer-1-the-geodesic-equation-the-flow-and-the-exponential-map), layer 1.
