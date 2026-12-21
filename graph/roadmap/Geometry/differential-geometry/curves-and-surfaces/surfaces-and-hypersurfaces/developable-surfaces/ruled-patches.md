# Straight segments and a test for flatness

A local ruling is a family of straight segments, not necessarily complete lines. Write a smooth regular ruled patch in Euclidean three-space as $X(t,r)=c(t)+r d(t)$, with $d$ a unit vector. Here $N$ is a choice of unit normal, $S=-dN$ denotes the negative differential of the normal, and $K=\det S$. Developability means that the induced metric is locally isometric to the Euclidean plane. Not every ruled patch is developable, as the examples below show.

## Expansion

- Put $g_{ij}=\langle X_i,X_j\rangle$ and $b_{ij}=\langle X_{ij},N\rangle$ for $i,j\in\{t,r\}$. Since $X_{rr}=0$, the ruling direction has zero normal curvature and $K=-\langle d',N\rangle^2/\det g\le 0$. Thus $K=0$ exactly where $c',d,d'$ are coplanar.
- Along an entire regular ruling segment the tangent plane is constant if $c',d,d'$ are coplanar at its parameter $t$: its direction space is spanned by $d$ and $c'+r d'$. Conversely constancy forces $d'$ into that plane. When the test holds throughout the patch it is intrinsically locally Euclidean: on a surface $K=0$ makes the intrinsic curvature tensor zero, so the local flatness theorem applies.
- For a smooth regular curve in a plane, translating it in a fixed direction transverse to the plane gives a cylinder with constant tangent plane along each generator. Joining the curve to a fixed point outside the plane gives the same constancy on the regular cone away from its vertex, even though its generators are not parallel.
- For the tangent surface $X(t,r)=c(t)+r c'(t)$ of a smooth curve with $c',c''$ independent, the tangent plane has directions $c',c''$ for $r\ne0$. At $r=0$ this parametrisation loses rank. Neither the singular edge nor a cone vertex is covered by the regular-patch test.
- The hyperboloid $x^2+y^2-z^2=1$ has straight lines in two directions through every point, but is not developable. The parametrisations $(\cos t,\sin t,0)+r(\mp\sin t,\pm\cos t,1)$ exhibit the two families; the three vectors in the coplanarity test are independent for either family (divide the displayed ruling directions by $\sqrt{2}$ for unit speed).
- For the Plücker conoid $X(r,t)=(r\cos t,r\sin t,\sin(nt))$, take an integer $n\ge2$, $r>0$ and $t$ modulo $2\pi$. The horizontal projection identifies the sheet with the punctured plane, and its rulings are horizontal rays. Put $a=n\cos(nt)$ and $G=r^2+a^2$. In $(r,t)$ coordinates the metric is $\operatorname{diag}(1,G)$; with the normal in the direction $X_r\times X_t$ the second form has coefficients $(0,-a,-rn^2\sin(nt))/\sqrt G$. Thus $K=-a^2/G^2$: it is negative except on the $2n$ rays with $\cos(nt)=0$. On those rays the second form still has rank one, and no open patch is flat. The closure adds the axial segment of heights $[-1,1]$, not a smooth extension: at the origin the rays $t=0$ and $t=\pi/n$ give distinct limiting tangent planes.

## Depends on

- [Euclidean three-space and its inner product](../../plane-and-space-curves/f-ry-milnor-theorem/space.md)
- [Second fundamental form on a regular level](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md) (on tangent vectors its gradient-normal convention represents $+dN$; the sign reversal does not change a two-dimensional determinant)
- [Metric in local coordinates](../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)
- [Sectional curvature](../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Sources

- M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, revised second edition, Dover, 2016, §3-5, equations (8)–(9), p. 197 (the scalar triple-product test).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §4.5, Theorem 4.57(i), Exercise 4.65(i)–(iii) and Remark 4.66, pp. 203, 205–206 (local flatness and examples; only regular portions are used).
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=384), 2025–26, final examination 2026, Exercise III(1)–(2), pp. 384–385; solution pp. 461–462 (regular Plücker conoid, its closure and curvature).
- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=319), 2026–27, §3.6.6, Proposition 3.54, formula (150) and the ruled-surface example, p. 319. The test is the determinant formula applied to a parametrisation affine in one variable.
