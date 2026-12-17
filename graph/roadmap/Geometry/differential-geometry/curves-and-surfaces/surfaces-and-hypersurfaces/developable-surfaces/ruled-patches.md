# Straight segments and a test for flatness

A local ruling is a family of straight segments, not necessarily complete lines. Write a smooth regular ruled patch in Euclidean three-space as $X(t,r)=c(t)+r d(t)$, with $d$ a unit vector. Here $N$ is a choice of unit normal, $S=-dN$ denotes the negative differential of the normal, and $K=\det S$. Developability means that the induced metric is locally isometric to the Euclidean plane. Not every ruled patch is developable, as the examples below show.

## Expansion

- With $g_{ij}=\langle X_i,X_j\rangle$ and $b_{ij}=\langle X_{ij},N\rangle$ for $i,j\in\{t,r\}$, use $X_{rr}=0$ to obtain zero normal curvature in the ruling direction and $K=-\langle d',N\rangle^2/\det g\le 0$. Show that equality holds exactly when $c',d,d'$ are coplanar.
- At fixed $t$, the tangent direction space along a regular ruling segment is $\operatorname{span}\{d,c'+rd'\}$. Show that coplanarity makes the affine tangent plane constant along the segment, and that constancy forces $d'$ into its direction space. If the test holds throughout the patch, the [surface curvature tensor formula](surface-curvature-tensor-formula.md) gives $R=0$ throughout; the local flatness theorem gives neighborhoods isometric to open subsets of the Euclidean plane.
- For a smooth regular plane curve, verify constancy of the tangent plane along each generator of the cylinder formed by translating the curve in a fixed direction transverse to its plane. Verify the same constancy for the cone formed by joining the curve to a point outside the plane, away from the vertex, even though its generators are not parallel.
- For $X(t,r)=c(t)+rc'(t)$ with $c',c''$ linearly independent, verify that the tangent directions span $\operatorname{span}\{c',c''\}$ when $r\ne0$ and that the parametrization loses rank at $r=0$. The regular-patch test applies neither at this singular edge nor at a cone vertex.
- For $x^2+y^2-z^2=1$, use $(\cos t,\sin t,0)+r(\mp\sin t,\pm\cos t,1)$ to exhibit the two distinct ruling lines through each point. Normalize the ruling directions by $\sqrt{2}$ and verify that the three vectors in the coplanarity test are independent for either family, ruling out developability.
- For the Plücker conoid $X(r,t)=(r\cos t,r\sin t,\sin(nt))$ with integer $n\ge2$, $r>0$, and $t$ modulo $2\pi$, show that horizontal projection identifies the sheet with the punctured plane and that its rulings are horizontal rays. Setting $a=n\cos(nt)$ and $G=r^2+a^2$, verify that the metric is $\operatorname{diag}(1,G)$ and that the second form has $(rr,rt,tt)$ coefficients $(0,-a,-rn^2\sin(nt))/\sqrt G$ for the unit normal in the direction $X_r\times X_t$. Thus $K=-a^2/G^2$ is negative off the $2n$ rays where $\cos(nt)=0$; on those rays the second form has rank one, and no nonempty open patch is flat. Verify that the closure adds the axial segment of heights $[-1,1]$ and is not a smooth extension, since the rays at $t=0$ and $t=\pi/n$ have distinct limiting tangent planes at the origin.

## Depends on

- [Euclidean three-space and its inner product](../../plane-and-space-curves/f-ry-milnor-theorem/space.md)
- [Second fundamental form on a regular level](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md) (on tangent vectors its gradient-normal convention represents $+dN$; the sign reversal does not change a two-dimensional determinant)
- [Metric in local coordinates](../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)
- [Sectional curvature](../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Proof depends on

- [The intrinsic curvature tensor in terms of Gaussian curvature](surface-curvature-tensor-formula.md)

## Sources

- M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, revised second edition, Dover, 2016, §3-5, equations (8)–(9), p. 197 (the scalar triple-product test).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §4.5, Theorem 4.57(i), Exercise 4.65(i)–(iii) and Remark 4.66, pp. 203, 205–206 (local flatness and examples; only regular portions are used).
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=384), 2025–26, final examination 2026, Exercise III(1)–(2), pp. 384–385; solution pp. 461–462 (regular Plücker conoid, its closure and curvature).
- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=319), 2026–27, §3.6.6, Proposition 3.54, formula (150) and the ruled-surface example, p. 319. The test is the determinant formula applied to a parametrisation affine in one variable.
