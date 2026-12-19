# Reading principal curvatures from second-order contact

Choose a unit normal $N$ to a smooth surface in Euclidean three-space, and put $S=-dN$. At one point the tangent plane fixes the linear part of a graph. The next term records how much of the surface's bending is lost if one keeps only that plane.

## Expansion

- In orthonormal tangent coordinates centred at $p$, measure height $f$ along $N(p)$. The unique homogeneous quadratic graph agreeing to error $o(\|x\|^2)$ has height $\tfrac12\langle S_px,x\rangle$; the quadratic form may be degenerate.
- Define $k_1\le k_2$ as the eigenvalues of $S_p$. In orthonormal principal axes the contact graph has height $(k_1x_1^2+k_2x_2^2)/2$. Distinct eigenvalues determine two orthogonal lines; at a repeated eigenvalue (an umbilic) every tangent line is principal.
- The surface invariants $K=\det S=k_1k_2$ and $H_\Sigma=\operatorname{tr}S=k_1+k_2$ respond differently to a normal reversal: the ordered curvatures become $(-k_2,-k_1)$, $K$ is fixed and $H_\Sigma$ changes sign. A minimal surface has $H_\Sigma=0$ everywhere.
- With one normal held fixed, $H_\Sigma$ is the sum called mean curvature by Petrunin and Zamora Barrera and is twice Paulin's M1 mean. On a regular level with the gradient normal, the positive level-set trace is $-H_\Sigma$; in hypersurface dimension $d>0$ it is $-d$ times the M1 average.
- On the sphere of radius $r>0$ with **outward** normal, $S=-I/r$ while the positive normal derivative is $I/r$. On a two-sphere the sum, the M1 average and the positive level trace are respectively $-2/r,-1/r,2/r$. With inward normal all three reverse; $K=1/r^2$ does not. More generally $\det(-S)=(-1)^d\det S$, so testing determinants in even dimension cannot settle the sign of the operator.
- If $K>0$ everywhere, at each point exactly one of the two unit normals makes $S$ positive definite. These choices agree smoothly on overlaps and orient the surface.
- A spatial dilation of factor $c>0$ with the normal transported divides each principal curvature by $c$, the trace by $c$, and $K$ by $c^2$. This changes the surface, unlike multiplying a defining function by a positive constant.
- The unsigned area factor of $p\mapsto N(p)$ is $|K(p)|$. On an oriented surface patch $U$ with $K\ne0$ throughout and $N$ injective, $\int_U|K|\,dA=\operatorname{area}(N(U))$; the image set alone does not count repeated sheets.

## Depends on

- [The signed operator and normal-valued form](normal-derivative.md)
- [Mean curvature of a level set](curvature-of-regular-level-sets/level-set-mean-curvature.md)
- [Outward unit-sphere trace](curvature-of-regular-level-sets/level-set-mean-curvature-sphere.md)
- [Riemannian volume](../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=91), §§10A–D, pp. 91–96, especially Exercises 10.2–3 and Corollaries 10.6–7.
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=316), §§8.2.3–4, pp. 316–322 (averaging, dilations and the **inward** sphere example).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=195), §4.3.4, Definition 4.32, Remark 4.33 and Exercise 4.35, pp. 187–188 (determinant of $dN$ and spherical-image measure).
