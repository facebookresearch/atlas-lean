# Reading principal curvatures from second-order contact

Choose a unit normal $N$ to a smooth surface in Euclidean three-space, and put $S=-dN$. At one point the tangent plane fixes the linear part of a graph. The next term records how much of the surface's bending is lost if one keeps only that plane.

## Expansion

- Identify the Hessian of the height measured along $N(p)$ in orthonormal tangent coordinates at $p$ with the matrix of $S_p=-dN_p$. This makes the unique quadratic contact height $\tfrac12\langle S_px,x\rangle$, including when the form is degenerate.
- Identify the ordered graph-height eigenvalues $k_1\le k_2$ and their principal lines with those of $S_p$. In the resulting orthonormal principal axes the contact height is $(k_1x_1^2+k_2x_2^2)/2$; distinct eigenvalues give exactly two orthogonal principal lines, and at a repeated eigenvalue (an umbilic) every tangent line is principal.
- Define the Gauss curvature by $K=k_1k_2$ and identify it with $\det S$. Record the curvature sum $H_\Sigma=\operatorname{tr}S=k_1+k_2$. Under normal reversal the ordered pair becomes $(-k_2,-k_1)$, so $K$ is unchanged and $H_\Sigma$ changes sign. A minimal surface has $H_\Sigma=0$ everywhere.
- With the same chosen normal, compare the Petrunin–Zamora Barrera mean $H_\Sigma$ with Paulin's M1 average, which is $H_\Sigma/2$ on a surface. On a regular level with the gradient normal, the positive level-set trace is $-H_\Sigma$; for a hypersurface of dimension $d>0$ it is $-d$ times the M1 average.
- For a sphere of radius $r>0$ with outward normal, show $S=-I/r$ and $dN=I/r$ on tangent spaces. On the two-sphere the curvature sum, M1 average, and positive level-set trace are respectively $-2/r$, $-1/r$, and $2/r$. The inward normal reverses all three signs but leaves $K=1/r^2$. More generally $\det(-S)=(-1)^d\det S$ in tangent dimension $d$, so the determinant cannot distinguish the two signs in even dimension.
- For a surface with $K>0$ everywhere, show that exactly one of the two normal choices makes $S$ positive definite at each point and that the resulting local choices agree smoothly on overlaps, giving an orientation.
- Under a spatial dilation of factor $c>0$, transport the normal and show that each principal curvature and the trace are divided by $c$, while $K$ is divided by $c^2$. Distinguish this change of surface from multiplying a defining function by a positive constant.
- Show that the unsigned area factor of the Gauss map $p\mapsto N(p)$ is $|K(p)|$. For an oriented surface patch $U$ on which $K$ is nowhere zero and $N$ is injective, prove $\int_U|K|\,dA=\operatorname{area}(N(U))$. The image set alone does not count repeated sheets.

## Depends on


- [The signed operator and normal-valued form](normal-derivative.md)
- [Mean curvature of a level set](curvature-of-regular-level-sets/level-set-mean-curvature.md)
- [Outward unit-sphere trace](curvature-of-regular-level-sets/level-set-mean-curvature-sphere.md)
- [Riemannian volume](../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Principal curvatures from the height Hessian](graph-principal-curvatures.md)
- [Principal lines from the height Hessian](graph-principal-lines.md)

## Proof depends on

- [The quadratic height in tangent coordinates](quadratic-height-hessian.md)
- [Principal axes of the quadratic contact graph](principal-axes-of-contact.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=91), §§10A–D, pp. 91–96, especially Exercises 10.2–3 and Corollaries 10.6–7.
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=316), §§8.2.3–4, pp. 316–322 (averaging, dilations and the **inward** sphere example).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=195), §4.3.4, Definition 4.32, Remark 4.33 and Exercise 4.35, pp. 187–188 (determinant of $dN$ and spherical-image measure).
