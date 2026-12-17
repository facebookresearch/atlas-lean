# Surface bending seen by curves with one tangent

Fix a unit tangent $v$ at a point $p$ of a smooth surface in Euclidean three-space and a local unit normal $N$. Many curves on the surface pass through $p$ in direction $v$. The component of their unit-speed acceleration along $N$ is the same, although their curvatures in space need not agree.

## Expansion

- Show that the plane $p+\operatorname{span}\{v,N(p)\}$ meets the surface transversely at $p$ and gives a smooth regular local curve there. For its unit-speed parametrization with initial tangent $v$, show that the full acceleration at $p$ is $k_n(v)N(p)$.
- Characterize the directions attaining the two extreme values in Euler’s formula: when $k_1<k_2$, each extreme is attained exactly on the unit vectors in its eigenspace; when $k_1=k_2$, every unit tangent attains both.
- Show that the normal curvatures in two orthogonal unit tangent directions sum to $H_\Sigma=\operatorname{tr}S_p$, and that the mean of $k_n(v)^2$ under uniform angle on the unit tangent circle is $3H_\Sigma^2/8-K/2$, where $K=\det S_p$.
- Show that $K(p)>0$ implies $\kappa\ge\min(|k_1|,|k_2|)$ for every unit-speed surface curve through $p$. Prove that equality holds exactly when the initial tangent belongs to the eigenspace for the smaller absolute principal curvature and the tangential component of acceleration at $p$ vanishes. At an umbilic, where $k_1=k_2$, there is no restriction on the initial direction.
- For fixed $v$ with $k_n(v)\ne0$, show that all osculating circles at $p$ of surface curves with initial unit tangent $v$ lie on the sphere of center $p+N(p)/k_n(v)$ and radius $1/|k_n(v)|$. Show that their union is the entire sphere as the osculating plane varies.
- For the helicoid $X(u,v)=(u\sin v,u\cos v,v)$, with $u,v\in\mathbb R$, verify that the parameter directions are orthogonal and both have zero normal curvature. Deduce that the shape operator has zero trace even though the surface is not planar.

## Depends on

- [Principal curvatures of the contact graph](quadratic-contact.md)
- [Space-curve acceleration](../../plane-and-space-curves/f-ry-milnor-theorem/acceleration.md)
- [Space-curve curvature](../../plane-and-space-curves/f-ry-milnor-theorem/curvature.md)

## Proof depends on


- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Eigenbasis expansion of the Rayleigh form](../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/rayleigh-form-eq-expansion.md)
- [The normal component of a surface curve’s acceleration](normal-acceleration-projection.md)
- [Euler’s formula for normal curvature](euler-normal-curvature.md)
- [Meusnier’s relation between space and normal curvature](meusnier-curvature-relation.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=98), §§11A–B, pp. 98–101, items 11.1–6 and 11.9; hints on p. 196.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=112), §2.4.1, Exercise 2.35 and (2.38)–(2.39), p. 104 (normal section versus an arbitrary curve).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=357), Exercises E.97–98, p. 357 and solutions pp. 363–364. E.97 is the same projection as 11.5 above; the bound in E.98 uses positivity only at the point of comparison.
