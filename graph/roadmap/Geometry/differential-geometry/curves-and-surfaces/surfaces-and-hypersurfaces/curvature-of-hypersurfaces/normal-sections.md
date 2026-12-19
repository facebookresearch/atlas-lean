# Surface bending seen by curves with one tangent

Fix a unit tangent $v$ at a point $p$ of a smooth surface in Euclidean three-space and a local unit normal $N$. Many curves on the surface pass through $p$ in direction $v$. The component of their unit-speed acceleration along $N$ is the same, although their curvatures in space need not agree.

## Expansion

- Write $k_n(v)=\langle S_pv,v\rangle$ with $S=-dN$. Every surface curve of unit speed with initial velocity $v$ has $\langle\gamma''(0),N(p)\rangle=k_n(v)$, by differentiation of tangent-normal orthogonality.
- The plane $p+\operatorname{span}(v,N(p))$ cuts the sheet transversely in a local regular curve. Parametrised at unit speed with initial velocity $v$, this **normal section** has full acceleration $k_n(v)N(p)$ at $p$.
- In an orthonormal principal basis, $v=(\cos\theta,\sin\theta)$ gives $k_n(v)=k_1\cos^2\theta+k_2\sin^2\theta$. Its extreme values are $k_1,k_2$ and the extremisers are their unit eigenvectors.
- For orthogonal unit tangents the two normal curvatures sum to $H_\Sigma=\operatorname{tr}S$. The uniform angular average of $k_n(v)^2$ around the unit tangent circle is $3H_\Sigma^2/8-K/2$.
- **Meusnier's relation:** if a unit-speed surface curve has space curvature $\kappa>0$ at $p$ and Frenet normal $n_F$ there, then $k_n(v)=\kappa\langle n_F,N(p)\rangle$. The projection formula for acceleration needs no Frenet normal when $\kappa=0$.
- If $K(p)>0$, then $\kappa\ge\min(|k_1|,|k_2|)$ there. Equality requires and suffices that $v$ lie in the eigenspace of smaller absolute curvature (any direction at an umbilic) and that the tangential component of acceleration vanish at $p$.
- If $k_n(v)\ne0$, the osculating circles at $p$ of surface curves with this initial unit tangent sweep out the sphere of centre $p+N(p)/k_n(v)$ and radius $1/|k_n(v)|$. The sphere is fixed while the osculating plane can vary.
- On the helicoid $X(u,v)=(u\sin v,u\cos v,v)$ the orthogonal parameter directions both have zero normal curvature. Their sum gives zero trace even though the sheet is not planar.

## Depends on

- [Principal curvatures of the contact graph](quadratic-contact.md)
- [Space-curve acceleration](../../plane-and-space-curves/f-ry-milnor-theorem/acceleration.md)
- [Space-curve curvature](../../plane-and-space-curves/f-ry-milnor-theorem/curvature.md)

## Proof depends on

- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Eigenbasis expansion of the Rayleigh form](../../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/rayleigh-form-eq-expansion.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=98), §§11A–B, pp. 98–101, items 11.1–6 and 11.9; hints on p. 196.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=112), §2.4.1, Exercise 2.35 and (2.38)–(2.39), p. 104 (normal section versus an arbitrary curve).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=357), Exercises E.97–98, p. 357 and solutions pp. 363–364. E.97 is the same projection as 11.5 above; the bound in E.98 uses positivity only at the point of comparison.
