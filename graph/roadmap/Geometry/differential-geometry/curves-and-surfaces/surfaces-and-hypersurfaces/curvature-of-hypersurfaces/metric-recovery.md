# Recovering surface curvature in a moving coordinate frame

A regular parametrisation separates two calculations. Its normal second derivatives determine the whole shape operator once the metric is known. The metric coefficients *alone* recover its determinant on a surface in Euclidean three-space, not the signed principal curvatures separately.

## Expansion

- For the polynomial map $X(u,v)=(u+v,(v^2-u^2)/2,uv)$, set $s=u^2+v^2$ and $D=(1+s)^2-1$. Both coordinate velocities have squared norm $1+s$, and their inner product is $1$. Thus their Gram determinant is $D>0$ off the origin, giving a regular local sheet at each such parameter without asserting a global embedding.
- On that local sheet, the normal selected by $X_u\times X_v$ is $N=(-s,v-u,u+v)/\sqrt D$. The normal second derivative coefficients $(b_{uu},b_{uv},b_{vv})$ are $(u-v,u+v,v-u)/\sqrt D$. The averaged mean curvature is $H=-(u+v)/D^{3/2}$ and the Gaussian curvature is $K=-2s/D^2$. Although $b_{uu}+b_{vv}=0$ everywhere, $H$ vanishes only on $u+v=0$ in the regular domain, not on an open patch. The unweighted diagonal sum therefore does not test minimality in this basis.
- For a smooth graph $X(u,v)=(u,v,f(u,v))$ with upward unit normal, let $w=(1+|\nabla f|^2)^{1/2}$, where $\nabla f$ is the ordinary coordinate gradient written as a column. Then $g=I+\nabla f\,\nabla f^T$, $b=D^2f/w$, and $K=\det(D^2f)/w^4$, where $I$ is the two-dimensional identity and $D^2f$ is the coordinate Hessian. At a horizontal tangent the Hessian itself represents the shape operator in the coordinate basis; the same identification does not hold in general at a sloping tangent.
- At a point of a smooth surface in Euclidean three-space, identify $\det S$ with the induced sectional curvature. For any tangent basis $(a,b)$, this is $\langle R(a,b)b,a\rangle/(|a|^2|b|^2-\langle a,b\rangle^2)$, with the curvature sign positive on the round sphere. In particular, local intrinsic isometries preserve $K$.
- In a regular orthogonal chart put $A=|X_u|>0$, $B=|X_v|>0$, $U=X_u/A$, and $V=X_v/B$. Choose a smooth unit normal $N$ and write the shape matrix in $(U,V)$ as $\left(\begin{smallmatrix}l&m\\m&n\end{smallmatrix}\right)$. The moving-frame identities are $U_u=-(A_v/B)V+AlN$, $V_u=(A_v/B)U+AmN$, $U_v=(B_u/A)V+BmN$, and $V_v=-(B_u/A)U+BnN$.
- Eliminate the normal coefficients from the orthogonal frame calculation to obtain $ABK=-\partial_u(B_u/A)-\partial_v(A_v/B)$. In the conformal case $A=B=e^h$ this reduces to $e^{2h}K=-(h_{uu}+h_{vv})$, using the ordinary coordinate Laplacian.
- For a smooth map $X$ into an oriented surface, assume that the curves obtained by holding $v$ fixed are unit-speed geodesics and that $X_v\perp X_u$. With the oriented unit normal $N$ evaluated along $X$, put $U=X_u$, $V=N\times U$, and $q=\langle X_v,V\rangle$. The identity $X_v=qV$ holds even at a rank loss. With $l,m,n$ the shape coefficients in $(U,V)$, the frame satisfies $U_u=lN$, $V_u=mN$, $U_v=q_uV+qmN$, and $V_v=-q_uU+qnN$.
- The signed coefficient in this geodesic family satisfies $q_{uu}+K(X)q=0$ even at a zero of $q$. The equation concerns $q$, not the possibly nonsmooth function $|q|$. The quotient $-q_{uu}/q$ recovers the curvature only where $q\ne0$.

## Depends on


- [The operator and its normal coefficients](normal-derivative.md)
- [Principal curvatures and their product](quadratic-contact.md)
- [Intrinsic sectional curvature](../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)
- [Smooth regular surface chart](../smooth-embedded-surface-patches/is-surface-chart.md)

## Proof depends on

- [The shape matrix in a regular coordinate basis](shape-matrix-in-coordinates.md)

## Sources


- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=330), §8.4.2, (54)–(58), pp. 330–331 (coordinate bases and graphs); [2024 final, Exercise II](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=376), p. 376 and solution pp. 421–422 (oblique polynomial patch).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=151), §18C, Proposition 18.3 and Exercises 18.6–7, pp. 151–155; hints p. 203. The orthonormal-frame speeds here are those in the exercise; in the geodesic family the transverse coefficient retains its sign.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=197), §§4.3.4–5, Theorem 4.37, Corollary 4.38 and (4.37), pp. 189–192 (intrinsic identification and orthogonal coordinates).
- F. Paulin, [*Groupes et géométries*, 2026–27](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=319), §3.6.6, Proposition 3.54, p. 319 (the surface determinant).
- A. Petrunin and S. Zamora Barrera, What is differential geometry?: curves and surfaces, arXiv:2012.11814v7 (2025), Theorem 10.4, pp. 94–95; discussion after Corollary 10.6, pp. 95–96; §10C, p. 93, note 1.

