# Recovering surface curvature in a moving coordinate frame

A regular parametrisation separates two calculations. Its normal second derivatives determine the whole shape operator once the metric is known. The metric coefficients *alone* recover its determinant on a surface in Euclidean three-space, not the signed principal curvatures separately.

## Expansion

- For a smooth regular chart $X(u,v)$, put $g_{ij}=\langle X_i,X_j\rangle$ and $b_{ij}=\langle X_{ij},N\rangle$ with a smooth unit normal $N$. In the coordinate basis the matrix of $S=-dN$ is $g^{-1}b$. In particular $K=\det b/\det g$ and the averaged mean is $\tfrac12\operatorname{tr}(g^{-1}b)$, even in oblique coordinates.
- An oblique example is $X(u,v)=(u+v,(v^2-u^2)/2,uv)$. Put $s=u^2+v^2$ and $D=(1+s)^2-1$. Away from $(0,0)$ the chart velocities have squared lengths $1+s$ and inner product $1$, so their Gram determinant $D$ is positive. This gives a regular local sheet at each such parameter, not a global embedding assertion.
- On this sheet use $N=(X_u\times X_v)/\sqrt D=(-s,v-u,u+v)/\sqrt D$. The coefficients $(b_{uu},b_{uv},b_{vv})$ are $(u-v,u+v,v-u)/\sqrt D$. Although the diagonal entries sum to zero, $\tfrac12\operatorname{tr}(g^{-1}b)=-(u+v)/D^{3/2}$, and $K=-2s/D^2$. Thus the averaged mean vanishes on $u+v=0$ but not on any open patch: an unweighted diagonal sum is not a minimality test in this basis.
- For the graph $X=(u,v,f)$ with upward normal put $w=(1+|\nabla f|^2)^{1/2}$. Then $g=I+\nabla f\,\nabla f^{T}$, $b=D^2 f/w$, and $K=\det(D^2f)/w^4$. The height Hessian itself is the shape matrix at a horizontal tangent, not generally at a sloping one.
- For any tangent basis $a,b$ on the surface, $\det S$ agrees with the sectional curvature of the induced metric: it equals $\langle R(a,b)b,a\rangle/(|a|^2|b|^2-\langle a,b\rangle^2)$ in the convention positive on the round sphere. In particular local intrinsic isometries of smooth surfaces preserve $K$.
- In a regular orthogonal chart let $A=|X_u|>0$, $B=|X_v|>0$, $U=X_u/A$, $V=X_v/B$, and write the shape matrix in $U,V$ as $\left(\begin{smallmatrix}l&m\\m&n\end{smallmatrix}\right)$. Its frame equations are $U_u=-(A_v/B)V+AlN$, $V_u=(A_v/B)U+AmN$, $U_v=(B_u/A)V+BmN$, $V_v=-(B_u/A)U+BnN$.
- Eliminating the normal coefficients gives $ABK=-\partial_u(B_u/A)-\partial_v(A_v/B)$. For a conformal metric $A=B=e^h$, this becomes $e^{2h}K=-(h_{uu}+h_{vv})$ with the ordinary coordinate Laplacian.
- Let $X$ instead be a smooth map into the oriented surface with unit-speed geodesic $u$-curves and $X_v\perp X_u$. Put $U=X_u$, $V=N\times U$ and $q=\langle X_v,V\rangle$, so $X_v=qV$ even when the map drops rank. With $l,m,n$ as above, $U_u=lN$, $V_u=mN$, $U_v=q_uV+qmN$ and $V_v=-q_uU+qnN$.
- Along that family $q_{uu}+K(X)q=0$, including at $q=0$. It is the signed transverse coefficient, not its possibly nonsmooth absolute value, that satisfies the equation across a rank loss. Only on $q\ne0$ does $-q_{uu}/q$ recover the determinant by division.

## Depends on

- [The operator and its normal coefficients](normal-derivative.md)
- [Principal curvatures and their product](quadratic-contact.md)
- [Intrinsic sectional curvature](../../../differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=330), §8.4.2, (54)–(58), pp. 330–331 (coordinate bases and graphs); [2024 final, Exercise II](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=376), p. 376 and solution pp. 421–422 (oblique polynomial patch).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=151), §18C, Proposition 18.3 and Exercises 18.6–7, pp. 151–155; hints p. 203. The orthonormal-frame speeds here are those in the exercise; in the geodesic family the transverse coefficient retains its sign.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=197), §§4.3.4–5, Theorem 4.37, Corollary 4.38 and (4.37), pp. 189–192 (intrinsic identification and orthogonal coordinates).
- F. Paulin, [*Groupes et géométries*, 2026–27](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=319), §3.6.6, Proposition 3.54, p. 319 (the surface determinant).
