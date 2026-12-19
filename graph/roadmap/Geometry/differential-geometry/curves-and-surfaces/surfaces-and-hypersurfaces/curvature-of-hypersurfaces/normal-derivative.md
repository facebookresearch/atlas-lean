# How a changing tangent space determines the shape operator

A tangent vector field can acquire a normal component when differentiated, even though the field itself stays tangent. The normal projection of the field's ambient derivative defines the vector-valued second fundamental form $B$. On a hypersurface with chosen unit normal $N$, define the shape operator $S$ by $\langle Su,v\rangle=\langle B(u,v),N\rangle$. This choice gives $S=-dN$; using the same normal does not by itself fix the operator sign.

## Proof depends on

- [The Gauss–Weingarten formula along a curve](gauss-weingarten-along-a-curve.md)
- [Symmetry of the vector-valued second fundamental form](second-fundamental-form-symmetry.md)

## Expansion

- On a smooth immersed Euclidean patch, identify tangent vectors with their images in the ambient space. For tangent vectors $u,v$ at a point, the normal projection $B(u,v)=(D_uV)^\perp$ is independent of the tangent extension $V$ of $v$. It is symmetric and bilinear; if $P$ projects onto the moving tangent space, then $B(u,v)=(dP[u])v$.
- For a normal field $\eta$, the tangential derivative satisfies $\langle(D_u\eta)^\top,v\rangle=-\langle B(u,v),\eta\rangle$. In codimension one the derivative of a unit normal $N$ is entirely tangent: the tangent hyperplane of the unit sphere at $N(p)$ is the tangent hyperplane of the patch at $p$, as vector spaces.
- With $S=-dN$, the scalar form $b(u,v)=\langle B(u,v),N\rangle$ equals $\langle Su,v\rangle$, so $S$ is self-adjoint. Under $N\mapsto-N$, both $S$ and $b$ change sign, while $B=bN$ does not.
- For a parametrisation $X$, $b(X_i,X_j)=\langle X_{ij},N\rangle=-\langle X_i,\partial_j(N\circ X)\rangle$. The three fundamental forms pair $u,v$ by the induced metric, by $b$, and by $\langle Su,Sv\rangle$, respectively; the last is the metric pulled back from the normal sphere.
- A rigid motion $x\mapsto Qx+c$ with transported normal $QN$ carries $B$ to $QB$ and conjugates $S$ by $Q$ on the corresponding tangent spaces, including when $Q$ is a reflection.
- On a regular $C^2$ level with $N=\nabla\rho/\|\nabla\rho\|$ and **tangent** $u,v$, the positive level-set form is $D^2\rho(u,v)/\|\nabla\rho\|=\langle dN[u],v\rangle=-b(u,v)$. For this same normal, Paulin's M1 operator represents $b$; the operator of *Groupes et géométries*, defined by pairing with $-b$, is $+dN$. Its eigenvalues therefore have the opposite signs to those of $S$, before any reordering.

The [Gauss–Weingarten formula along a curve](gauss-weingarten-along-a-curve.md) proves the projection identity and extension independence: restrict the tangent field to a curve with initial velocity $u$, and the normal derivative depends only on $u$ and the field value $v$. [Symmetry of the vector-valued second fundamental form](second-fundamental-form-symmetry.md) identifies $B(u,v)$ and $B(v,u)$ as the normal projections of the two equal mixed partials. The normal-field pairing that gives $S=-dN$, the fundamental-form identities, rigid-motion transport, and the level-set sign comparison require separate arguments.

## Depends on

- [Local defining function](curvature-of-regular-level-sets/is-local-defining-function.md)
- [Second fundamental form of a level set](curvature-of-regular-level-sets/level-set-second-fundamental-form.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=110), §2.4.1, Lemma 2.31 through (2.39), pp. 102–104; §3.1, Lemma 3.8, pp. 139–141 (normal and tangent projections).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=94), §10D, pp. 94–96, especially Theorem 10.4 and Exercise 10.5.
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=315), §§8.2.3–4, pp. 315–322, especially transport by isometries and Proposition 8.8.
- F. Paulin, [*Groupes et géométries*, 2026–27](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=313), §3.6.6, Definition 3.52 and Theorem 3.53, pp. 313–316. The comparison uses the defining minus sign on p. 314, not the identification of eigenvalues on p. 318.
