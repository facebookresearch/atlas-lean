# Parallel sheets and the radii at which they lose rank

Moving each point of a hypersurface the same signed distance along its unit normal need not preserve an immersion. Which tangent directions collapse can be read at the starting point; collisions of different normal lines are a separate question.

## Expansion

- On a smooth hypersurface with chosen unit normal $N$ define $F_t(p)=p+tN(p)$. Under the ambient identification of tangent vectors, $dF_t=I-tS$, where $S=-dN$. Thus $F_t$ is an immersion at $p$ just when no eigenvalue $k$ of $S_p$ has $tk=1$.
- For the full normal map $(p,t)\mapsto p+tN(p)$ the parameter derivative is $N(p)$, orthogonal to the image of $I-tS_p$. A focal point based at $p$ with signed normal parameter $t$ is a critical value at this particular preimage: it occurs at $t=1/k$ for $k\ne0$, with nullity equal to the multiplicity of $k$. A zero principal curvature gives no finite focal radius.
- At $p=(x,y,0)$ on $ax^2+by^2+cz^2=1$ with $a,b,c>0$, put $w=(ax,by,0)$ and $D=|w|$. For the outward normal $N=w/D$, the horizontal unit tangent $(-by,ax,0)/D$ and the vertical unit tangent $(0,0,1)$ diagonalise $S=-dN$. Their respective curvatures are $-ab/D^3$ and $-c/D$: restrict the negative normalised Hessian of the defining function to these directions. Only the first curvature is detected by the equatorial ellipse.
- The corresponding ellipsoid focal centres are $p-D^2 w/(ab)$ and $p-w/c$, from signed distances $-D^3/(ab)$ and $-D/c$ along $N$. They coincide exactly at $cD^2=ab$, giving one focal point of multiplicity two. Since $D^2=a(ax^2)+b(by^2)$ with $ax^2+by^2=1$, for $a\ne b$ the equatorial section has four umbilics when $c$ is strictly between $a,b$, two on the $y$-axis if $c=a$, two on the $x$-axis if $c=b$, and none otherwise. If $a=b$, the whole equator is umbilic for $c=a$ and none of it is for $c\ne a$. In the sphere case both centres are the origin.
- On a smooth embedded surface without boundary in three-space, $p$ is critical for $f_z(x)=|x-z|^2$ restricted to the surface exactly when $z-p$ is normal at $p$, including $z=p$. Writing $z=p+tN(p)$ at such a point, the Hessian on tangent vectors is $\operatorname{Hess}_p f_z(u,v)=2\langle (I-tS_p)u,v\rangle$. Criticality alone does not give degeneracy: the nullity counts precisely the principal values with $tk_i=1$, with multiplicity.
- At a nondegenerate critical point the Morse index is the number of principal values with $tk_i>1$. Equivalently, count the signed focal parameters $1/k_i$ **strictly between** $0$ and $t$, with their multiplicities, based at this $p$. This works in either direction on the normal line; $k_i=0$ contributes nothing and $t=0$ gives index zero.
- For the same surface the critical values of its normal endpoint map $(p,w)\mapsto p+w$ form a Lebesgue-null subset of three-space, by Sard's theorem on the normal bundle. Outside that set every critical point of $f_z$ is nondegenerate, so almost every choice of $z$ gives a Morse function. This uses no globally chosen unit normal.
- On a regular local sheet use the transported normal $N_t(F_t(p))=N(p)$, not a sign chosen anew from a parametrisation. Its shape operator on the common tangent hyperplane is $S_p(I-tS_p)^{-1}$, so the curvature belonging to a principal line becomes $k/(1-tk)$.
- On an oriented surface in three-space the area factor is $|(1-tk_1)(1-tk_2)|$. For a compact embedded smooth surface without boundary and with a global unit normal, all sufficiently small $|t|$ give embedded parallel surfaces and both factors are positive. Consequently $A(t)=A(0)-t\int H_\Sigma\,dA+t^2\int K\,dA$, integrating on the original surface with $H_\Sigma=k_1+k_2$.
- On a connected surface with $S=I$, the unit displacement $p+N(p)$ has zero differential and is a single centre; the image lies on its unit sphere. This conclusion is containment, not surjectivity onto the sphere.
- More generally, a connected subset of a smooth oriented surface on which $S=I$ lies in a single unit sphere, and one on which $S=0$ lies in an affine plane. No paths inside the subset are needed: in the sphere case the coordinate functions of $p+N(p)$ have zero differential there; in the plane case first the components of $N$, then height in the resulting constant normal direction, have this property. Their connected sets of critical values are singletons for nonempty subsets.
- The tangent-block calculation extends the local focal test to arbitrary codimension. It does not rule out collisions between distinct base points; uniform embeddedness and the small-offset area formula require separate arguments.

## Depends on

- [Principal curvatures and signed trace](quadratic-contact.md)
- [Riemannian volume](../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Morse function](../../../differentiable-manifolds/differential-topology/morse-theory/is-morse-function.md)

## Proof depends on

- [Sard's theorem for maps into Euclidean space](../../../differentiable-manifolds/differential-topology/sard-s-theorem/sard-theorem.md)
- [Morse lemma](../../../differentiable-manifolds/differential-topology/morse-theory/morse-lemma.md)
- [The tangent block of the normal endpoint differential](normal-endpoint-tangent-block.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=312), §8.2.1, Proposition 8.6, pp. 312–313; §8.3, Proposition 8.9, Theorem 8.10 and Lemma 8.11, pp. 322–324 (endpoint map, squared-distance Hessian and index). Here the index count follows directly from the signs of $1-tk_i$.
- Paulin, [same edition, Exercise E.94](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=336), p. 336 and solution pp. 360–362. The two centres above follow the construction $p+N/k$ in the solution, not its final expanded coordinates on p. 362. On the outward unit sphere $k=-1$ in both directions, so both centres must be $p-N=0$.
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=96), §10D, Exercises 10.8–9 and 10.11, pp. 96–97; hints and the connected-subset variant, pp. 195–196. The regular-sheet curvature formula follows by differentiating the transported normal in the offset parametrisation.
