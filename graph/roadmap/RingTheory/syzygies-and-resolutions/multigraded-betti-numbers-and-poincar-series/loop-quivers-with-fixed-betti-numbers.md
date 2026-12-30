# Loop quiver representations with fixed bigraded Betti numbers

Let $k$ be a field and $d\ge 0$ an integer. A finite-dimensional representation of the quiver with one vertex and $d$ labelled loops is a finite-dimensional $k$-vector space $V$ with a tuple $A=(A_1,\ldots,A_d)$ of endomorphisms, not required to commute. Put $r=\dim_k V$, $m=2d+2$ and $R=k[x,y]$, with $x,y$ of degrees $(1,0),(0,1)$ respectively.

Define an $\mathbb N^2$-graded $R$-module $M(V,A)$ by its pieces at $(a,b)\in\mathbb N^2$:

$$
M(V,A)_{a,b}=\begin{cases}
V\oplus V & a+b<m,\\
V & a+b=m,\\
0 & a+b>m.
\end{cases}
$$

Multiplication by either variable is the identity between pieces of total degree below $m$ and zero into degrees above $m$. For $0\le i\le m$, both multiplications with target $p_i=(i,m-i)$, whenever defined, use the map $P_i:V\oplus V\to V$ given by

$$
P_{2j}(v,w)=w-B_jv\quad(0\le j\le d+1),\qquad
P_{2j+1}(v,w)=v\quad(0\le j\le d),
$$

where $v,w\in V$, $B_0=0$, $B_1=\mathrm{id}_V$ and $B_{j+1}=A_j$ for $1\le j\le d$.

This assignment is a fully faithful functor to finite-dimensional bigraded $R$-modules with degree-zero maps. A morphism to a representation $(W,A')$ is a linear map $f:V\to W$ satisfying $f A_j=A'_j f$ for all $j$; its image acts by $f\oplus f$ below total degree $m$ and by $f$ in total degree $m$. The functor preserves and reflects indecomposability, meaning nonzero with no decomposition into two nonzero summands in the respective category.

For $u=(a,b)\le u'=(a',b')$ coordinatewise in $\mathbb N^2$, multiplication by $x^{a'-a}y^{b'-b}$ from degree $u$ to degree $u'$ has rank $\dim_k M(V,A)_{a',b'}$. For $h\in\mathbb N$ and $q\in\mathbb Z^2$, write $\beta_{h,q}$ for the dimension in bidegree $q$ of the $h$th homology of a bigraded free resolution of $M(V,A)$ tensored over $R$ with $k=R/(x,y)$. Its Betti numbers are

$$
\begin{aligned}
\beta_{0,(0,0)}&=2r,\\
\beta_{1,p_i}&=r &&(0\le i\le m),\\
\beta_{1,(0,m+1)}&=\beta_{1,(m+1,0)}=r,\\
\beta_{2,p_i+(1,1)}&=r &&(0\le i\le m),
\end{aligned}
$$

with all other entries zero.

## Depends on

- [Representations of a finite quiver](../../../Algebra/associative-algebras/quiver-representations-gabriel/representation.md)
- [Indecomposable quiver representations](../../../Algebra/associative-algebras/quiver-representations-gabriel/indecomposable.md)
- [Fully faithful structure on a functor](../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/fully-faithful-structure-on-a-functor/statement.md)
- [Multigraded modules over a polynomial ring](multigraded-polynomial-modules/multigraded-polynomial-module.md)
- [Degree-zero homomorphisms of multigraded modules](multigraded-free-modules-and-graded-free-resolut/is-degree-zero.md)
- [Multigraded free resolution](multigraded-free-modules-and-graded-free-resolut/multigraded-free-resolution.md)
- [Multigraded Betti number](multigraded-betti-numbers-after-residue-field-ba/multigraded-betti-number.md)

## Proof depends on

- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Exact pairs of maps](../../../Algebra/modules/exact-sequence-groups.md)
- [Multigraded free module](multigraded-free-modules-and-graded-free-resolut/multigraded-free-module.md)
- [Base change of a resolution to the residue field](multigraded-betti-numbers-after-residue-field-ba/base-changed-complex.md)
- [Degree pieces of the base-changed resolution](multigraded-betti-numbers-after-residue-field-ba/base-changed-degree-piece.md)
- [Betti numbers agree across comparable resolutions](invariance-of-multigraded-betti-numbers-across-g/multigraded-betti-number-eq-of-resolutio.md)
- [Maps preserving the coordinate axes and graphs of operators](maps-preserving-coordinate-axes-and-graphs.md)
- [A bigraded resolution from consecutive complementary subspaces](resolution-from-consecutive-complementary-subspaces.md)
- An idempotent splits its space into kernel and image. Each operator commuting with the idempotent preserves both summands.

## Expansion

Check the grading and Betti conventions. Take $K_i=\ker P_i$ for $0\le i\le m$ and $K_{-1}=K_{m+1}=0\oplus V$. Identify the degree-$m$ quotients using $P_i$ and read the Betti numbers from the free shifts. Recover the map in degree zero from the axes, diagonal and operator graphs. Apply the same description to idempotents to test indecomposability.

## Sources

The [quiver representation](../../../Algebra/associative-algebras/quiver-representations-gabriel/representation.md) and [multigraded Betti number](multigraded-betti-numbers-after-residue-field-ba/multigraded-betti-number.md) pages supply the conventions only. The embedding and the rank and Betti formulas are derived here.
