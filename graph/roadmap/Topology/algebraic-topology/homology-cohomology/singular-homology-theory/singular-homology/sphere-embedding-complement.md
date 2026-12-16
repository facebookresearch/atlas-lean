# What a sphere embedding tells us about its complement

Let $R$ be a commutative ring with unit. A topological embedding $D^k\hookrightarrow S^n$, $0\le k\le n$, has open, nonempty complement with zero reduced singular homology over $R$. If $B\subset S^n$ is the image of an embedding of $S^k$, $0\le k<n$, then

$$
\widetilde H_j(S^n\setminus B;R)\cong
\begin{cases} R & j=n-k-1,\\0&j\ne n-k-1\end{cases}\qquad (j\ge0).
$$

Here $H_j(-;R)$ is singular homology with coefficients in the $R$-module $R$. For reduced homology we augment the singular chains in degree $-1$ by $R$, with $\epsilon:C_0(X;R)\to R$ sending each point to $1$. Thus reduced zero-cycles have total coefficient zero. Neither embedding has to be smooth or locally flat. The formula gives an isomorphism of modules, not a preferred sign for a generator, a retraction onto a standard sphere, or the fundamental group of the complement.

**Why passing to smaller embedded boxes works.** Suppose $X$ is Hausdorff and $(X_i)$ is a nonempty directed family of subspaces under inclusion. Assume every compact subset of $X$ lies in a single $X_i$. For every $j\ge0$, the maps induced by inclusion give an isomorphism $\varinjlim_i H_j(X_i;R)\longrightarrow H_j(X;R)$. A singular chain uses finitely many maps from compact simplices; the union of their images is compact. Thus a cycle in $X$ already occurs in one stage. If a cycle at stage $i$ becomes a boundary in $X$, capture its bounding chain at a stage $h$ and take a common upper bound for $i,h$. There the cycle is a boundary. This is precisely the zero test in the direct limit, not an assertion that the transition maps on homology are injective. The same argument works for augmented zero-cycles. A family of increasing open sets with union $X$ satisfies the compact-capture condition.

**Using Mayer–Vietoris in reduced degree zero.** For an ordered open cover $U,V$ of $Y$, the [ordinary Mayer–Vietoris sequence](../mayer-vietoris.md) comes from the short exact sequence of the intersection chains, the direct sum of the chains on the two opens, and the small chains of $Y$. The first map is inclusion in the first summand and minus inclusion in the second; the next adds the two chains. Augment all three complexes: the additional row in degree $-1$ is

$$
0\longrightarrow R\xrightarrow{\,r\mapsto(r,-r)\,} R\oplus R\xrightarrow{\,(a,b)\mapsto a+b\,} R\longrightarrow 0.
$$

In this row the kernel of addition consists precisely of the signed diagonal pairs. The row commutes with the degree-zero augmentations because inclusions preserve the sum of coefficients. Small chains contain every point; their inclusion computes ordinary homology and is the identity in degree $-1$, hence computes reduced homology as well. The long exact sequence of these augmented complexes is therefore the reduced Mayer–Vietoris sequence, including the term $\widetilde H_0(U\cap V;R)$ used below.

**The ball.** Use a parametrisation by the closed cube. For $k=0$, removing one point leaves $\mathbb R^n$ (a singleton if $n=0$). Its contraction to a point gives zero reduced homology with coefficients in $R$. For $k>0$, cut the cube in half perpendicular to the first coordinate. Denote the two closed images by $P,Q$ and their common face by $F$. The open sets $S^n\setminus P,S^n\setminus Q$ cover $S^n\setminus F$ and intersect in the complement of the whole cube. By induction the face complement has zero reduced homology. Reduced Mayer–Vietoris therefore injects each reduced homology group of the whole-cube complement into the sum of the groups for the two half-cube complements. These complements are nonempty: an embedded closed cube cannot be all of $S^n$, since a cube is contractible and $S^n$ has nonzero reduced integral homology in degree $n$ by [the homology of spheres](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=129).

If a class were nonzero, it would remain nonzero for at least one half. Repeat in that half, always bisecting **the same coordinate**. The nested boxes intersect in a single slice homeomorphic to $D^{k-1}$; their open complements exhaust the complement of that slice. Compact capture now says that the class surviving at every chosen stage survives in the slice complement. This contradicts the induction hypothesis. The argument applies also in reduced degree zero; in particular with integral coefficients the ball complement is path-connected. Acyclic does not mean contractible.

**The sphere.** For $k=0$ the two deleted points leave a space homotopy equivalent to $S^{n-1}$ (remove one, then retract punctured Euclidean space radially). Its reduced homology over $R$ is therefore $R$ in degree $n-1$ and zero in every other nonnegative degree, including when $n=1$ and the retract is $S^0$. For $k>0$, write the embedded sphere as the union of the images of its closed hemispheres, with common equator $E$. Their open complements cover $S^n\setminus E$, and both are acyclic by the ball calculation. The reduced connecting map gives $\widetilde H_{j+1}(S^n\setminus E;R)\cong\widetilde H_j(S^n\setminus B;R)$ for $j\ge0$. Induction gives the formula. The complement is open by compactness of $B$ and nonempty since $S^k$ and $S^n$ have distinct integral homology for $k<n$. In codimension one ordinary $H_0=R\oplus R$; in higher codimension $H_0=R$. These formulas hold also for the zero ring. To count components we use integral coefficients.

For a knot $K\subset S^3$, take $n=3$ and $k=1$. Its **complement** has $H_0(S^3\setminus K;R)\cong H_1(S^3\setminus K;R)\cong R$ and $H_j(S^3\setminus K;R)=0$ for $j\ge2$. These groups do not distinguish a knotted circle from an unknot.

**Separation, including the frontier.** For $n\ge1$ let $k=n-1$. Ordinary integral $H_0$ is [free on the path components](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SingularHomology/HomologyZero.lean#L35 "TopCat.singularHomology₀Iso"); its rank here is two, so the complement has exactly two path components. It is open in a locally path-connected sphere; these are also its connected components and are open. Each frontier is contained in $B$. For the reverse inclusion, take any $x\in B$ and any open neighbourhood $W$ of $x$. Choose a small relative open cap about $x$ in $B\cap W$ whose complement in $B$ is a closed $(n-1)$-ball (a singleton when $n=1$). Removing just that closed ball leaves a path-connected space. Join points of the two components by a path there. Its first and last encounters with the closed set $B$ must lie in the cap; approaching those encounters from the two ends gives points of both components in $W$. Thus $B$ is the frontier of **each** component. This does not make their closures balls.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md): the coefficient ring $R$, including the zero ring.
- [Singular homology with coefficients](../singular-homology-functor.md): use the coefficient module $R$ for both the ball and the sphere complement; specialise to the integers to count path components.
- [The singular chain complex](../singular-chain-complex-functor.md): its degree-zero augmentation specifies the reduced groups in the statement.

## Proof depends on

- [A contractible space has trivial reduced singular homology](contractible-reduced-homology-vanishes.md): with integer coefficients this distinguishes a closed cube from $S^n$, so the cube cannot fill the ambient sphere.
- [Homology invariance under weak homotopy equivalences](weak-equivalence-homology-isomorphism.md): a homotopy equivalence is a weak homotopy equivalence. Apply the result to the additive group of $R$ in the point and radial-retraction cases; the induced maps are $R$-linear and preserve the augmentation.
- [The singular homology Mayer–Vietoris sequence](../mayer-vietoris.md): its signed open-cover chain sequence, augmented as above, gives the half-cube injection and the hemisphere connecting isomorphism.

## Expansion

Start with the two $k=0$ cases. A homotopy equivalence and its inverse induce inverse maps on homology because [homotopic maps induce equal maps with the same coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SingularHomology/HomotopyInvariance.lean#L57 "TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor"). In degree zero these maps also identify the kernels of augmentation. The point has zero reduced homology; for the radial retract use Paulin's Theorem 5.21: $\widetilde H_j(S^m;R)$ is $R$ for $j=m$ and zero otherwise. For $m=0$ this uses the kernel of addition $R\oplus R\to R$, not the ordinary degree-zero group.

Isolate compact capture for both a cycle and a filling: a class surviving on every chosen half cannot vanish on the limiting slice. Derive the reduced Mayer–Vietoris sequence by adjoining the signed augmentation row before applying it to half-cubes or hemispheres. Finally, ordinary $H_0$ is a direct sum of one copy of the coefficient module per path component. Use $\mathbb Z$ to deduce path-connectedness for the ball complement and the count of two for a codimension-one sphere; the cap argument is still needed for the two frontiers.

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=130), ENS M1, 2009–10, Proposition 5.7 and Corollary 5.8 (homotopy invariance); Theorem 5.21 (sphere homology), and §5.3, Proposition 5.22 through Theorem 5.26, printed pp.129–135.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=178), §2.B, Proposition 2B.1.
