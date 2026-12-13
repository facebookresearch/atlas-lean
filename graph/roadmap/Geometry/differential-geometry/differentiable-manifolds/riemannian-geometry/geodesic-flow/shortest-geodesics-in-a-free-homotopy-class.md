# Shortest geodesics in a free homotopy class

On a compact Riemannian manifold without boundary, every nontrivial free homotopy class contains a shortest loop. At unit speed it traces a geodesic whose final velocity is its initial velocity. Its length is a return time for the geodesic flow.

Let $M$ be a connected finite-dimensional smooth manifold without boundary, with a smooth Riemannian metric and its intrinsic distance. Let $C$ be a class of continuous maps $\mathbb R/\mathbb Z\to M$ under free homotopy: the initial point may move, and reversal is not imposed as an equivalence. Write $\ell(C)$ for the infimum of lengths of piecewise smooth representatives, counting the whole traversal, not just the image.

## Expansion

- **Stability and polygonal comparison.** Show that for each compact $K\subset M$ there is a $\rho>0$ such that loops $a,b$ are freely homotopic whenever $a$ takes values in $K$ and $d(a(t),b(t))<\rho$ for every $t$; that each class contains a finite geodesic polygon; and that rectifiable loops give the same infimum as piecewise smooth ones.
- **Attainment and the return of the velocity.** Show that if $M$ is complete, $\ell(C)$ is attained if and only if there are a compact $K$ and a minimising sequence in $C$ each of whose loops meets $K$; that a minimiser at constant speed is a smooth geodesic on the circle; and in particular that, if $M$ is compact and $C$ is nontrivial, some $v\in SM$ returns to itself at time $\ell(C)>0$ and the projection of its orbit over that period represents $C$. Show also that the prescribed class may require more than one traversal of the underlying orbit, so that $\ell(C)$ need not be the least period of $v$ (derived; not stated in the cited sources).
- **Displacement for one marking.** Give the universal cover $X$ the pullback metric. Show that if $g$ represents the deck conjugacy class corresponding to $C$, then $\ell(C)=\inf_{x\in X}d_X(x,gx)$, and that when $M$ is complete a shortest representative exists exactly when this function on $X$ has a minimum.
- **A positive bound on injectivity radius does not ensure attainment.** On $\mathbb R\times(\mathbb R/2\pi\mathbb Z)$ take $dr^2+f(r)^2d\theta^2$ with $f(r)=1+e^{-r}$. Show that this surface is complete, with negative curvature and a positive lower bound on its injectivity radius; that in each nonzero degree the length infimum is not attained; and that its unit geodesic flow has no periodic orbit.

## Depends on

- [Unit tangent bundle](unit-tangent-bundle.md), [geodesic velocity curves](is-geodesic-velocity-curve.md) and [flow on the unit tangent bundle](is-unit-geodesic-flow.md).
- [Closed geodesic in the intrinsic metric](../../../../metric-geometry/geodesics-in-metric-spaces/is-closed-geodesic.md).
- [Injectivity radius for the Riemannian exponential](../riemannian-exponential-map-injectivity-radius-an/injectivity-radius.md) and [sectional curvature](../curvature-of-riemannian-manifolds/sectional-curvature.md).
- [Paths between two points](../../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md) supply the loops downstairs and their lifts upstairs.

## Proof depends on

- [Pointwise injectivity radius](../riemannian-exponential-map-injectivity-radius-an/injectivity-radius-at.md) for the genuine exponential determines a short joining branch. The convex normal neighbourhoods and the local length characterisation are discussed in Paulin, Proposition 3.18, and Ludewig, Lemma 5.16.
- [Metric and geodesic completeness](../hopf-rinow-theorem/hopf-rinow.md), together with the properness and shortest-segment conclusions of classical Hopf–Rinow (Paulin, Theorem 3.28).
- Arclength factorisation, [equicontinuity](../../../../../Topology/uniform-spaces/equicontinuity.md), the compact-target Arzelà–Ascoli theorem, and metric length as the supremum of partition sums.
- [The Riemannian exponential on a complete manifold](../riemannian-exponential-map-injectivity-radius-an/is-riemannian-exp.md) is intertwined by the covering local isometry. The cited covering results give path and geodesic lifting and completeness upstairs; Cartan–Hadamard gives the global inverse on the unwrapped cylinder.

## Sources

- A. Portilla, J. M. Rodríguez and E. Tourís, [*Structure theorem for Riemannian surfaces with arbitrary curvature*](https://arxiv.org/pdf/0806.0090v1#page=5), §2, Theorem 2.5 and Definition 2.6, p. 3; §3, Lemma 3.1, p. 5 (preprint pagination). Despite the paper’s surface application, the lemma is for a complete Riemannian manifold of any finite dimension and a nontrivial free class. It uses a sequence contained in a compact set, not an assumption on all minimising sequences.

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=274), 2026–27, Proposition 3.18 and Corollary 3.20, pp. 274–279; Theorem 3.28 and Proposition 3.29, pp. 284–285. The proof of the corollary minimises in the given compact-manifold class. The properness assertion of Theorem 3.28 is what allows the use of Lemma 3.1 above with a compact set merely met by the loops.
- M. Ludewig, [*More differential geometry*](https://matthias-ludewig.eu/NotesAddendum.pdf#page=7), 30 August 2023, §5.7, Definition 5.14, Theorem 5.15 and Lemma 5.16, pp. 7–9 (free loops, energy minimisation and the short-joining homotopy); §5.5, Theorem 5.6, p. 2 (Cartan–Hadamard).
- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=534), 9 October 2025, §18.2, Propositions 18.5–18.6, pp. 534–535 (covering metrics and geodesic lifts).
- C. Sormani and G. Wei, [*The covering spectrum of a compact length space*](https://arxiv.org/pdf/math/0311398#page=8), §4, Lemmas 4.4 and 4.11, pp. 8–9 (minimum marked length, here with simply connected universal cover).
- B. de Smit, R. Gornet and C. J. Sutton, [*Sunada’s method and the covering spectrum*](https://doi.org/10.4310/jdg/1303219428), *Journal of Differential Geometry* **86** (2010), no. 3; [§2, Example 2.4, p. 5 of the open preprint](https://arxiv.org/pdf/0905.0380v2#page=5) (the compact-manifold formula and its conjugacy marking).
- C. Sormani and G. Wei, [*Various covering spectra for complete metric spaces*](https://web.math.ucsb.edu/~wei/paper/Sormani-Wei2015.pdf#page=4), §2, (2.3) and Example 2.3, pp. 174–176; §4.1, Definition 4.1, p. 179 (displacement for a specified starting lift). Their example of an unrealised positive displacement uses $1+e^{-r^2}$ and has a geodesic parallel at zero. The monotone profile studied above has no such parallel.
