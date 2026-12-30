# Shortest geodesics in a free homotopy class

On a compact Riemannian manifold without boundary, every nontrivial free homotopy class contains a shortest loop. At unit speed it traces a geodesic whose final velocity is its initial velocity. Its length is a return time for the geodesic flow.

Let $M$ be a connected finite-dimensional smooth manifold without boundary, with a smooth Riemannian metric and its intrinsic distance. Let $C$ be a class of continuous maps $\mathbb R/\mathbb Z\to M$ under free homotopy: the initial point may move, and reversal is not imposed as an equivalence. Write $\ell(C)$ for the infimum of lengths of piecewise smooth representatives, counting the whole traversal, not just the image.

## Expansion

- **Stability and polygonal comparison.** Extend short-joining stability from piecewise $C^1$ loops on complete manifolds to continuous loops on arbitrary $M$: for each compact $K\subset M$, find one $\rho>0$ that works whenever $a$ takes values in $K$ and $d(a(t),b(t))<\rho$ for every $t$. Beyond the compact-manifold polygon comparison, show that every continuous free homotopy class on $M$ contains a finite geodesic polygon and that rectifiable representatives give the same length infimum as piecewise smooth representatives.
- **Attainment and the return of the velocity.** For complete $M$, prove that $\ell(C)$ is attained exactly when some minimizing sequence in $C$ has every loop meeting a common compact set. Show that a constant-speed minimizer is a smooth geodesic on the circle, including across the parameter seam. For compact $M$ and nontrivial $C$, deduce that $\ell(C)>0$ and that some $v\in SM$ returns to itself at time $\ell(C)$ with projected orbit in $C$. Give a class that requires repeated traversal, so this return time need not be the least period (derived; not stated in the cited sources).
- **Displacement for one marking.** Give the universal cover $X$ of $M$ the pullback Riemannian metric and write $d_X$ for its intrinsic distance. Use length-preserving path lifting for the pullback metric and the correspondence between free homotopy classes and deck conjugacy classes to prove $\ell(C)=\inf_{x\in X}d_X(x,g(x))$ for any deck transformation $g$ in the conjugacy class corresponding to $C$. For complete $M$, prove that a shortest representative exists exactly when the displacement function has a minimum on $X$.
- **A positive bound on injectivity radius does not ensure attainment.** For the metric $dr^2+f(r)^2d\theta^2$ on $\mathbb R\times(\mathbb R/2\pi\mathbb Z)$ with $f(r)=1+e^{-r}$, prove completeness, negative curvature, and a uniform positive lower bound on the injectivity radius. Show that the length infimum is not attained in any nonzero degree and that the unit geodesic flow has no periodic orbit.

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
- [Homotopy of loops within the pointwise injectivity radius](short-joining-loop-homotopy.md)
- [Length comparison for a limiting geodesic polygon](limiting-geodesic-polygon.md)
- [Translation length of a deck transformation](deck-transformation-translation-length.md)

## Sources

- A. Portilla, J. M. Rodríguez and E. Tourís, [*Structure theorem for Riemannian surfaces with arbitrary curvature*](https://arxiv.org/pdf/0806.0090v1#page=5), §2, Theorem 2.5 and Definition 2.6, p. 3; §3, Lemma 3.1, p. 5 (preprint pagination). Despite the paper’s surface application, the lemma is for a complete Riemannian manifold of any finite dimension and a nontrivial free class. It uses a sequence contained in a compact set, not an assumption on all minimising sequences.

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=274), 2026–27, Proposition 3.18 and Corollary 3.20, pp. 274–279; Theorem 3.28 and Proposition 3.29, pp. 284–285. The proof of the corollary minimises in the given compact-manifold class. The properness assertion of Theorem 3.28 is what allows the use of Lemma 3.1 above with a compact set merely met by the loops.
- M. Ludewig, [*More differential geometry*](https://matthias-ludewig.eu/NotesAddendum.pdf#page=7), 30 August 2023, §5.7, Definition 5.14, Theorem 5.15 and Lemma 5.16, pp. 7–9 (free loops, energy minimisation and the short-joining homotopy); §5.5, Theorem 5.6, p. 2 (Cartan–Hadamard).
- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=534), 9 October 2025, §18.2, Propositions 18.5–18.6, pp. 534–535 (covering metrics and geodesic lifts).
- C. Sormani and G. Wei, [*The covering spectrum of a compact length space*](https://arxiv.org/pdf/math/0311398#page=8), §4, Lemmas 4.4 and 4.11, pp. 8–9 (minimum marked length, here with simply connected universal cover).
- B. de Smit, R. Gornet and C. J. Sutton, [*Sunada’s method and the covering spectrum*](https://doi.org/10.4310/jdg/1303219428), *Journal of Differential Geometry* **86** (2010), no. 3; [§2, Example 2.4, p. 5 of the open preprint](https://arxiv.org/pdf/0905.0380v2#page=5) (the compact-manifold formula and its conjugacy marking).
- C. Sormani and G. Wei, [*Various covering spectra for complete metric spaces*](https://web.math.ucsb.edu/~wei/paper/Sormani-Wei2015.pdf#page=4), §2, (2.3) and Example 2.3, pp. 174–176; §4.1, Definition 4.1, p. 179 (displacement for a specified starting lift). Their example of an unrealised positive displacement uses $1+e^{-r^2}$ and has a geodesic parallel at zero. The monotone profile studied above has no such parallel.
