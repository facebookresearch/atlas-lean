# When does an immersion have an embedded image?

An immersion straightens near each **source** point. To straighten its **image** near a target point, one chart must account for everything that arrives there. Properness and a constant number of visits give one way to pass from the first statement to the second: a proper immersion with exactly $k$ points in each nonempty fibre is a smooth $k$-sheeted covering of its embedded image.

Let $f:M\to N$ be a smooth immersion of finite-dimensional real smooth manifolds, Hausdorff, second countable and without boundary. Write $S=f(M)$ with the subspace topology.

**One branch versus the whole image.** Around $x\in M$ there is an open set $U$ on which $f$ has coordinate expression $u\mapsto(u,0)$. This makes $f|_U$ an embedding, but says nothing about points of $M$ outside $U$. For example, take $t\mapsto(t,\alpha t)\bmod\mathbb Z^2$ in the two-torus, with $\alpha$ irrational. The derivative never vanishes and two parameters with the same image would differ by an integer whose product with $\alpha$ is also an integer. On the vertical circle above any first coordinate, the winding meets a translate of the irrational rotation orbit: a countable dense set. Thus the image is dense and has empty interior. It is not closed in any open neighbourhood of an image point, whereas a coordinate slice is relatively closed in its chart.

**Testing a lift.** An immersion is a smooth embedding when it is also a homeomorphism onto $S$. In that case $f(U)$ is relatively open in $S$: after shrinking the target chart around $f(x)$, the entire image in it is the single coordinate slice. Projection onto the first coordinates is the smooth inverse there. These charts make $S$ an embedded submanifold and $M\to S$ a diffeomorphism.

Consequently, for an embedding and *any* set map $g:P\to M$ from another such manifold, $g$ is smooth if and only if $f\circ g$ is smooth. The forward implication is composition. In reverse, continuity of the composite into $N$ gives continuity into $S$ by the subspace topology, hence continuity of $g$ by the homeomorphism. At each $p\in P$ the lift therefore stays in the chosen source patch near $g(p)$ on a neighbourhood of $p$. Projecting the smooth composite in slice coordinates recovers the coordinates of $g$ there. This last argument works for an injective immersion if continuity of $g$ is assumed; it cannot supply continuity on its own.

In particular, Paulin’s ENS exercise E.29(1) is false as printed: its sketch uses the chart of one branch without ensuring the lift stays there. Take $M$ to be the disjoint union of the vertical line and the positive horizontal ray, and $f$ their inclusion component by component in the plane. Put $g(0)$ at the origin on the line, and for nonzero $t$ put $g(t)$ at the ray point of coordinate $t^2$. The composite is the polynomial map $t\mapsto(t^2,0)$, but the preimage under $g$ of the open line component is the nonopen singleton $\{0\}$. The submersion test in E.29(3) works in the other direction: a surjective submersion $q$ has local smooth sections $s$, so a map $h$ out of its base is locally $(h\circ q)\circ s$.

**Properness controls returning branches.** Here proper means that inverse images of compact sets in the *ambient target* are compact. Such an $f$ is closed: given a closed $C\subset M$ and a compact neighbourhood $K$ of a target point, $f(C)\cap K=f(C\cap f^{-1}(K))$ is compact, hence closed in $N$. The interiors of such $K$ cover $N$. In particular, if $f$ is injective, its inverse on $S$ is continuous and $S$ is closed: this is a closed embedding. Compact source suffices. Closedness is extra: the inclusion $(0,1)\hookrightarrow\mathbb R$ is an embedding, but its image is not closed and the inverse image of $[0,1]$ is not compact.

**Counting sheets.** Suppose $f$ is proper and fix a positive integer $k$ such that every point of $S$ has exactly $k$ preimages. Over $y\in S$ choose disjoint open patches $U_1,\ldots,U_k$, one at each preimage, on each of which $f$ is an embedding. The closed complement of their union has closed image missing $y$. Its complement is therefore a target neighbourhood $V$ of $y$ with $f^{-1}(V)\subseteq\bigcup_i U_i$. This is where properness enters: listing the preimages of $y$ alone does not rule out distant source points mapping arbitrarily near $y$.

Put $W=S\cap V$. Each $z\in W$ has at most one preimage in each patch and none outside them. To reach $k$, it must have one in *every* patch. Thus $W=f(U_i)\cap V$ for every $i$. The first branch gives an embedded chart for $W$ near $y$; shrink $V$ within that chart if necessary. These slices on overlapping neighbourhoods give the same induced smooth structure: a change of slice coordinates is an ambient chart change restricted to the slice and followed by coordinate projection. Now $f^{-1}(W)$ is the disjoint union of the open sets $U_i\cap f^{-1}(V)$, each mapped diffeomorphically onto $W$, with inverse given by the corresponding branch coordinates. This is even covering over $S$, not over $N$. In fact $S$ is closed, since $f$ is closed.

For instance, $z\mapsto z^2$ from the unit circle into the complex plane covers the unit circle twice, but is neither an embedding of the source nor a covering of the plane. By contrast $t\mapsto(\sin t,\sin 2t)$ on $\mathbb R/(2\pi\mathbb Z)$ is also proper by compactness and is immersive: $\cos t$ and $\cos 2t$ never both vanish. Away from the origin the first coordinate is nonzero, so the second determines $\cos t$ as well. At the origin the two parameters $0$ and $\pi$ have distinct tangent lines. The multiplicity jumps and the crossing is not an embedded curve. Counting connected components of possibly positive-dimensional fibres for a proper constant-rank map, as in ENS E.34(3), is a different problem.

## Counting fibre components

The map need not be an immersion in [Paulin’s E.34(3), p. 42](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=42). Let $g:P\to N$ be a proper smooth map of constant rank between Hausdorff, second-countable, finite-dimensional smooth manifolds without boundary. Suppose there is a fixed positive integer $k$ such that $g^{-1}(y)$ has exactly $k$ connected components for every $y\in g(P)$. Then $g(P)$ is a smooth embedded submanifold of $N$. Paulin gives the argument for components in the [indication to E.34(3), p. 55](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=55).

## Expansion

- Distinguish an embedded source patch from a relatively open patch of the full image, using the dense irrational winding.
- Characterise a smooth embedding by its induced diffeomorphism onto an embedded image; derive the composite smoothness test for arbitrary set maps.
- Prove the continuous-lift version for injective immersions and exhibit a discontinuous lift with smooth composite.
- Deduce closed embeddedness for a proper injective immersion, and distinguish it from embeddedness alone.
- Prove that a proper immersion of constant finite nonempty-fibre cardinality evenly covers its embedded image; contrast the double circle and the transverse crossing.

## Depends on

- [Injective differential gives an immersion](immersion-at-of-injective-mfderiv.md).
- Give the image the [subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md). A covering is tested on evenly covered open subsets of that image.

## Proof depends on

- [Constant rank coordinates](../../../../../Analysis/calculus-in-normed-spaces/constant-rank-theorem.md), in the full source-rank case, give the slice and its coordinate projection.
- On a compact target neighbourhood, use [closed subsets of compact spaces](../../../../../Topology/compactness/closed-subset-compact.md), [compactness of continuous images](../../../../../Topology/compactness/compact-image.md), and [closedness of compact subsets in Hausdorff spaces](../../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md).
- The winding example uses density of the orbit of an irrational circle rotation.

## Sources

- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007: [Thm. 2.8, pp. 17–18, and the winding on p. 20](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=17); [Props. 2.16–2.18, pp. 24–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=24). Compare [E.29(1), (3), p. 41, and E.34(2), p. 42](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=41) with the [sketches on pp. 53 and 54–55](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=53); the continuity correction above concerns E.29(1).
- F. Paulin, *Variétés différentielles et formes différentielles*, 2018–2019: [Thm. 1.8, p. 16](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=8), and [Props. 1.16–1.18, pp. 22–24](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=11) (PDF sheets 8 and 11–12). The accelerated course gives the local form and embedding criteria, not the additional ENS exercise sketches.
- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [Example 1.109, p. 58 (PDF p. 66)](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=66), for the irrational winding.
- J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, vol. I, 9 October 2025, [§8.6, pp. 260–265](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=260), for returning branches and the embedding criterion (Prop. 8.17).
- The mathlib community, [`Manifold.IsSmoothEmbedding`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/SmoothEmbedding.lean#L64-L71), for the distinction between the immersion and topological embedding hypotheses.
