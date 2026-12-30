# Universal bound on the turn of shortest paths on convex surfaces

Shortest paths on the surface of a convex solid in space can bend, but only boundedly: their total turn is at most one constant, which depends neither on the solid nor on the path.

**Theorem (Lebedeva and Petrunin).** Let $K \subset \mathbb R^3$ be a closed convex set with nonempty interior, and give its boundary $\Sigma = \partial K$ the [induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md) $d_\Sigma$ of the Euclidean distance. Here $K$ need not be bounded, and $\Sigma$ need not be smooth, strictly convex or connected: for a slab between two parallel planes, $\Sigma$ consists of the two planes, and points on different planes are at infinite intrinsic distance. Let $\gamma \colon [0, \ell] \to \Sigma$, where $\ell \ge 0$, be a shortest path of $\Sigma$ parametrized by arc length, that is, a [geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md) of $(\Sigma, d_\Sigma)$ from $\gamma(0)$ to $\gamma(\ell)$ with $\ell = d_\Sigma(\gamma(0), \gamma(\ell))$; in particular its endpoints are at finite intrinsic distance. Then the [turn](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/polygonal-samples.md) of $\gamma$ as a curve in $\mathbb R^3$ satisfies

$$
\Phi(\gamma) \le 1000^{1000}.
$$

## Remarks

The source's claims beyond the statement above.

- The corresponding optimal bound in the plane is $2\pi$ (§1, p. 1). In space the turn of a shortest path can exceed $2\pi$, by the [example of Bárány, Kuperberg and Zamfirescu](shortest-path-turning-more-than-a-full-turn.md), and the source expects the best possible constant to exceed $2\pi$ only slightly (§1, p. 1). The source states the planar bound and this expectation without proof.
- The minimality of $\gamma$ cannot be dropped: on convex surfaces, geodesics whose length does not exceed the intrinsic diameter of their surface can have arbitrarily large turn (§12, p. 17). The source states this without proof.
- A geodesic's spherical image, the path traced by the outer unit normal, is at least as long as its turn; the source states this without proof (§1, p. 1). Pogorelov conjectured local rectifiability of this image for geodesics on convex surfaces; that would be stronger than Liberman's bound on the turn of short geodesics in terms of the ratio of the diameter to the inradius of the body (§1, p. 1). Counterexamples to forms of the conjecture are due to Zalgaller, Milka and Usov (§1, p. 1). The source cites Liberman's bound and these counterexamples without proof.
- A. Petrunin and S. Zamora Barrera prove the same inequality for geodesics on any oriented smooth surface (Exercise 15.23, p. 131, with its semisolution on p. 201). They phrase Pogorelov's hypothesis as a length bound for spherical images of shortest paths, which would be stronger than the bound of this page, and note counterexamples to every variant of it, which they cite without proof (remark after Exercise 15.28, p. 133).
- Whether every dimension $m$ has a constant $C_m$ bounding the turn of every shortest path on every convex hypersurface in $\mathbb R^m$ is posed as an open question (§12, Question 12.3, p. 17).

## Depends on

- [Convex set](../convex-set.md)
- [Measuring bend by sampling a traversal](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/polygonal-samples.md)
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Proof depends on

- [Turn is lower semicontinuous under pointwise convergence](lower-semicontinuity-of-turn.md)

## Expansion

A good expansion adds pages for the results the source's proof uses, with their locators: the approximation of shortest paths on converging convex surfaces (Proposition 2.2, p. 3); Liberman's lemma on the developments of a geodesic (Lemma 3.1, p. 5); the bound for the turn of a development (Corollary 4.1, p. 6) and the Tongue Lemma (Lemma 4.2, p. 6); the subdivision of shortest paths into almost straight arcs (Lemma 5.1, p. 7); the subarc in an almost constant direction (Proposition 6.1 with Lemmas 6.2 and 6.3, pp. 8–10); the results on drifting geodesics (§§7–9, pp. 10–14); and the geometric growth of their twists (Proposition 10.3, pp. 15–16).

## Sources

- N. Lebedeva and A. Petrunin, *On the total curvature of minimizing geodesics on convex surfaces*, Algebra i Analiz 22 (2010), no. 5, 140–153; St. Petersburg Math. J. 22 (2011), no. 5, 803–812; read in arXiv:1511.07911v3, <https://arxiv.org/abs/1511.07911v3>: §1, Main Theorem 1.1 and the remarks after it, p. 1; §2, the definitions of total curvature and of convex surfaces, pp. 2–3; the steps of the proof listed above; §12, p. 17.
- A. Petrunin and S. Zamora Barrera, *What is differential geometry: curves and surfaces*, arXiv:2012.11814v7 (31 December 2025), <https://arxiv.org/abs/2012.11814v7>: §15G, Exercise 15.23, p. 131, its semisolution, p. 201, and the remark after Exercise 15.28, p. 133.
