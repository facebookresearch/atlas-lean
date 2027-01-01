# Do simple rational polytopes have superpolynomial distances with subpolynomially large face moves?

Use compact nonempty polytopes defined by finitely many linear half-space inequalities with rational coefficients in some basis of a finite-dimensional real vector space. The dimension is the affine span dimension, and facets are nonempty faces of dimension one less. A face is a convex extreme subset. A simple polytope has exactly its dimension many facets incident to each vertex. The vertices are extreme points. In the $m$-move graph two distinct vertices are adjacent if they belong to a common face of dimension at most $m$. Distances count edges, and the ordinary graph uses $m=1$.

This is the statement that for every integer sequence $m(n)>0$ with $m(n)\le n^\varepsilon$ eventually for every $\varepsilon>0$, there is a family $P_n$ with a linear objective and specified minimizing and maximizing vertices of distinct objective values for every $n$. Eventually $P_n$ is simple with connected ordinary graph and exactly $n$ facets, and its dimension is subpolynomial in the same sense. The $m(n)$-move distance from the maximizing to the minimizing vertex is eventually at least $n^q$ for every real $q$; the $m(n)$-move graph diameter also has this property. For every $0<\alpha<1$ and real $q$, eventually **all** vertex pairs whose absolute objective difference, divided by the full objective range, is at least $n^{-\alpha}$ have distance at least $n^q$.

Santos, who lets "$H(n,d)$ denote the maximum possible diameter of the graph of a $d$-polytope with $n$ facets" (Lemma 1.1), writes that "The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension", $H(n,d)\le n^{\log_2(d)+1}$ and, for $d\ge 3$, $H(n,d)\le \frac{2^{d-2}}{3}n$, that "In particular, no polynomial upper bound is known", and poses "Conjecture 1.3 (Polynomial Hirsch Conjecture). There is a polynomial $f(n)$ such that the diameter of every polytope with $n$ facets is bounded above by $f(n)$" (Section 1). A 2026 preprint claims a proof of the statement: OpenAI, "Superpolynomial graph diameter of simple polytopes", states in its abstract "We disprove the polynomial Hirsch conjecture. For every sufficiently large $n$, we construct a bounded simple rational polytope with exactly $n$ facets whose graph diameter grows faster than every fixed power of $n$. Its dimension grows more slowly than every positive power of $n$. For any prescribed subpolynomial $s(n)$, two vertices can remain superpolynomially far apart even when a single step may cross any face of dimension at most $s(n)$", and states it as its Theorem 1.1 (Section 1).

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-and-integer-optimization/linear-programming/simplex-algorithm.md)
- [Face-move graph](face-move-graph.md), whose shortest walks define the distances.
- [Normalized objective gap between polytope vertices](normalized-objective-gap-between-polytope-vertices.md).
- Bridge the finite rational half-space and finite convex-hull models; incidence of faces and distance in the graph with permitted moves.

## Proof depends on

A plan for a statement that no refereed source proves.

- [Comparing face-move and ordinary graph distances](face-move-distance-comparison.md)
- Analyze face moves in the constructed family and lower-bound the distance uniformly for all pairs with the normalized objective gap. Each value of the objective strictly between its values at the two endpoints of a walk is taken on a segment that joins two successive vertices of the walk, by linear interpolation. Estimate how many moves the crossings of such objective levels require, and show that the estimate survives the passage to bounded simple rational polytopes with exactly $n$ facets.

## Expansion

A plan for a statement that no refereed source proves.

The two formulations select the same kind of family and share the objective-gap clause. Endpoints have normalized gap one, so that clause implies the extremal distance bound; on the eventually connected graph, diameter is at least this distance. Thus the endpoint and diameter variants share one page.

The gap condition restricts only the two endpoints of a walk, not its intermediate vertices. Neither the definition of the face-move graph nor the comparison with ordinary graph distances supplies a family with this property.

## Sources

- F. Santos, "A counterexample to the Hirsch conjecture", *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1 (Lemma 1.1, the bounds of Kalai–Kleitman and of Barnette and Larman, Conjecture 1.3), <https://doi.org/10.4007/annals.2012.176.1.7>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1006.2814v3. Its reference 25 is G. Kalai and D. J. Kleitman, "A quasi-polynomial bound for the diameter of graphs of polyhedra", *Bulletin of the American Mathematical Society* 26 (1992), 315–316.
- F. Santos, "A counterexample to the Hirsch conjecture", arXiv:1006.2814v3 (2011), Section 1 (Lemma 1.1, Conjecture 1.3), <https://doi.org/10.48550/arXiv.1006.2814>.
- D. Barnette, "Wv paths on 3-polytopes", *Journal of Combinatorial Theory* 7 (1969), 62–70, <https://doi.org/10.1016/S0021-9800(69)80007-4>. Reference 1 in Santos's arXiv v3 account of the fixed-dimension bound.
- D. G. Larman, "Paths on polytopes", *Proceedings of the London Mathematical Society* (3) 20 (1970), 161–178, <https://doi.org/10.1112/plms/s3-20.1.161>. Reference 35 in the same account.
- D. Barnette, "An upper bound for the diameter of a polytope", *Discrete Mathematics* 10 (1974), 9–13, <https://doi.org/10.1016/0012-365X(74)90016-8>. Reference 3 in the same account.
- OpenAI, "Superpolynomial graph diameter of simple polytopes", preprint, November 24, 2026, abstract and Theorem 1.1 (Section 1), <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf>.
