# Union area of disks under contraction

Fix $N\geq1$ and radii $r_i\geq0$. Let $p=(p_i)_{i=1}^N$ and $q=(q_i)_{i=1}^N$ be labeled configurations in the Euclidean plane, with $\|q_i-q_j\|\leq\|p_i-p_j\|$ for each pair of labels. Write $D(x,r)$ for the closed planar disk centered at $x$ with radius $r$. Then

$$
\operatorname{area}\!\left(\bigcup_{i=1}^N D(q_i,r_i)\right)
\leq \operatorname{area}\!\left(\bigcup_{i=1}^N D(p_i,r_i)\right).
$$

Each label keeps its own radius; the disks need not be congruent. There is no assumption of a continuous contraction in the plane. The Open Problems Project asks the union-area question as problem 18; its entry (revised 3 Aug. 2003) records the status “Solved by K. Bezdek and R. Connelly.” The companion [intersection-area comparison](intersection-area-of-disks-under-contraction.md) has the reverse inequality.

## Depends on

- [Endpoint contractions of labeled centers](endpoint-contractions-of-labeled-centers.md).
- [Euclidean volume](../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md) in dimension two.

## Proof depends on

- [A four-dimensional motion of planar centers](a-four-dimensional-motion-of-planar-centers.md). Reverse the analytic contraction to expand from $q$ to $p$ in four dimensions.
- [Ball volumes under expansion in two extra dimensions](ball-volumes-under-codimension-two-expansion.md), its union-volume conclusion for the two flat endpoint configurations in dimension two.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://doi.org/10.1515/crll.2002.101), J. reine angew. Math. 553 (2002), 221–236, §3, Corollary 1, with the roles of the endpoints exchanged in inequality (1); locators are those of arXiv:math/0108098v1.
- [The Open Problems Project, problem 18](https://topp.openproblem.net/p18), “Pushing Disks Together.”
