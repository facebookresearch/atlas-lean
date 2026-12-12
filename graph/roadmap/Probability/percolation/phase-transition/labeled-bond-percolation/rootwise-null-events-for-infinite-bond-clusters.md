# Rootwise null events for infinite bond clusters

Let $V$ be the countable vertex set of a [labelled bond graph](labelled-independent-bond-law.md). With a probability law $\mu$ on retained-label configurations, let $A_v$ be the event that the open cluster containing $v$ is infinite. Assume each $A_v$ is measurable. Let $A$ be the event that at least one open cluster is infinite. Then $A$ is measurable and

$$\mu(A)=0\quad\Longleftrightarrow\quad\mu(A_v)=0\text{ for every }v\in V.$$

The equivalence quantifies over all vertices; it does not require the law to be invariant under vertex relabellings.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)

## Proof depends on

The closure of a sigma-algebra under countable unions, monotonicity of measure and the nullity of a countable union of measurable null sets.

## Proof

Every infinite open cluster contains a vertex, so $A=\bigcup_{v\in V} A_v$. This union is countable, and thus is measurable. If each $A_v$ is null, countable subadditivity gives $\mu(A)=0$. Conversely each $A_v\subseteq A$, so monotonicity gives nullity of each $A_v$ when $A$ is null.

## Sources

- [Cambridge measure theory notes, Appendix B.1](https://www.dpmms.cam.ac.uk/~cmw50/resources/Part-II-AoF/AoFApp2.pdf), pp. 163–164, for sigma-algebras and countable additivity (apply it to the successive disjoint differences of the union).
- [J. E. Steif, *Percolation*, Lecture 2, Proposition 2, first part](https://www.math.chalmers.se/~steif/perclecture2.pdf), for the countable-union argument in the lattice case.
- At the fixed Lean release, [`percolates_null_iff`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalPercolation/GraphGeometry/VertexBall.lean#L135-L140) uses the same union for labelled bonds. This is a source locator for the argument, not a separate comparator verdict.
