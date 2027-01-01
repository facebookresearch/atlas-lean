# A uniform distance bound gives a diameter bound

Let $G$ be a simple graph and let $k\in\mathbb N\cup\{\infty\}$. If the extended distance between every pair of vertices is at most $k$, then the extended diameter of $G$ is at most $k$. Here disconnected pairs have distance $\infty$, and the supremum of the distances is zero when the vertex set is empty.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SimpleGraph.ediam_le_of_edist_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Diam.lean#L143 "SimpleGraph.ediam_le_of_edist_le").
