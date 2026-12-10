# Path lifting for covering maps

Let $p\colon E \to X$ be a [covering map](covering-map.md), let $\gamma\colon [0,1] \to X$ be a continuous map and let $e \in E$ be a point with $p(e) = \gamma(0)$. Then there is a continuous map $\widetilde\gamma\colon [0,1] \to E$ with $p \circ \widetilde\gamma = \gamma$ and $\widetilde\gamma(0) = e$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsCoveringMap.exists_path_lifts`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Lifting.lean#L217 "IsCoveringMap.exists_path_lifts"), in `Mathlib.Topology.Homotopy.Lifting`.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=69), Cambridge University Press, 2002, §1.3, p. 60 (existence in the path lifting property, the case of Proposition 1.30 where $Y$ is a point); see [unique lifting](unique-lifting.md) for uniqueness.
