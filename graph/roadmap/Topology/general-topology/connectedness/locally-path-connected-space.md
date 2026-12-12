# Locally path-connected space

A topological space $X$ is *locally path-connected* if, for every point $x \in X$, the path-connected neighbourhoods of $x$ form a basis of the neighbourhoods of $x$: every neighbourhood of $x$ contains a neighbourhood of $x$ that is path-connected. Here a subset $S \subseteq X$ is path-connected if it contains a point $s$ such that every point of $S$ is joined to $s$ by a [path](../../algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md) whose image lies in $S$; in particular $S$ is nonempty.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LocallyPathConnectedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/LocallyPathConnected.lean#L61 "LocallyPathConnectedSpace"), in `Mathlib.Topology.Connected.LocallyPathConnected`.
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=70), the author's online edition, §1.3, p. 61 (locally path-connected spaces, defined there with open path-connected neighbourhoods).
