# The labelled arrows of a Schreier quiver

Let $V$ be a vertex type, $M$ a type acting on $V$ by a specified operation, and $\iota:S\to M$ a map from a set of labels. The Schreier quiver has a copy of $V$ as its vertices. An arrow from $x$ to $y$ is a label $s\in S$ with $\iota(s)x=y$. Distinct labels give distinct arrows even when their endpoints agree. Loops are allowed. An empty label set gives no arrows, and an empty vertex type gives no vertices. No group law or generation assumption is needed for the quiver itself.

Source: Mathlib, [`Quiver.SchreierGraph.schreierGraphQuiver`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Quiver/Schreier.lean#L92 "Quiver.SchreierGraph.schreierGraphQuiver").
