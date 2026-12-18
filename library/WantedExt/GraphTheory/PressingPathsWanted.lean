/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import MathlibExt.GraphTheory.PressingPaths

/-!
# Connectivity of successful pressing lists on a path

In the pressing game a black pivot is whitened and isolated, the colors of its neighbors flip,
and the graph induced on them is complemented. A successful pressing list ends with no edges
and all vertices white. On a finite path any two such lists are joined by a walk in
`PressingGame.solutionGraph`. An all-white path with an edge has no successful list: the empty
list leaves the edge intact, and no first press is legal.

## References

- [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
  (Theorem 7, p. 8)][bixby2013pressingv1].
-/

@[expose] public section

namespace PressingGame

/-- **Pairwise connectivity of pressing lists on a path.**
For every `n : ℕ` and every Boolean coloring of the path on `Fin n`, any two successful pressing
lists are joined by a walk through successful lists. Consecutive lists are distinct, have equal
length, and share an ordered subsequence at most two entries shorter than that length. This
asserts pairwise reachability, not existence.

Source: [Bixby, Flint and Miklós, *Proving the pressing game conjecture on linear graphs*
(Definition 3, p. 6; Theorem 7, p. 8)][bixby2013pressingv1]. -/
public theorem_wanted path_pressing_preconnected (n : ℕ) (black : Fin n → Bool) :
    (solutionGraph { graph := SimpleGraph.pathGraph n, black := black }).Preconnected

end PressingGame
