/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.ModularTotalSearch
public import CSLibExt.Computability.Complexity.ModularTotalSearch.LeafMod
public import CSLibExt.Computability.Complexity.ModularTotalSearch.PPAModTwo

/-!
# The modular classes `PPA_q`: stated results

This module states, as a wanted result, that LONELY_q defines the same class `PPA_q` as BIPARTITE_q
for an integer `q ≥ 2` (after Göös, Kamath, Sotiraki and Zampetakis, Theorem 5).
Its docstring says how far its source covers it. The notions are those of
`CSLibExt.Computability.Complexity.ModularTotalSearch`. That LEAF_q also defines `PPA_q`, for
`q ≥ 2`, is proved as `Cslib.Complexity.ModularTotalSearch.syntacticClass_leafMod`, and that
`PPA_2 = PPA` as `Cslib.Complexity.ModularTotalSearch.PPAMod_two_eq_PPA`. The principle behind
BIPARTITE_q, that a finite bipartite graph with a vertex whose degree is not a multiple of `q` has
another such vertex, is proved as `SimpleGraph.IsBipartite.exists_ne_not_dvd_degree`.

## References

* Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ModularTotalSearch

open Cslib.SearchProblemsWanted

/-- **LONELY_q defines the class PPA_q.** For every integer $q \ge 2$, the class of the total search
problems that reduce to LONELY$_q$ (whose valid instances have dimension $n \ge 1$ and
$1 \le |V^*| \le q - 1$ designated vertices) is $\mathsf{PPA}_q$, the class of the total search
problems that reduce to BIPARTITE$_q$. Here a total search problem is a search relation in TFNP
(polynomially balanced, decidable in polynomial time, and total: every input has a solution), and it
reduces to a search relation $S$ when it has a search reduction to $S$: a pair of maps $A$ and $B$
computable in polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Theorem 5,
p. 11, proved in Appendix A, for its Definitions 2.1 and 2.2. The source does not prove the
statement for the problems as defined here: the designated node of BIPARTITE$_q$ may be any node
here, as in its §1 (p. 1), where Definition 2.1 puts it on the side $V$; and the valid instances of
LONELY$_q$ also have $n \ge 1$ and $|V^*| \ge 1$, where Definition 2.2 asks only $|V^*| \le q - 1$
(its reduction (3a) in Appendix A builds instances with $1 \le |V^*| \le q - 1$, and its reduction
(3b) assumes $n \ge q - 1$). -/
public theorem_wanted syntacticClass_lonelyMod (q : ℕ) (hq : 2 ≤ q) :
    syntacticClass (lonelyMod q) = PPAMod q

end Cslib.Complexity.ModularTotalSearch
