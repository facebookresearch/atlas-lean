/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.FixedSizeIndependentSet

/-!
# INDEPENDENT-SET with a fixed target size is decidable in polynomial time

For a fixed positive integer $t$, deciding whether a graph given in the INDEPENDENT-SET encoding
has an independent set of $t$ vertices takes time polynomial in the size of the input. The
decision problem is `Cslib.Complexity.Karp.indSetDecOfSize t`, and polynomial time is the class
`MetaMathlibExt.ComplexityTheory.P`.

## Main statements

* `Cslib.Complexity.Karp.indSetDecOfSize_mem_P`.

## References

* [L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, *Gap-preserving reductions and
  RE-completeness of independent set games*][mancinska2025independentset]
  (arXiv:2505.05253v2: Section 1, p. 5).
-/

public section

set_option autoImplicit false

namespace Cslib.Complexity.Karp

/-- **INDEPENDENT-SET with a fixed target size is in P.** For every positive integer $t$, the
decision problem INDEPENDENT-SET with target size $t$, which accepts the encodings of the graphs
with an independent set of exactly $t$ vertices, lies in the class P: some polynomial-time
machine decides it. The polynomial may depend on $t$.

Source: [L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, *Gap-preserving reductions and
RE-completeness of independent set games* (arXiv:2505.05253v2: Section 1, p. 5, the comparison
with the classical problem after Corollary B)][mancinska2025independentset]. -/
public theorem_wanted indSetDecOfSize_mem_P :
    ∀ t : ℕ, 0 < t → indSetDecOfSize t ∈ MetaMathlibExt.ComplexityTheory.P

end Cslib.Complexity.Karp
