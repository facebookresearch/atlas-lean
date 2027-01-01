/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FixedKColorabilityDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Complexity.NPComplete.FixedKColorabilityHardness

/-!
# GRAPH `k`-COLORABILITY is NP-complete for every fixed `k ≥ 4`
-/

namespace MetaMathlibExt.Complexity.NPComplete.FixedKColorability

/-- **GRAPH `k`-COLORABILITY is NP-complete for every fixed `k ≥ 4`.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER). M.
R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems",
Theoretical Computer Science 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1. R. M. Karp,
"Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum
Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9. -/
public theorem fixedKColorability_npComplete (k : ℕ) (hk : 4 ≤ k) :
    Cslib.Complexity.NPComplete (fixedKColorabilityDec k) :=
  Cslib.Complexity.NPComplete.mk (fixedKColorability_mem_NP k hk)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.Karp.col3Dec_npComplete.2
      (col3Dec_polyManyOneRed_fixedKColorability k hk))

end MetaMathlibExt.Complexity.NPComplete.FixedKColorability
