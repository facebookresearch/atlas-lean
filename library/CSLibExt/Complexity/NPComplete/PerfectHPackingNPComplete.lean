/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.PerfectHPackingDefs
import CSLibExt.Complexity.NPComplete.PerfectHPackingMemNP
import CSLibExt.Complexity.NPComplete.PerfectHPackingHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PERFECT H-PACKING is NP-complete

This module proves `perfectHPacking_npComplete`: for every valid pattern `H = (m, hs)`,
PERFECT H-PACKING is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

/-- **PERFECT H-PACKING is NP-complete.** For every valid pattern $H = (m, hs)$, the decision
problem PERFECT H-PACKING belongs to NP, and every decision problem $L$ in NP has a
polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/strings-and-puzzles/`
`tiling-solitaire-and-other-combinatorial-puzzles/`
`tilings-packings-and-puzzles/tiling-and-packing/perfect-hpacking-np-complete.md`,
which credits [D. G. Kirkpatrick and P. Hell, *On the completeness of a generalized matching
problem*][kirkpatrickHell1978] (not read; unverified) and [M. R. Garey and D. S. Johnson,
*Computers and Intractability: A Guide to the Theory of NP-Completeness* (comment to problem
[GT12] PARTITION INTO ISOMORPHIC SUBGRAPHS)][garey1979computers] (not read; unverified). -/
public theorem perfectHPacking_npComplete (m : ℕ) (hs : List (ℕ × ℕ))
    (hH : ValidPattern m hs) :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete (perfectHPackingDec m hs) :=
  ⟨perfectHPacking_mem_NP m hs hH,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_perfectHPacking m hs hH)⟩

end MetaMathlibExt.Complexity.NPComplete.PerfectHPacking
