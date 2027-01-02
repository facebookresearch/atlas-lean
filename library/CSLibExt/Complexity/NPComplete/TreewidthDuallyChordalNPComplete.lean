/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalHardness
import CSLibExt.Complexity.NPComplete.TreewidthDuallyChordalMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TREEWIDTH ON DUALLY CHORDAL GRAPHS is NP-complete

## References

- A. Brandstädt, V. D. Chepoi and F. F. Dragan, "The algorithmic use of hypertree structure and
  maximum neighborhood orderings", Discrete Applied Mathematics 82 (1998), 43-77,
  doi:10.1016/S0166-218X(97)00125-X (Section 9, Theorem 9.2).
- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree",
  SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024
  (NP-completeness of TREEWIDTH on all graphs, the source problem of the reduction).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal

/-- **TREEWIDTH ON DUALLY CHORDAL GRAPHS is NP-complete.** The decision problem belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem treewidthDuallyChordal_npComplete :
    Cslib.Complexity.NPComplete treewidthDuallyChordalDec :=
  Cslib.Complexity.NPComplete.mk treewidthDuallyChordal_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_treewidthDuallyChordal)

end MetaMathlibExt.Complexity.NPComplete.TreewidthDuallyChordal
