/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.MatrixCoverDefs
import CSLibExt.Complexity.NPComplete.MatrixCoverHardness
import CSLibExt.Complexity.NPComplete.MatrixCoverMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MATRIX COVER is NP-complete

This module proves `matrixCover_npComplete`: MATRIX COVER is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixCover

/-- **MATRIX COVER is NP-complete.** The decision problem MATRIX COVER (with `≤ K`) belongs to NP,
and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

It follows from `MetaMathlibExt.Complexity.NPComplete.MatrixCover.matrixCover_mem_NP`
and `MetaMathlibExt.Complexity.NPComplete.MatrixCover.satDec_polyManyOneRed_matrixCover`:
`Cslib.Complexity.NPHard.of_polyManyOneRed` carries the NP-hardness of SAT from
`Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete` along the reduction.

Following the repository page, the comparison `≤ K` of `matrixCoverDec` departs from the `≥ K`
that Garey and Johnson's entry prints: the `≤ K` question is the one the entry's cited MAX CUT
transformation proves NP-hard (p. 282, [MS13]) (not read; unverified).

Source: derived here from the repository page `matrix-cover-np-complete.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/`
(subfolder `matrix-cover/`), which credits
[M. R. Garey and D. S. Johnson, *Computers and Intractability* (p. 282, [MS13])][garey1979computers]
(not read; unverified). -/
public theorem matrixCover_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete matrixCoverDec :=
  ⟨matrixCover_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_matrixCover⟩

end MetaMathlibExt.Complexity.NPComplete.MatrixCover
