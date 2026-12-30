/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness
import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning

/-- **MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING is NP-complete.** The decision problem MINIMUM
EDGE LENGTH RECTANGULAR PARTITIONING belongs to NP, and every decision problem in NP reduces to it
by a polynomial-time many-one reduction.

An instance gives a rectilinear figure, which may have holes, as the list of its unit cells with
natural-number coordinates, no two of which meet only at a corner, and a bound `k`. The question is
whether the figure has a partition into rectangles made of whole cells whose edges, the segments
inside the figure between different rectangles, have total length at most `k`. Numbers are written
in binary, and bitstrings that decode to no well-formed instance are no-instances.

Source: A. Lingas, R. Y. Pinter, R. L. Rivest and A. Shamir, "Minimum edge length partitioning of
rectilinear polygons", Proceedings of the 20th Annual Allerton Conference on Communication, Control,
and Computing (1982), 53-63, Theorem 3. -/
public theorem minimumEdgeLengthRectangularPartitioning_npComplete :
    Cslib.Complexity.NPComplete minimumEdgeLengthRectangularPartitioningDec :=
  Cslib.Complexity.NPComplete.mk minimumEdgeLengthRectangularPartitioning_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumEdgeLengthRectangularPartitioning)

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning
