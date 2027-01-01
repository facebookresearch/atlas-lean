/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Emit

/-!
# Hardness of minimum edge length rectangular partitioning

A dense clause runs along two parallel rails, with a pair of strands carrying each variable.
A slot can consume the two rails together precisely at a true literal. The rails must be
spent by the end of each row. `Grid.formula_iff` establishes this at the level of panels.

On the skew grid, optimal partitions of the two core shapes implement the local rules.
Counting retained adjacencies at both endpoints forces all the local bounds to be tight.
Finally, dilation and sampling preserve feasibility while removing corner contacts.
`Reduction.emit_correct` and `Reduction.emit_poly` handle the canonical bitstring output.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning

/-- **SAT reduces to MINIMUM EDGE LENGTH RECTANGULAR PARTITIONING.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lingas, Pinter, Rivest and Shamir (1982), Theorem 3. -/
public theorem satDec_polyManyOneRed_minimumEdgeLengthRectangularPartitioning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumEdgeLengthRectangularPartitioningDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨Reduction.emit, Reduction.emit_poly, Reduction.emit_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning
