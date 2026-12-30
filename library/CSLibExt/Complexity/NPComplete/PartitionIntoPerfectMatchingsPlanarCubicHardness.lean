/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Color
import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Drawing
import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicHardness.Emit
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# SAT reduces to partition into perfect matchings on planar cubic graphs

Pass through dense SAT, pad the masks, and build a layout from signed triples.
The layout has a straight-line drawing for every input. With at most two parts,
the matching condition on the graph is equivalent to satisfaction of the table.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
  (PartitionIntoPerfectMatchingsInstance Graph PartitionIntoPerfectMatchingsFeasible)

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.PadDense Machine

/-- **SAT reduces to PARTITION INTO PERFECT MATCHINGS for planar cubic graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT16], comment; Schaefer (1978);
Demaine, Karntikoon and Pitimanaaree (2025). -/
public theorem satDec_polyManyOneRed_partitionIntoPerfectMatchingsPlanarCubic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoPerfectMatchingsPlanarCubicDec := by
  have dense := satDec_polyManyOneRed_sat3Dec.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard sat3Dec sat3Dec_npComplete.1)
  refine dense.trans ⟨_, emitTime isPolyTime_padDense, fun w => ?_⟩
  have hp := positive (padDense w)
  have hw := Triples.wired hp
  have ok : WellFormed (parse (padDense w)).layout.instanceOf :=
    ⟨Layout.simple hw, Drawing.planar hp, Layout.cubic hw⟩
  apply Bool.eq_iff_iff.mpr
  simp only [denseSatDec, decide_eq_true_eq, partitionIntoPerfectMatchingsPlanarCubicDec,
    bitDecode_bitEncode, ok, true_and, Triples.feasible hp, accepts_pad]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
