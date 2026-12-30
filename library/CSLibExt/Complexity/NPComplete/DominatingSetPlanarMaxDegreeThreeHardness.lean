/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitSplit
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to DOMINATING SET on planar graphs of maximum degree three

Compose the reduction to dense SAT with the split partial grid construction.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThree

open MetaMathlibExt.BitstringEncoding Cslib.Complexity
open DominatingSetPartialGrid.PortSplit

/-- **SAT reduces to DOMINATING SET on planar graphs of maximum degree 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT2], comment; Zverovich and
Zverovich (1995). -/
public theorem satDec_polyManyOneRed_dominatingSetPlanarMaxDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetPlanarMaxDegreeThreeDec := by
  classical
  refine (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, poly_output, fun w => ?_⟩
  obtain ⟨hw, hp, hk, hs⟩ := output_spec w
  have wf : WellFormed (output w) :=
    ⟨hw, hp, hk, planar (source_layout w), subcubic (source_layout w)⟩
  rw [Bool.eq_iff_iff]
  simp only [DenseSAT.denseSatDec, dominatingSetPlanarMaxDegreeThreeDec, bitDecode_bitEncode]
  rw [decide_eq_true_eq, decide_eq_true_eq, and_iff_right wf]
  exact hs.symm

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThree
