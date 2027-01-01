/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxCutSplitGraphsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutPerfectSatDecPolyManyOneRedSimpleMaxCutPerfect

/-!
# Reducing SAT to MAX CUT on split graphs

Given a split graph and a positive integer `K`, the question is whether a partition of the
vertices cuts at least `K` edges. This partition need not be the clique and independent set
that witness the split graph condition.

Source:
H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Nordic Journal of
Computing 7(1) (2000), 14-31 (conference version: STACS 94, LNCS 775 (1994), 769-780,
doi:10.1007/3-540-57785-8_189).

The reduction in `SimpleMaxCutPerfectSatDecPolyManyOneRedSimpleMaxCutPerfect` produces split
graphs even on malformed SAT inputs. We convert its clique to a finite set, keeping the edge
list, the threshold and the cut question unchanged.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutSplitGraphs

open MetaMathlibExt.BitstringEncoding

/-- **SAT reduces to MAX CUT on split graphs.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Bodlaender and Jansen (2000). -/
public theorem satDec_polyManyOneRed_maxCutSplitGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxCutSplitGraphsDec := by
  classical
  apply SimpleMaxCutPerfect.satDec_polyManyOneRed_of_agree_on_split
  intro i hw hs
  obtain ⟨C, hc, hi⟩ := (SimpleGraph.splittance_eq_zero_iff _).mp hs
  have hw' : WellFormed i :=
    ⟨hw.1, ⟨C.toFinset, by simpa only [Set.coe_toFinset] using hc,
      by simpa only [Finset.coe_compl, Set.coe_toFinset] using hi⟩, hw.2.2⟩
  simp only [SimpleMaxCutPerfect.simpleMaxCutPerfectDec, maxCutSplitGraphsDec,
    bitDecode_bitEncode, hw, hw', true_and, MaxCutSplitGraphsFeasible]

end MetaMathlibExt.Complexity.NPComplete.MaxCutSplitGraphs
