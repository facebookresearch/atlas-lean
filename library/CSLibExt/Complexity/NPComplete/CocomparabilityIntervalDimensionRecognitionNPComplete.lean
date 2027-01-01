/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognitionHardness
import CSLibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognitionCocomparabilityIntervalDimensionRecognitionMemNP

/-!
# COCOMPARABILITY INTERVAL DIMENSION RECOGNITION is NP-complete for fixed `d ≥ 3`
-/

namespace MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition

/-- **For every fixed natural number `d ≥ 3`, recognition of co-comparability graphs of posets of
interval dimension at most `d` is NP-complete.**

Source: M. Yannakakis, "The complexity of the partial order dimension problem", SIAM Journal on
Algebraic and Discrete Methods 3(3) (1982), 351-358, doi:10.1137/0603036. M. Habib, D. Kelly and
R. H. Möhring, "Interval dimension is a comparability invariant", Discrete Mathematics 88 (1991),
211-229, doi:10.1016/0012-365X(91)90010-Y. H. L. Bodlaender, T. Kloks, D. Kratsch and H. Müller,
"Treewidth and minimum fill-in on d-trapezoid graphs", Journal of Graph Algorithms and
Applications 2(5) (1998), 1-23, doi:10.7155/jgaa.00008 (Theorem 14 and the remarks after it).
ISGCI, class "co-comparability graphs of posets of interval dimension d" (gc_905), problem
Recognition. -/
public theorem cocomparabilityIntervalDimensionRecognition_npComplete (d : ℕ) (hd : 3 ≤ d) :
    Cslib.Complexity.NPComplete (cocomparabilityIntervalDimensionRecognitionDec d) :=
  Cslib.Complexity.NPComplete.mk (cocomparabilityIntervalDimensionRecognition_mem_NP d hd)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_cocomparabilityIntervalDimensionRecognition d hd))

end MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition
