/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DistanceDChromaticNumber
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DistanceDChromaticNumberHardness

/-!
# DISTANCE-d CHROMATIC NUMBER is NP-complete for every fixed d ≥ 2
-/

namespace MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber

/-- **DISTANCE-d CHROMATIC NUMBER is NP-complete for every fixed d ≥ 2.** For each fixed natural
number `d ≥ 2`, vertices at distance from one through `d` must have distinct colors. The input
color bound `K` satisfies `1 ≤ K ≤ n` for `n` vertices. The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms
3(2) (1982), 182-195, doi:10.1016/0196-6774(82)90018-9, problem DISTANCE-d CHROMATIC NUMBER. S.
T. McCormick, "Optimal approximation of sparse Hessians and its equivalence to a graph coloring
problem", Mathematical Programming 26(2) (1983), 153-171, doi:10.1007/BF02592052. M. R. Garey
and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W.
H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the case $d = 1$). -/
public theorem distanceDChromaticNumber_npComplete (d : ℕ) (hd : 2 ≤ d) :
    Cslib.Complexity.NPComplete (distanceDChromaticNumberDec d) :=
  Cslib.Complexity.NPComplete.mk (distanceDChromaticNumber_mem_NP d hd)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_distanceDChromaticNumber d hd))

end MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber
