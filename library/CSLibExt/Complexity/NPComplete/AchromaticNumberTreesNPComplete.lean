/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AchromaticNumberTreesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.AchromaticNumberTreesHardness
import CSLibExt.Complexity.NPComplete.AchromaticNumberTreesMemNP

/-!
# ACHROMATIC NUMBER OF TREES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees

/-- **ACHROMATIC NUMBER OF TREES is NP-complete.** The input specifies a tree and a positive
lower bound on the number of colors in a complete proper coloring. The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER. N. Cairnie
and K. Edwards, "Some results on the achromatic number", *Journal of Graph Theory* 26 (1997),
129-136, doi:10.1002/(SICI)1097-0118(199711)26:3<129::AID-JGT3>3.0.CO;2-T. -/
public theorem achromaticNumberTrees_npComplete :
    Cslib.Complexity.NPComplete achromaticNumberTreesDec :=
  Cslib.Complexity.NPComplete.mk achromaticNumberTrees_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_achromaticNumberTrees)

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees
