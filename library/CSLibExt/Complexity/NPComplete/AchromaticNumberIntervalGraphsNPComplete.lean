/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsHardness
import CSLibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphsMemNP

/-!
# ACHROMATIC NUMBER OF INTERVAL GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs

/-- **ACHROMATIC NUMBER OF INTERVAL GRAPHS is NP-complete.** The input specifies an interval
graph and a positive lower bound on the number of colors in a complete proper coloring. The
decision problem on bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER. H. L.
Bodlaender, "Achromatic number is NP-complete for cographs and interval graphs", *Information
Processing Letters* 31 (1989), 135-138, doi:10.1016/0020-0190(89)90221-4. -/
public theorem achromaticNumberIntervalGraphs_npComplete :
    Cslib.Complexity.NPComplete achromaticNumberIntervalGraphsDec :=
  Cslib.Complexity.NPComplete.mk achromaticNumberIntervalGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_achromaticNumberIntervalGraphs)

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberIntervalGraphs
