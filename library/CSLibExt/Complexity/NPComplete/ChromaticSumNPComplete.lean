/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChromaticSumDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChromaticSumHardness
import CSLibExt.Complexity.NPComplete.ChromaticSumMemNP

/-!
# CHROMATIC SUM is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticSum

/-- **CHROMATIC SUM is NP-complete.** The question is whether a proper coloring by positive
integers has sum at most the given positive bound. The decision problem on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: E. Kubicka and A. J. Schwenk, "An introduction to chromatic sums", Proceedings of the
17th ACM Annual Computer Science Conference (1989), 39-45, doi:10.1145/75427.75430. D. Marx, "A
short proof of the NP-completeness of minimum sum interval coloring", Operations Research
Letters 33(4) (2005), 382-384, doi:10.1016/j.orl.2004.07.006. -/
public theorem chromaticSum_npComplete :
    Cslib.Complexity.NPComplete chromaticSumDec :=
  Cslib.Complexity.NPComplete.mk chromaticSum_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chromaticSum)

end MetaMathlibExt.Complexity.NPComplete.ChromaticSum
