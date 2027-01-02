/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimesDefs
import CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
import CSLibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Total tardiness with release times is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes

/-- The decision problem of bounding total tardiness on one machine with individual release
times belongs to NP. Every decision problem in NP reduces to it by a polynomial-time many-one
reduction.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS5] SEQUENCING TO MINIMIZE WEIGHTED TARDINESS,
p. 237, comment.
J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X,
Theorems 4(a) and 1(j) (`n|1|rⱼ ≥ 0, wⱼ = 1|∑ wⱼCⱼ` reduces to `n|1|rⱼ ≥ 0, wⱼ = 1|∑ wⱼTⱼ`). -/
public theorem totalTardinessWithReleaseTimes_npComplete :
    Cslib.Complexity.NPComplete totalTardinessWithReleaseTimesDec :=
  Cslib.Complexity.NPComplete.mk totalTardinessWithReleaseTimes_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_totalTardinessWithReleaseTimes)

end MetaMathlibExt.Complexity.NPComplete.TotalTardinessWithReleaseTimes
