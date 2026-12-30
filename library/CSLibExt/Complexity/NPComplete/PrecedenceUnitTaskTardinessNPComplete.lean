/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessDefs
import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessHardness
import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessPrecedenceUnitTaskTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Total tardiness for unit tasks with precedence constraints is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness

/-- The decision problem of bounding total tardiness on one machine for unit tasks subject to
precedence constraints belongs to NP. Every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS5] SEQUENCING TO MINIMIZE WEIGHTED TARDINESS
(comment: if precedence constraints are added, the problem is NP-complete even with equal
lengths and equal weights, credited to Lenstra and Rinnooy Kan 1978).
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity of scheduling under precedence constraints",
Operations Research 26 (1978), 22-35, doi:10.1287/opre.26.1.22 (`1|prec, pⱼ = 1|∑ Tⱼ`). -/
public theorem precedenceUnitTaskTardiness_npComplete :
    Cslib.Complexity.NPComplete precedenceUnitTaskTardinessDec :=
  Cslib.Complexity.NPComplete.mk precedenceUnitTaskTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_precedenceUnitTaskTardiness)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness
