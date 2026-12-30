/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessHardness
import CSLibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Total tardiness on two machines with one server and unit processing times is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness

/-- The decision problem of bounding total tardiness on two machines with a shared setup server
and unit processing times belongs to NP. Every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source:
N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common
server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1.
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel machine problems with a single server" (`P2;S1|p_i=1|ΣT_i`, minimal NP-hard in
the ordinary sense).
J. Du and J. Y.-T. Leung, "Minimizing total tardiness on one machine is NP-hard", Mathematics of
Operations Research 15 (1990), 483-495, doi:10.1287/moor.15.3.483 (the single-machine problem). -/
public theorem twoMachineSingleServerUnitTotalTardiness_npComplete :
    Cslib.Complexity.NPComplete twoMachineSingleServerUnitTotalTardinessDec :=
  Cslib.Complexity.NPComplete.mk twoMachineSingleServerUnitTotalTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoMachineSingleServerUnitTotalTardiness)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineSingleServerUnitTotalTardiness
