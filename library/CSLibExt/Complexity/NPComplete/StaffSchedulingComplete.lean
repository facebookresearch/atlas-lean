/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StaffSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.StaffScheduling
import CSLibExt.Complexity.NPComplete.StaffSchedulingSatDecPolyManyOneRedStaffScheduling
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# STAFF SCHEDULING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.StaffScheduling

/-- **STAFF SCHEDULING is NP-complete.** The decision problem over bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS20] STAFF SCHEDULING (reference: [Garey and
Johnson, ----], unpublished; transformation from X3C), p. 243.

Source: J. J. Bartholdi, J. B. Orlin and H. D. Ratliff, "Cyclic scheduling via integer programs
with circular ones", Operations Research 28 (1980), 1074-1085, doi:10.1287/opre.28.5.1074 (the
polynomial case of the comment). -/
public theorem staffScheduling_npComplete : Cslib.Complexity.NPComplete staffSchedulingDec :=
  Cslib.Complexity.NPComplete.mk staffScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_staffScheduling)

end MetaMathlibExt.Complexity.NPComplete.StaffScheduling
