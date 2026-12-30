/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesHardness
import CSLibExt.Complexity.NPComplete.HospitalsResidentsWithCouplesMemNP

/-!
# HOSPITALS/RESIDENTS WITH COUPLES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples

/-- HOSPITALS/RESIDENTS WITH COUPLES is NP-complete for MM-stability.

Source: E. Ronn, "NP-complete stable matching problems", Journal of Algorithms 11 (1990),
285-304, doi:10.1016/0196-6774(90)90007-2. E. J. McDermid and D. F. Manlove, "Keeping partners
together: algorithmic results for the hospitals/residents problem with couples", Journal of
Combinatorial Optimization 19 (2010), 279-303, doi:10.1007/s10878-009-9257-2. P. Biró, D. F.
Manlove, and I. McBride, "The Hospitals / Residents problem with Couples: complexity and integer
programming models", Experimental Algorithms (SEA 2014), Lecture Notes in Computer Science 8504,
10-21, doi:10.1007/978-3-319-07959-2_2; extended version arXiv:1308.4534, Section 1.1.1 and
Definition 1 (MM-stability), Section 1.2, Theorem 1. -/
public theorem hospitalsResidentsWithCouples_npComplete :
    Cslib.Complexity.NPComplete hospitalsResidentsWithCouplesDec :=
  Cslib.Complexity.NPComplete.mk hospitalsResidentsWithCouples_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_hospitalsResidentsWithCouples)

end MetaMathlibExt.Complexity.NPComplete.HospitalsResidentsWithCouples
