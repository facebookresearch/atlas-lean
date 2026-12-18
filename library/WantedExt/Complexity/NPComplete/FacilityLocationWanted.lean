/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FACILITY LOCATION is NP-complete

Source:
G. Cornuéjols, G. L. Nemhauser, and L. A. Wolsey, "The uncapacitated facility location
problem", in P. B. Mirchandani and R. L. Francis, eds., Discrete Location Theory, Wiley, 1990,
119-171.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FacilityLocationDefs
public import CSLibExt.Complexity.NPComplete.FacilityLocationMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FacilityLocation

/-!
# FACILITY LOCATION is NP-complete

Facilities with opening costs and clients with assignment costs to each facility, and a budget
`B`. The question is whether facilities can be opened and every client assigned to an open
facility with total cost (opening plus assignment) at most `B`. Costs are natural numbers (a
finite rationally-encoded decision version).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module states the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). `facilityLocation_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.FacilityLocationMemNP`.
-/

/-- **SAT reduces to FACILITY LOCATION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: G. Cornuéjols, G. L. Nemhauser, and L. A. Wolsey, "The
uncapacitated facility location problem", in P. B. Mirchandani and R. L. Francis, eds., Discrete
Location Theory, Wiley, 1990, 119-171. -/
public theorem_wanted satDec_polyManyOneRed_facilityLocation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec facilityLocationDec

end MetaMathlibExt.Complexity.NPComplete.FacilityLocation
