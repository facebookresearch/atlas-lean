/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# ACHROMATIC NUMBER belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), ACHROMATIC NUMBER; M.
Farber et al., "The achromatic number of graphs" (1986).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs
public import CSLibExt.Computability.Complexity.Defs

/-!
# NP membership of ACHROMATIC NUMBER

This module states membership in `Cslib.Complexity.NP`. The reduction from SAT is in
`CSLibExt.Complexity.NPComplete.AchromaticNumberHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumber

/-- **ACHROMATIC NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted achromaticNumber_mem_NP :
    achromaticNumberDec ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
