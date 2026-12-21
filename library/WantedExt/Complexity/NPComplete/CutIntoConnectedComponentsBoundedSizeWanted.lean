/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeDefs

/-!
# NP-hardness of CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE

The instance and decision problem are defined in
`CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeDefs`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

/-- **SAT reduces to CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1982), problem [6] (Frieze); Dyer and Frieze
(1985), Theorem 2.2. -/
public theorem_wanted satDec_polyManyOneRed_cutIntoConnectedComponentsBoundedSize :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cutIntoConnectedComponentsBoundedSizeDec

end MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize
