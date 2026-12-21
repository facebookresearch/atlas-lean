/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinBisectionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Complexity.NPComplete.MinBisection.Internal.Reduction

/-!
# SAT reduces to MINIMUM BISECTION

Proves `satDec_polyManyOneRed_minBisection` by composing `satDec_polyManyOneRed_cliqueDec`
with a polynomial-time many-one reduction from CLIQUE to MINIMUM BISECTION. Derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinBisection

/-- **SAT reduces to MINIMUM BISECTION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), MINIMUM BISECTION (not read; unverified). -/
public theorem satDec_polyManyOneRed_minBisection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minBisectionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
    Cslib.Complexity.MinBisection.Internal.Reduction.cliqueDec_polyManyOneRed_minBisection

end MetaMathlibExt.Complexity.NPComplete.MinBisection
