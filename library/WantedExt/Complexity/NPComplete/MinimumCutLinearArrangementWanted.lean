/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementMemNP

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement

/-- **SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT44] (Gavril 1977); Monien and
Sudborough (1988). -/
public theorem_wanted satDec_polyManyOneRed_minimumCutLinearArrangement :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCutLinearArrangementDec

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
