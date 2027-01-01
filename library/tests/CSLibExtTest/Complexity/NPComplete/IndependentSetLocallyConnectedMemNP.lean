/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedMemNP

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected

example : independentSetLocallyConnectedDec ∈ Cslib.Complexity.NP :=
  independentSetLocallyConnected_mem_NP

end MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected
