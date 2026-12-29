/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

-- Transfer hardness for arbitrary NP languages through binary SAT.
example : NPHard twoProcessorNoWaitJobShopTotalCompletionTimeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_twoProcessorNoWaitJobShopTotalCompletionTime

end CSLibExtTest.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
