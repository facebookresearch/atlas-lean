/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletionHardness

open MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitWeightedCompletion

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec o2UnitChainsNoWaitWeightedCompletionDec :=
  satDec_polyManyOneRed_o2UnitChainsNoWaitWeightedCompletion
