/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.FourSiteUnphasedPairQueryDamagePrice
public meta import CSLibExt.Complexity.BooleanFunctions.FourSiteUnphasedPairQueryDamagePrice

import Mathlib.Tactic
open UnphasedPair

example : ∀ i : Fin 4, unary {0,2} {1,3} i = unary {0,3} {1,2} i := by decide
example : joint ({0,2} : Finset (Fin 4)) {1,3} 0 2 ≠ joint {0,3} {1,2} 0 2 := by decide
