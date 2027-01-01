/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.ElevenPrefixes

/-!
# The last available input and the order-six leading term
-/

open MathlibExt.PartitionCongruences.Packed

example : digit firstBlock 627 = 99 ∧ digit secondBlock 627 = 44 ∧
    digit fifthBlock 5 = 1 ∧ digit sixthBlock 4 = 1 ∧ digit twistBlock 5 = 1 :=
  by decide +kernel
