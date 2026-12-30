/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Cell

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Cell

example : east false false true true = true := rfl
example : east false true false false = false := rfl
example : (1, 308) ∈ edges false true true false := by decide +kernel
example : (200, 309) ∉ edges true true false false := by decide +kernel
