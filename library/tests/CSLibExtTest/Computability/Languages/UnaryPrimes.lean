/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.UnaryPrimes

open Cslib.Decidability (unaryLang)

example : List.replicate 5 () ∈ unaryLang {m | Nat.Prime m} := by
  change Nat.Prime 5
  decide
example : List.replicate 4 () ∉ unaryLang {m | Nat.Prime m} := by
  change ¬ Nat.Prime 4
  decide
example : ([] : List Unit) ∉ unaryLang {m | Nat.Prime m} := by
  change ¬ Nat.Prime 0
  decide
example : ¬ (unaryLang {m | Nat.Prime m}).IsRegular := Cslib.Language.not_isRegular_unaryPrimes
