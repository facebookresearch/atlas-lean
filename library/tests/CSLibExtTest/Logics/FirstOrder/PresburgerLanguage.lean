/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PresburgerLanguage

open Cslib.Logic.PresburgerWanted

-- Addition is the only binary function symbol, and `<` the only relation symbol.
example (f : PresburgerFunctions 2) : f = .add := by
  cases f
  rfl

example (r : PresburgerRelations 2) : r = .lt := by
  cases r
  rfl

-- The language's symbols are these two families.
example : PresburgerLanguage.Functions 1 = PresburgerFunctions 1 := rfl
