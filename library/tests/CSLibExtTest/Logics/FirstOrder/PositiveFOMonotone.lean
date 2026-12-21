/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.PositiveFOMonotone

open Cslib.Logic.PositiveFO Cslib.Logic.FOPlusMonotoneWanted

-- The language requiring a position at least as large as a fixed letter is FO-definable.
example {A : Type*} [PartialOrder A] [Finite A] (a : A) :
    IsFODefinable (FOPlus.languageOf (.ex (.up a 0))) :=
  (foPlus_definable_monotone _ ⟨_, rfl⟩).2
