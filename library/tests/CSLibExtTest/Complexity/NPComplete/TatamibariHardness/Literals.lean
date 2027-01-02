/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Literals

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

example : Nonempty ((pin true true).Fill [none, some true, none] [none, none, none]) :=
  (pin_realizes true true).complete _ _ ⟨rfl, rfl⟩

example : Nonempty ((eitherRow false).Fill [none, none, none, some false, none]
    [none, some true, none, none, none]) :=
  (either_realizes false).complete _ _ ⟨true, false, Or.inl rfl, rfl, rfl⟩

example : Nonempty (negativeRow.Fill [none, some true, none, none, none, some true, none]
    [none, none, none, some false, none, none, none]) :=
  negative_realizes.complete _ _ ⟨true, false, true, Or.inr (Or.inl rfl), rfl, rfl⟩

example : negativeRow.width = 7 ∧ (eitherRow true).width = 5 ∧ (pin false false).width = 3 :=
  ⟨rfl, rfl, rfl⟩
