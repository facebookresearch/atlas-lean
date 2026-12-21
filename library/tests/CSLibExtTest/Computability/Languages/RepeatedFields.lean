/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.RepeatedFields

/-! # Empty, nonadjacent and distinct fields -/

open Cslib.Language

-- A delimiter by itself gives two empty fields; no letters and no delimiter give just one.
example : [none] ∈ repeatedFields Bool := by
  change ¬ (scanDelimitedFields [] [none] : List (List Bool)).Nodup
  decide
example : [] ∉ repeatedFields Bool := by
  change ¬¬ (scanDelimitedFields [] [] : List (List Bool)).Nodup
  decide

-- The first and third fields coincide, but the middle one does not.
example : [some true, none, some false, some true, none, some true] ∈ repeatedFields Bool := by
  change ¬ (scanDelimitedFields [] _).Nodup
  decide

-- One field being a proper prefix of the other is insufficient.
example : [some true, none, some true, some false] ∉ repeatedFields Bool := by
  change ¬¬ (scanDelimitedFields [] _).Nodup
  decide

example : scanDelimitedFields [] [some false, none, none, some true, none] =
    [[false], [], [true], []] := rfl

example : ¬ (repeatedFields Unit).IsRegular := not_isRegular_repeatedFields

#print axioms Cslib.Language.card_le_of_recognizes_repeatedFields
#print axioms Cslib.Language.not_isRegular_repeatedFields
