/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.ShiftMarker

/-! # Tests for binary recoding of a shift marker -/

open ShiftMarker

/-- An empty word contributes no bits. -/
example : recode ([] : List (Option (Fin 2))) = [] := rfl

/-- The two letters have codes 101 and 111, and the marker has code 000. -/
example : recode [some (0 : Fin 2), none, some 1] =
    [true, false, true, false, false, false, true, true, true] := rfl

/-- Both runs have six zeros when two markers flank the same two-letter word in turn. -/
example : (recode [some (0 : Fin 2), some 1, none, none]).rtakeWhile (!·) =
      List.replicate 6 false ∧
    (recode [none, none, some (0 : Fin 2), some 1]).takeWhile (!·) = List.replicate 6 false :=
  zero_runs [0, 1] (by decide) 2

/-- Without a marker neither end contributes a zero, even for the one-letter alphabet. -/
example : (recode [some (0 : Fin 1)]).rtakeWhile (!·) = [] ∧
    (recode [some (0 : Fin 1)]).takeWhile (!·) = [] :=
  zero_runs [0] (by decide) 0
