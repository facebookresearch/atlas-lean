/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.FiniteStateConjugacy.ProbeBlocks

open Cslib.FiniteStateConjugacy

-- The final block is read even without a trailing delimiter.
example : reset (List.map Bool.not) [some true, none, none, some false] =
    [some false, none, none, some true] := rfl

-- A matching suffix cannot undo a mismatch before a delimiter.
example : pulse (fun _ : Unit => id) [some true, none, some false]
    [some false, none, some false] (Finsupp.single () 1) = 0 := by
  simp [pulse_single]

-- Delimiters on only one of the two tracks also give a failed comparison.
example : pulse (fun _ : Unit => id) [none, some false]
    [some false, none] (Finsupp.single () 1) = 0 := by
  simp [pulse_single]
