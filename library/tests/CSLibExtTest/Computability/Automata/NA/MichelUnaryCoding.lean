/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.NA.MichelUnaryCoding

open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.NA.Buchi
open Michel ωSequence ωAcceptor

example : code (n := 1) none = [none] := rfl

example : ([some 0, some 1, none] : List (Option (Fin 2))).flatMap code =
    [some false, some true, some false, some false, some true, none] := rfl

example : encodeWord (permutationWord (Equiv.refl (Fin 1))) =
    (const [some false, some true, none]).flatten := by
  unfold permutationWord
  rw [encodeWord_repeat (by simp [permutationBlock])]
  rfl

-- The endpoints of the repeated two-letter loop are nonaccepting.
example : (const [some (0 : Fin 1), some 0]).flatten ∈ language (automaton 1) := by
  apply lasso_of_loop_visit (s := .hold 0) (q := .hold 0) (z := .hub)
    (u := []) (a := [some 0]) (b := [some 0])
  · simp [automaton]
  · rfl
  · exact LTS.MTr.refl
  · rw [LTS.MTr.singleton_iff]
    rfl
  · rw [LTS.MTr.singleton_iff]
    rfl
  · decide
