/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.DepartureQueueEulerWordRepairGeodesics
public meta import MathlibExt.Combinatorics.Words.DepartureQueueEulerWordRepairGeodesics

import Mathlib.Tactic
open DeparturePaths

example : inversions [3,1,2,0] = 5 := by decide

private def play : ℕ → Fin 3 → (Fin 3 → List (Fin 3)) → Option (List (Fin 3))
  | 0,i,u => if ∀ j, u j = [] then some [i] else none
  | n+1,i,u => match u i with
    | [] => none
    | a::l => (play n a (Function.update u i l)).map (i :: ·)

private def table (r : List (Fin 3)) : Fin 3 → List (Fin 3) := ![r,[0],[1]]
example : play 5 0 (table [1,0,2]) = some [0,1,0,0,2,1] ∧
    play 5 0 (table [2,0,1]) = some [0,2,1,0,0,1] ∧ play 5 0 (table [1,2,0]) = none := by
  decide +kernel
