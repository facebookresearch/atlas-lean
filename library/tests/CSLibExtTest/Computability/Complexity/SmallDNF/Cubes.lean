/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SmallDNF.Cubes

open Cslib.Complexity.Classes.SmallDNF Finset

example (x : Fin 0 → Bool) : #(cube ∅ x) = 1 := by simp [card_cube]

example (x : Fin 3 → Bool) : #(cube {0, 2} x) = 4 := by
  rw [card_cube]
  decide

example (x : Fin 3 → Bool) : Cover (fun y => y 1) (cube {0, 2} x) 1 :=
  cover_constant fun _ hy => mem_cube.mp hy 1 (by decide)
