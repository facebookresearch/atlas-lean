/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.CliqueIndicatorTests
import Mathlib.Tactic.NormNum

open Cslib.Circuit.CliqueTests Finset

-- A singleton accepts even when the planted clique has an empty seed.
example : plantProb 0 ({2} : Finset (Fin 5)) = 1 := by rw [plantProb_eq (by decide)]; simp
example : colourProb 1 (∅ : Finset (Fin 5)) = 1 := by rw [colourProb_eq (by decide)]; simp

-- A fixed pair in seven vertices is contained in five of the 35 three-element seeds.
example : plantProb 3 ({2, 5} : Finset (Fin 7)) = 1 / 7 := by
  rw [plantProb_eq (by decide), show ({2, 5} : Finset (Fin 7)).card = 2 by decide]
  norm_num [Nat.choose]

-- A pair requires distinct colours; with three colours this occurs for six of nine draws.
example : colourProb 3 ({1, 4} : Finset (Fin 7)) = 2 / 3 := by
  rw [colourProb_eq (by decide), show ({1, 4} : Finset (Fin 7)).card = 2 by decide]
  norm_num [Nat.descFactorial]
