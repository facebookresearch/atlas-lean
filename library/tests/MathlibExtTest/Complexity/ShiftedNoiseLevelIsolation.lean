/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShiftedNoiseLevelIsolation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) (f : BoolCube n → ℝ)
    (k : ℕ) (hk : k≤n) (js : List ℕ) (S : Finset (Fin n))
    (nz : boolFourierCoeff n f S≠0) (miss : S.card∉js) :
    js.foldr (fun j (g : BoolCube n → ℝ) x => boolNoiseOp r g x-r^j*g x) f≠0 := by
  intro killed; exact miss (((shifted_noise_level_isolation r hr f k hk).2.1 js).mp killed S nz)
