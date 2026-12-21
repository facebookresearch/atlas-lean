/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.IndependentBlockStretch

open Cslib.Circuits Cslib.Circuits.IndependentBlocks Finset
open scoped BigOperators

-- For one-bit halves, predict the last bit by AND of the first data bit and second data bit.
private def both {n : ℕ} (i j : Fin n) : Circuit Boolean.signature n 1 :=
  ⟨.gate .empty ⟨.and, ![Wire.input i, Wire.input j]⟩, fun _ ↦ .gate 0⟩

private def score (x y : Fin 1 → Bool) : ℚ :=
  if (both (0 : Fin 3) 2).eval Boolean.interpretation (Fin.append (Fin.snoc x (x 0)) y) 0 = y 0
    then 1 else 0

#guard score (fun _ ↦ false) (fun _ ↦ true) = 0
#guard score (fun _ ↦ true) (fun _ ↦ true) = 1
#guard (𝔼 x : Fin 1 → Bool, 𝔼 y : Fin 1 → Bool, score x y) = 3 / 4
#guard (𝔼 y : Fin 1 → Bool, score (fun _ ↦ false) y) = 1 / 2
#guard (𝔼 y : Fin 1 → Bool, score (fun _ ↦ true) y) = 1

-- The actual circuit obtained by fixing the labelled prefix has one original and two extra gates.
example : ∃ D : Circuit Boolean.signature 1 1, D.size = 3 ∧
    (𝔼 x : Fin 1 → Bool, 𝔼 y : Fin 1 → Bool, score x y) ≤
      𝔼 y : Fin 1 → Bool, if D.eval Boolean.interpretation y 0 = y 0 then (1 : ℚ) else 0 := by
  obtain ⟨_, D, size, _, h⟩ := fix_labelled_prefix (n := 1) (fun x ↦ x 0) (both 0 2)
  exact ⟨D, size, h⟩

-- At width zero the two constant-true labels are accepted with probability one by AND.
-- Two independent uniform one-bit words are accepted only one quarter of the time.
private def observe (a b : Fin 1 → Bool) : ℚ :=
  if (both (0 : Fin 2) 1).eval Boolean.interpretation (Fin.append a b) 0 then 1 else 0

#guard observe (fun _ ↦ true) (fun _ ↦ true) = 1
#guard (𝔼 a : Fin 1 → Bool, 𝔼 b : Fin 1 → Bool, observe a b) = 1 / 4
#guard |observe (fun _ ↦ true) (fun _ ↦ true) - 𝔼 a, 𝔼 b, observe a b| = 3 / 4
