/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded

/-! Tests for bounded loops and reading arbitrary encodings. -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.Decoded

-- A missing intermediate index invalidates the domain even for a tautological body.
example : ¬ Every [0, 2] 2 (fun _ => True) := fun h => by simpa using h.1 1 (by decide)

-- The endpoint is required but not tested; order and duplicates do not matter.
example : Every [1, 0, 1] 1 (fun i => i = 0) := by
  rw [every_iff]
  simp

example : Test fun p : List ℕ × ℕ => Every p.1 p.2 (fun i => i + 1 ≤ p.2) := by
  have p := Readable.input (Γ := List ℕ × ℕ)
  exact Test.every p.fst p.snd (Test.le (Readable.input.snd.add (.const 1)) p.snd.lift)

-- Noncanonical binary inputs still give the right result, including out-of-range lookup.
example : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    bitDecode (F (delimit [false] ++ [])) = some (9 : ℕ) := by
  have p := Readable.input (Γ := ℕ × List ℕ)
  obtain ⟨F, hF, hf⟩ := (p.fst.add (p.snd.get p.fst 7))
  exact ⟨F, hF, hf (delimit [false] ++ []) (2, []) rfl⟩
