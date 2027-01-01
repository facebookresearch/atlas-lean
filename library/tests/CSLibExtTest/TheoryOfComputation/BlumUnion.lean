/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.BlumUnion

open Cslib.Decidability Cslib.BlumUnionWanted

-- Both directions for a family depending on the row and the input, starting with row n ↦ n.
example (Φ : BlumMeasure) :
    ∃ g : ℕ → ℕ, Computable g ∧
      (∀ i f, BlumClass Φ (fun n => i + n) f → BlumClass Φ g f) ∧
      ∀ f, BlumClass Φ g f → ∃ i, BlumClass Φ (fun n => i + n) f := by
  obtain ⟨g, hg, h⟩ := blum_union Φ (· + ·) Primrec.nat_add.to_comp
    (fun i n => Nat.add_le_add_right (Nat.le_succ i) n)
  exact ⟨g, hg, fun i f hf => (h f).mp ⟨i, hf⟩, fun f => (h f).mpr⟩

-- Neither strict growth nor a positive bound is required.
example (Φ : BlumMeasure) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ f, BlumClass Φ (fun _ => 0) f ↔ BlumClass Φ g f := by
  obtain ⟨g, hg, h⟩ := blum_union Φ (fun _ _ => 0) (Computable.const 0).to₂ (fun _ _ => le_rfl)
  exact ⟨g, hg, fun f => by simpa using h f⟩
