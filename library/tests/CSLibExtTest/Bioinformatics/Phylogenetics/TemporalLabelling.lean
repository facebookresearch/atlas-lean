/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.TemporalLabelling
import Mathlib.Data.Fintype.Basic

/-! Tests for two paths meeting at a reticulation, with and without a shortcut. -/

namespace CSLibExtTest.Bioinformatics.Phylogenetics.TemporalLabelling

open Cslib.Bioinformatics.Phylogenetics

private def diamond (u v : Fin 4) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

example : AdmitsTemporalLabelling diamond (· = 3) := by
  refine ⟨fun v => if v = 0 then 0 else 1, ?_⟩
  unfold diamond
  decide

example : ¬ AdmitsTemporalLabelling (fun u v : Fin 3 => u < v) (· = 2) := by
  rintro ⟨t, ht⟩
  have h₀ := (ht 0 2 (by decide)).1 rfl
  have h₁ := (ht 1 2 (by decide)).1 rfl
  exact (ne_of_lt ((ht 0 1 (by decide)).2 (by decide))) (h₀.trans h₁.symm)

end CSLibExtTest.Bioinformatics.Phylogenetics.TemporalLabelling
