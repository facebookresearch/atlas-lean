/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoVisibleErasureCode
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open InformationTheory

-- No table of four length-four words can cover every labeled observation pair.
example (word : Bool × Bool → Fin 4 → Bool) :
    ∃ i j : Fin 4, i ≠ j ∧ ∃ a b : Bool, ∀ m, word m i ≠ a ∨ word m j ≠ b := by
  classical
  by_contra! covers
  have bad := (two_visible_erasure_code 4).mp ⟨fun i m => word m i, ?_⟩
  · omega
  · intro i j ne v; rcases v with ⟨a,b⟩
    obtain ⟨m,h,h'⟩ := covers i j ne a b
    exact ⟨m,Prod.ext h h'⟩
