/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.SlopeRelation

/-!
# Tests for the slope-one relation
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

example {q r : ℕ} (h : q ∈ E.fiber r) (b : Bool) :
    label E.coord (E.side (q, b)) = label E.coord (E.side (r, b)) :=
  E.label_side h.2 rfl

example (hp : p ≠ 2) : ∃ q, Split p q ∧ Rich (E.fiber q) := by
  obtain ⟨l, hl, -, hs⟩ := E.slope_relation hp
  cases l with
  | nil =>
    have h : ((1 : away p (𝓞 K)) : Ideal (𝓞 K)) = Ideal.span {((1 : ℕ) : 𝓞 K)} := by simp
    simp [slope_natCast E.coord h] at hs
  | cons i l => exact ⟨i.1, hl _ (by simp)⟩
