/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCQuadrantGrid

/-!
# Tests for the map from the quadrant grid

On the interpretation whose domain is `ℕ × ℕ`, with one role stepping right and the other
stepping up, the theorem gives a map from the quadrant grid that sends the origin to `(0, 0)`.
-/

open Cslib.Logic.Modal Cslib.Logic.Modal.ALC

namespace ALCQuadrantGridTest

/-- The grid interpretation on `ℕ × ℕ`: the role `true` steps right and the role `false` steps
up; there are no concept names and no individual names. -/
private abbrev gridInterpretation : Interpretation.{0, 0, 0, 0} Empty Bool Empty where
  Domain := ℕ × ℕ
  nonempty_domain := ⟨(0, 0)⟩
  modal :=
    { r := fun op w ws => ws PUnit.unit = if op then (w.1 + 1, w.2) else (w.1, w.2 + 1)
      v := fun _ a => a.elim }
  individual := Empty.elim

/-- In the grid interpretation, `w'` is an `op`-successor of `w` exactly when it is the next
point to the right (`op = true`) or above (`op = false`). -/
private theorem grid_diagonal (op : Bool) (w w' : ℕ × ℕ) :
    gridInterpretation.modal.toFrame.diagonal op w w' ↔
      w' = if op then (w.1 + 1, w.2) else (w.1, w.2 + 1) :=
  Iff.rfl

-- On the grid interpretation the theorem gives a map from the quadrant grid sending the origin
-- to `(0, 0)`.
example : ∃ π : ℕ × ℕ → gridInterpretation.Domain, π (0, 0) = ((0, 0) : ℕ × ℕ) ∧
    ∀ i j : ℕ, gridInterpretation.modal.toFrame.diagonal true (π (i, j)) (π (i + 1, j)) ∧
      gridInterpretation.modal.toFrame.diagonal false (π (i, j)) (π (i, j + 1)) :=
  gridInterpretation.exists_quadrant_grid_map true false ((0, 0) : ℕ × ℕ)
    (fun e _ => ⟨⟨_, (grid_diagonal true e _).mpr rfl⟩, ⟨_, (grid_diagonal false e _).mpr rfl⟩⟩)
    (fun e _ e₁ e₂ d₁ d₂ h₁ h₂ h₃ h₄ => by
      rw [grid_diagonal] at h₁ h₂ h₃ h₄
      simp only [ite_true, Bool.false_eq_true, ite_false] at h₁ h₂ h₃ h₄
      rw [h₂, h₄, h₁, h₃])

end ALCQuadrantGridTest
