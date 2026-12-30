/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.SquareLabeledPath

/-!
# Tests for square-labeled heap paths

The shortest path has two allocated cells. In the second heap the path follows
the addresses 2, 0, 1, then points to the unallocated address 3.
-/

namespace Cslib.Logic.SeparationLogic

private abbrev cells : Set (Fin 3) := {x | x ≠ 2}

example : ∃ N : ℕ, 1 ≤ N ∧ ∃ e : Fin (N + 1) ≃ cells,
    e 0 = ⟨0, by decide⟩ ∧ (e (Fin.last N)).val = 1 := by
  let p (x : cells) : Fin 3 := if x.val = 0 then 1 else 2
  let w (x : cells) : ℤ := if x.val = 0 then 0 else 1
  obtain ⟨N, hN, e, hs, _, hend, _⟩ :=
    exists_square_labeled_path cells p w ⟨0, by decide⟩ 2 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have last : ∀ x : cells, p x = 2 → x.val = 1 := by decide
  exact ⟨N, hN, e, hs, last _ hend⟩

private abbrev heap : Set (Fin 4) := {x | x ≠ 3}

example : ∃ N : ℕ, ∃ e : Fin (N + 1) ≃ heap, (e 0).val = 2 ∧
    (e (Fin.last N)).val = 1 ∧ (N : ℤ) ^ 2 = 4 := by
  let p (x : heap) : Fin 4 := if x.val = 2 then 0 else if x.val = 0 then 1 else 3
  let w (x : heap) : ℤ := if x.val = 2 then 0 else if x.val = 0 then 1 else 4
  obtain ⟨N, _, e, hs, _, hend, hw⟩ :=
    exists_square_labeled_path heap p w ⟨2, by decide⟩ 3 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have last : ∀ x : heap, p x = 3 → x.val = 1 ∧ w x = 4 := by decide
  exact ⟨N, e, congrArg Subtype.val hs, (last _ hend).1,
    (hw (Fin.last N)).symm.trans (last _ hend).2⟩

end Cslib.Logic.SeparationLogic
