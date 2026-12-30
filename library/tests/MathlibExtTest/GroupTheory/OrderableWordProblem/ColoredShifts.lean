/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.OrderableWordProblem.ColoredShifts

namespace MathlibExt.GroupTheory.OrderableWordProblem

example : ¬ ∀ x, tint (flag fun (_ : Unit) (_ : ℤ) => true) (lamp () 0 x) =
    tint (flag fun (_ : Unit) (_ : ℤ) => true) x := by
  rw [lamp_preserves_iff]
  decide

example : ∃ e : Equiv.Perm (World Unit ℤ), e * lamp () 1 * e⁻¹ = lamp () 2 := by
  obtain ⟨e, _, _, he⟩ :=
    exists_chart_permutation (fun _ _ => false) () () (1 : ℤ) 2
    (AddMonoidHom.id ℤ) (AddMonoidHom.id ℤ) Function.injective_id Function.injective_id
    (fun _ => rfl)
  exact ⟨e, he⟩

end MathlibExt.GroupTheory.OrderableWordProblem
