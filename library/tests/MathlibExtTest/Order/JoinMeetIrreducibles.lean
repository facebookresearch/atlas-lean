/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.JoinMeetIrreducibles

/-!
# The irreducible correspondence on finite chains

On `Fin n` the map takes each nonminimal element to its immediate predecessor. This includes
`n = 0` and `n = 1`, when there is no such element.
-/

example (n : ℕ) :
    ∃ e : {j : Fin n // SupIrred j} ≃o {m : Fin n // InfIrred m},
      ∀ j, (e j).val.val + 1 = j.val.val := by
  obtain ⟨e, he⟩ := OrderIso.exists_supIrred_infIrred (Fin n)
  refine ⟨e, fun j ↦ ?_⟩
  have h : ¬ j.val ≤ (e j).val := (he j _).mp le_rfl
  let i : Fin n := ⟨j.val.val - 1, by omega⟩
  have hi : j.val.val - 1 ≤ (e j).val.val := by
    apply (he j i).mpr
    change ¬ j.val.val ≤ j.val.val - 1
    omega
  omega
