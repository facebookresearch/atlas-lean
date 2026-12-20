/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ValueAtCuspsGammaN

/-! # Tests for the values at the cusps of modular forms for `Γ(N)` -/

@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups

namespace ModularForm

/-- A cusp form for `Γ(N)` vanishes at every cusp. -/
example (N : ℕ) [NeZero N] {k : ℤ} (F : ModularForm Γ(N) k) (hF : F.IsCuspForm)
    (γ : SL(2, ℤ)) : valueAtInfty (⇑F ∣[k] γ) = 0 :=
  (isCuspForm_iff_forall_valueAtInfty_slash_eq_zero F).mp hF γ

/-- The value at a cusp does not change when `γ` is multiplied on the right by `T`, which fixes
the first column. -/
example (N : ℕ) [NeZero N] {k : ℤ} (F : ModularForm Γ(N) k) (γ : SL(2, ℤ)) :
    valueAtInfty (⇑F ∣[k] (γ * ModularGroup.T)) = valueAtInfty (⇑F ∣[k] γ) := by
  refine valueAtInfty_slash_eq_of_col F ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.T]

/-- In weight two, `-1` gives the value at `i∞`. -/
example (N : ℕ) (F : ModularForm Γ(N) 2) :
    valueAtInfty (⇑F ∣[(2 : ℤ)] (-1 : SL(2, ℤ))) = valueAtInfty (⇑F ∣[(2 : ℤ)] (1 : SL(2, ℤ))) :=
  valueAtInfty_slash_neg _ even_two 1

/-- At level one there is a single cusp, so the weight-two relation makes every modular form of
weight two for `Γ(1)` a cusp form. -/
example (F : ModularForm Γ(1) 2) : F.IsCuspForm := by
  have hconst (γ : SL(2, ℤ)) :
      valueAtInfty (⇑F ∣[(2 : ℤ)] γ) = valueAtInfty (⇑F ∣[(2 : ℤ)] (1 : SL(2, ℤ))) :=
    valueAtInfty_slash_eq_of_col F (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have h0 := eq_zero_of_forall_valueAtInfty_slash_eq F _ hconst
  exact (isCuspForm_iff_forall_valueAtInfty_slash_eq_zero F).mpr fun γ ↦ (hconst γ).trans h0

end ModularForm
