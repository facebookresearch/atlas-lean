/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingBiproduct
public import MathlibExt.Algebra.Homology.SplitCycleRowHomotopyModel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Three-object biproducts from two adjacent native splittings

The two original split rows exhibit their final middle object as a bicone on the
incoming object, structural quotient and outgoing object. The existing two-row
identity supplies its total equation and native bilimit data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {B Z H X W : C} {b : B ⟶ Z} {p : Z ⟶ H} {z : Z ⟶ X} {d : X ⟶ W}
  {hb : b ≫ p = 0} {hz : z ≫ d = 0}
  (s₁ : (ShortComplex.mk b p hb).Splitting)
  (s₂ : (ShortComplex.mk z d hz).Splitting)

/-- The original middle object is a native bicone on the three objects of the two rows. -/
def nestedBicone : Bicone ![B, H, W] where
  pt := X
  π := Fin.cases (s₂.r ≫ s₁.r)
    (Fin.cases (s₂.r ≫ p) (fun _ : Fin 1 => d))
  ι := Fin.cases (b ≫ z)
    (Fin.cases (s₁.s ≫ z) (fun _ : Fin 1 => s₂.s))
  ι_π := by
    intro j j'
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    have h12 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    fin_cases j <;> fin_cases j' <;>
      simp only [h1, h2, h12, Fin.cases_zero, Fin.cases_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Category.assoc,
        s₁.f_r, s₂.f_r, s₂.f_r_assoc, s₁.s_g, s₂.s_g,
        s₁.s_r, s₂.s_r, s₁.s_r_assoc, s₂.s_r_assoc, hb, hz,
        zero_comp, comp_zero, Category.id_comp, Category.comp_id,
        eqToHom_refl]

/-- The existing adjacent-splitting identity makes the actual three-object bicone a bilimit. -/
def nestedBiconeIsBilimit : (nestedBicone s₁ s₂).IsBilimit := by
  refine isBilimitOfTotal (nestedBicone s₁ s₂) ?_
  rw [Fin.sum_univ_three]
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have h12 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  simpa only [nestedBicone, h1, h2, h12, Fin.cases_zero, Fin.cases_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Category.assoc] using
    CategoryTheory.ShortComplex.nestedSplittingIdentity s₁ s₂

end CategoryTheory.ShortComplex.Splitting
