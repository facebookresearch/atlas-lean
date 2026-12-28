/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGQuasiFunctorModels
public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Cofibrancy of a sequential colimit of right DG modules

If stage zero is cofibrant and every successor map lifts on the left against module trivial
fibrations, then the colimit of the sequence is cofibrant.
-/

public section

open CategoryTheory CategoryTheory.Limits MathlibExt.CategoryTheory.DGModelContracts

namespace MathlibExt.CategoryTheory.DGQuasiFunctorModels

universe u

/-- A sequential colimit is cofibrant if stage zero is cofibrant and every successor map
lifts on the left against the componentwise surjective quasi-isomorphisms. -/
theorem isCofibrantModule_of_sequential_colimit {k : Type u} [CommRing k] {C : DGCat k}
    {F : ℕ ⥤ RightModule k C} {c : Cocone F} (hc : IsColimit c)
    (h₀ : IsCofibrantModule (F.obj 0))
    (hstep : ∀ (n : ℕ) {X Y : RightModule k C} (p : X ⟶ Y), IsModuleTrivialFibration p →
      HasLiftingProperty (F.map (homOfLE (Nat.le_succ n))) p) : IsCofibrantModule c.pt := by
  intro X Y p hp f
  obtain ⟨g₀, hg₀⟩ := h₀ X Y p hp (c.ι.app 0 ≫ f)
  have hι : HasLiftingProperty (c.ι.app 0) p :=
    HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot hc
      (fun n _ ↦ hstep n p hp)
  have sq : CommSq g₀ (c.ι.app 0) p f := ⟨hg₀⟩
  exact ⟨sq.lift, sq.fac_right⟩

end MathlibExt.CategoryTheory.DGQuasiFunctorModels
