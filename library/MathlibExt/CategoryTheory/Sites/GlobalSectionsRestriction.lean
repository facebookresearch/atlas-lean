/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Whiskering

/-! Global sections under actual site restriction preserving a terminal object. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
universe u₁ v₁ u₂ v₂ u₃ v₃
open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable (A : Type u₃) [Category.{v₃} A] (F : C ⥤ D) [F.IsContinuous J K]

/-- Literal precomposition evaluates the same sheaf on the same image object. -/
def sheafRestrictionSectionsIso (T : C) :
    (sheafSections K A).obj (op (F.obj T)) ≅
      F.sheafPushforwardContinuous A J K ⋙ (sheafSections J A).obj (op T) :=
  NatIso.ofComponents
    (F := (sheafSections K A).obj (op (F.obj T)))
    (G := F.sheafPushforwardContinuous A J K ⋙ (sheafSections J A).obj (op T))
    (fun Q => Iso.refl (Q.obj.obj (op (F.obj T)))) (by
    intro Q Q' f
    change f.hom.app (op (F.obj T)) ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.app (op (F.obj T))
    rw [Category.comp_id, Category.id_comp])

/-- Global sections restrict to exactly the original terminal sections,
without a sheafification assumption on the source basis. -/
def globalSectionsRestrictionSectionsIso [HasWeakSheafify K A] [HasTerminal D]
    (T : C) (hFT : IsTerminal (F.obj T)) :
    Sheaf.Γ K A ≅ F.sheafPushforwardContinuous A J K ⋙
      (sheafSections J A).obj (op T) :=
  Sheaf.ΓNatIsoSheafSections K A hFT ≪≫ sheafRestrictionSectionsIso J K A F T

variable [HasWeakSheafify J A] [HasWeakSheafify K A] [HasTerminal C] [HasTerminal D]

/-- The actual right-adjoint global sections compare through the image of
the original terminal object and the literal restriction functor. -/
def globalSectionsRestrictionIso {T : C} (hT : IsTerminal T) (hFT : IsTerminal (F.obj T)) :
    Sheaf.Γ K A ≅ F.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A :=
  Sheaf.ΓNatIsoSheafSections K A hFT ≪≫
    sheafRestrictionSectionsIso J K A F T ≪≫
    Functor.isoWhiskerLeft (F.sheafPushforwardContinuous A J K)
      (Sheaf.ΓNatIsoSheafSections J A hT).symm

/-- The global comparison has exactly the original terminal-section
normalization, for the two actual right adjoints. -/
theorem globalSectionsRestrictionIso_terminal {T : C}
    (hT : IsTerminal T) (hFT : IsTerminal (F.obj T)) :
    (globalSectionsRestrictionIso J K A F hT hFT).hom ≫
        Functor.whiskerLeft (F.sheafPushforwardContinuous A J K)
          (Sheaf.ΓNatIsoSheafSections J A hT).hom =
      (Sheaf.ΓNatIsoSheafSections K A hFT).hom ≫
        (sheafRestrictionSectionsIso J K A F T).hom := by
  ext Q
  simp [globalSectionsRestrictionIso]

end CategoryTheory
