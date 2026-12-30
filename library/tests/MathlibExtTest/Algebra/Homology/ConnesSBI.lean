/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.ConnesSBI

@[expose] public section

open CategoryTheory

universe w u

namespace CategoryTheory.ConnesSBIPresentation

variable {A : Type u} [Category.{w} A] [Abelian A]
variable {D₀ D₁ D₂ D₃ : ConnesSBIPresentation (A := A)}

example (F : D₀ ⟶ D₁) (G : D₁ ⟶ D₂) (K : D₂ ⟶ D₃) (n : ℕ) :
    (F ≫ G ≫ K).hMap n = F.hMap n ≫ G.hMap n ≫ K.hMap n := by
  simp

example (F : D₀ ⟶ D₁) (G : D₁ ⟶ D₂) (n : ℕ) :
    ((sbiDiagramFunctor (A := A)).map (F ≫ G)).hcMap n =
      ((sbiDiagramFunctor (A := A)).map F).hcMap n ≫
        ((sbiDiagramFunctor (A := A)).map G).hcMap n := by
  simp

/-- A degree-two client supplies no ordinary-homology isomorphism above
degree two. -/
example (F : D₀ ⟶ D₁) [IsIso (F.hMap 0)] [IsIso (F.hMap 1)]
    [IsIso (F.hMap 2)] : IsIso (F.hcMap 2) := by
  apply F.isIso_hcMap_of_isIso_hMap_le 2
  intro m hm
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm' with rfl | rfl | rfl <;> infer_instance

noncomputable example (F : D₀ ⟶ D₁) [QuasiIso F.ordinaryMap] (n : ℕ) :
    D₀.shortComplex.X₂.homology n ≅ D₁.shortComplex.X₂.homology n := by
  let _ : QuasiIso F.shortMap.τ₂ := F.quasiIso_shortMap_τ₂
  exact isoOfQuasiIsoAt F.shortMap.τ₂ n

#print axioms Hom.toSBIHom_comp
#print axioms Hom.isIso_hcMap_of_isIso_hMap_le
#print axioms Hom.quasiIso_shortMap_τ₂

end CategoryTheory.ConnesSBIPresentation

namespace ConnesSBIReverseTest

variable {A : Type u} [Category.{w} A] [Abelian A]

/-- A genuine middle-complex quasi-isomorphism produces the native ordinary
homology isomorphism with its actual ordinary-map forward arrow. -/
private theorem middle_quasiIso_earns_native_ordinary_homology_iso
    {D D' : ConnesSBIPresentation (A := A)} (F : D ⟶ D')
    [QuasiIso F.shortMap.τ₂] (n : ℕ) :
    ∃ e : D.ordinary.homology n ≅ D'.ordinary.homology n, e.hom = F.hMap n := by
  letI : QuasiIso F.ordinaryMap := F.quasiIso_ordinaryMap
  exact ⟨isoOfQuasiIsoAt F.ordinaryMap n, rfl⟩

end ConnesSBIReverseTest
