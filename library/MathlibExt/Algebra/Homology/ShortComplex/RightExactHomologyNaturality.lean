/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.RightExactHomologyAtZero

/-!
# Naturality of the local right-exact homology chart

The cokernel projection detects equality of the opcycles maps. Its native
comparison characteristic gives opcycles naturality, and the homology
inclusion then gives naturality of the zero-outgoing homology chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] {S₁ S₂ : ShortComplex C}
variable [PreservesColimit (parallelPair S₁.f 0) F]
variable [PreservesColimit (parallelPair S₂.f 0) F]

private lemma epi_map_pOpcycles (S : ShortComplex C)
    [PreservesColimit (parallelPair S.f 0) F] : Epi (F.map S.pOpcycles) := by
  have h : F.map S.pOpcycles =
      (S.map F).pOpcycles ≫ (rightExactOpcyclesIso F S).inv := by
    apply (cancel_mono (rightExactOpcyclesIso F S).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      rightExactOpcyclesIso_projection]
  rw [h]
  infer_instance

/-- The opcycles cokernel chart commutes with every original short-complex map. -/
@[reassoc]
theorem rightExactOpcyclesIso_naturality (φ : S₁ ⟶ S₂) :
    F.map (opcyclesMap φ) ≫ (rightExactOpcyclesIso F S₂).hom =
      (rightExactOpcyclesIso F S₁).hom ≫ opcyclesMap (F.mapShortComplex.map φ) := by
  haveI : Epi (F.map S₁.pOpcycles) := epi_map_pOpcycles F S₁
  apply (cancel_epi (F.map S₁.pOpcycles)).1
  calc
    F.map S₁.pOpcycles ≫ F.map (opcyclesMap φ) ≫
        (rightExactOpcyclesIso F S₂).hom =
        F.map (S₁.pOpcycles ≫ opcyclesMap φ) ≫
          (rightExactOpcyclesIso F S₂).hom := by
      simp only [F.map_comp, Category.assoc]
    _ = F.map φ.τ₂ ≫ F.map S₂.pOpcycles ≫ (rightExactOpcyclesIso F S₂).hom := by
      rw [p_opcyclesMap, F.map_comp]
      simp only [Category.assoc]
    _ = F.map φ.τ₂ ≫ (S₂.map F).pOpcycles := by
      rw [rightExactOpcyclesIso_projection]
    _ = (S₁.map F).pOpcycles ≫ opcyclesMap (F.mapShortComplex.map φ) := by
      exact (p_opcyclesMap (F.mapShortComplex.map φ)).symm
    _ = F.map S₁.pOpcycles ≫ (rightExactOpcyclesIso F S₁).hom ≫
        opcyclesMap (F.mapShortComplex.map φ) := by
      rw [rightExactOpcyclesIso_projection_assoc]

/-- Zero-outgoing homology comparisons are natural in the actual short-complex map. -/
@[reassoc]
theorem rightExactHomologyIso_naturality (φ : S₁ ⟶ S₂)
    (hg₁ : S₁.g = 0) (hg₂ : S₂.g = 0) :
    F.map (homologyMap φ) ≫ (rightExactHomologyIso F S₂ hg₂).hom =
      (rightExactHomologyIso F S₁ hg₁).hom ≫ homologyMap (F.mapShortComplex.map φ) := by
  apply (cancel_mono (S₂.map F).homologyι).1
  calc
    (F.map (homologyMap φ) ≫ (rightExactHomologyIso F S₂ hg₂).hom) ≫
        (S₂.map F).homologyι =
        F.map S₁.homologyι ≫ F.map (opcyclesMap φ) ≫
          (rightExactOpcyclesIso F S₂).hom := by
      rw [Category.assoc, rightExactHomologyIso_inclusion F S₂ hg₂,
        ← Category.assoc, ← F.map_comp, homologyι_naturality, F.map_comp]
      simp only [Category.assoc]
    _ = F.map S₁.homologyι ≫ (rightExactOpcyclesIso F S₁).hom ≫
        opcyclesMap (F.mapShortComplex.map φ) := by
      rw [rightExactOpcyclesIso_naturality]
    _ = ((rightExactHomologyIso F S₁ hg₁).hom ≫
        homologyMap (F.mapShortComplex.map φ)) ≫ (S₂.map F).homologyι := by
      have hnat :
          homologyMap (F.mapShortComplex.map φ) ≫ (S₂.map F).homologyι =
            (S₁.map F).homologyι ≫ opcyclesMap (F.mapShortComplex.map φ) :=
        homologyι_naturality (F.mapShortComplex.map φ)
      rw [Category.assoc, hnat,
        ← Category.assoc, rightExactHomologyIso_inclusion F S₁ hg₁]
      simp only [Category.assoc]

/-- The inverse local chart has the corresponding naturality equation. -/
@[reassoc]
theorem rightExactHomologyIso_inv_naturality (φ : S₁ ⟶ S₂)
    (hg₁ : S₁.g = 0) (hg₂ : S₂.g = 0) :
    homologyMap (F.mapShortComplex.map φ) ≫ (rightExactHomologyIso F S₂ hg₂).inv =
      (rightExactHomologyIso F S₁ hg₁).inv ≫ F.map (homologyMap φ) := by
  have h := congrArg
    (fun f : F.obj S₁.homology ⟶ (F.mapShortComplex.obj S₂).homology =>
      (rightExactHomologyIso F S₁ hg₁).inv ≫ f ≫
        (rightExactHomologyIso F S₂ hg₂).inv)
    (rightExactHomologyIso_naturality F φ hg₁ hg₂)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.inv_hom_id_assoc] using h.symm

end CategoryTheory.ShortComplex
