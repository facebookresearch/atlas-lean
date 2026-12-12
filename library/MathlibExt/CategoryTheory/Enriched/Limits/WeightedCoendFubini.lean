/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Enriched.Limits.WeightedCoendRelations
public import MathlibExt.CategoryTheory.DGSource.EnrichedTensorProduct
public import MathlibExt.CategoryTheory.Limits.Shapes.IteratedCoequalizer

/-!
# Weighted coends over a tensor product of enriched categories

The tensor enrichment is `MathlibExt.DGSource.tensorEnrichedCategory`. For an
arbitrary weight `W` and diagram `F` on this product, balancing at the Hom
objects of both coordinates is equivalent to balancing at their tensor product.
The proof uses the original identity insertions and enriched composition.
Neither the weight nor the diagram is assumed to be an external tensor.

## References

* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Section 3.10.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory Opposite Limits
open scoped MonoidalClosed

universe uV vV uA uB

namespace CategoryTheory.Enriched.weightedCoend.Fubini

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]

private theorem eComp_right_identity {C : Type*} [EnrichedCategory V C] (x y : C) :
    (x ⟶[V] y) ◁ eId V y ≫ eComp V x y y = (ρ_ (x ⟶[V] y)).hom := by
  apply (cancel_epi (ρ_ (x ⟶[V] y)).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id] using e_comp_id V x y

private theorem eComp_left_identity {C : Type*} [EnrichedCategory V C] (x y : C) :
    eId V x ▷ (x ⟶[V] y) ≫ eComp V x x y = (λ_ (x ⟶[V] y)).hom := by
  apply (cancel_epi (λ_ (x ⟶[V] y)).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id] using e_id_comp V x y

private theorem eId_tensor_eId_comp {C : Type*} [EnrichedCategory V C] (x : C) :
    (eId V x ⊗ₘ eId V x) ≫ eComp V x x x = (λ_ (𝟙_ V)).hom ≫ eId V x := by
  rw [← cancel_epi (λ_ (𝟙_ V)).inv]
  simp only [Iso.inv_hom_id_assoc]
  rw [leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]

private theorem tensorHom_eq_leftUnitor_hom_comp {X Y Z : V}
    (f : 𝟙_ V ⟶ Y) (g : X ⟶ Z) :
    f ⊗ₘ g = (λ_ X).hom ≫ g ≫ (λ_ Z).inv ≫ f ▷ Z := by
  rw [← cancel_epi (λ_ X).inv]
  simp only [Iso.inv_hom_id_assoc]
  exact leftUnitor_inv_comp_tensorHom f g

variable [BraidedCategory V]
  {A : Type uA} [EnrichedCategory V A]
  {B : Type uB} [EnrichedCategory V B]

omit [EnrichedCategory V A] [EnrichedCategory V B] in
private theorem tensorμ_comp_maps
    {X₁ X₂ X₁' X₂' Y₁ Y₂ Y₁' Y₂' Z₁ Z₂ : V}
    (f₁ : X₁ ⟶ X₁') (f₂ : X₂ ⟶ X₂') (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂')
    (r : X₁' ⊗ Y₁' ⟶ Z₁) (t : X₂' ⊗ Y₂' ⟶ Z₂) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫
        MonoidalCategory.tensorμ X₁' X₂' Y₁' Y₂' ≫ (r ⊗ₘ t) =
      MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂ ≫
        (((f₁ ⊗ₘ g₁) ≫ r) ⊗ₘ ((f₂ ⊗ₘ g₂) ≫ t)) := by
  calc
    _ = (((f₁ ⊗ₘ f₂) ⊗ₘ (g₁ ⊗ₘ g₂)) ≫
          MonoidalCategory.tensorμ X₁' X₂' Y₁' Y₂') ≫ (r ⊗ₘ t) :=
      (Category.assoc _ _ _).symm
    _ = (MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂ ≫
          ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂))) ≫ (r ⊗ₘ t) :=
      congrArg (fun f => f ≫ (r ⊗ₘ t))
        (MonoidalCategory.tensorμ_natural f₁ f₂ g₁ g₂)
    _ = _ := by rw [Category.assoc, tensorHom_comp_tensorHom]

omit [EnrichedCategory V A] [EnrichedCategory V B] in
private theorem tensorμ_left_units (H K : V) :
    ((λ_ H).inv ⊗ₘ (λ_ K).inv) ≫
        MonoidalCategory.tensorμ (𝟙_ V) H (𝟙_ V) K ≫
        (λ_ (𝟙_ V)).hom ▷ (H ⊗ K) = (λ_ (H ⊗ K)).inv := by
  dsimp only [MonoidalCategory.tensorμ]
  simp only [braiding_tensorUnit_right]
  monoidal

omit [EnrichedCategory V A] [EnrichedCategory V B] in
private theorem tensorμ_side_units (H K : V) :
    ((ρ_ H).inv ⊗ₘ (λ_ K).inv) ≫
        MonoidalCategory.tensorμ H (𝟙_ V) (𝟙_ V) K ≫
        ((ρ_ H).hom ⊗ₘ (λ_ K).hom) = 𝟙 (H ⊗ K) := by
  dsimp only [MonoidalCategory.tensorμ]
  simp only [braiding_tensorUnit_left]
  monoidal

/-- Insert the second-coordinate enriched identity into a first-coordinate Hom object. -/
abbrev stepA (a a' : A) (b : B) :
    (a ⟶[V] a') ⟶ ((a, b) ⟶[V] (a', b)) :=
  (ρ_ (a ⟶[V] a')).inv ≫ (𝟙 (a ⟶[V] a') ⊗ₘ eId V b)

/-- Insert the first-coordinate enriched identity into a second-coordinate Hom object. -/
abbrev stepB (a : A) (b b' : B) :
    (b ⟶[V] b') ⟶ ((a, b) ⟶[V] (a, b')) :=
  (λ_ (b ⟶[V] b')).inv ≫ (eId V a ⊗ₘ 𝟙 (b ⟶[V] b'))

/-- The fixed-first-coordinate inclusion preserves the enriched identity. -/
theorem stepB_id (a : A) (b : B) :
    eId V b ≫ stepB a b b = eId V (a, b) := by
  rw [MathlibExt.DGSource.eId_tensor_eq]
  dsimp only [stepB]
  rw [leftUnitor_inv_naturality_assoc]
  slice_lhs 2 3 =>
    rw [← id_tensorHom, tensorHom_comp_tensorHom]
    simp

/-- The fixed-first-coordinate inclusion preserves full Hom-object composition. -/
theorem stepB_comp (a : A) (b b' b'' : B) :
    eComp V b b' b'' ≫ stepB a b b'' =
      (stepB a b b' ⊗ₘ stepB a b' b'') ≫ eComp V (a, b) (a, b') (a, b'') := by
  rw [MathlibExt.DGSource.eComp_tensor_eq]
  dsimp only [stepB]
  symm
  have h := tensorμ_comp_maps (eId V a) (𝟙 (b ⟶[V] b'))
    (eId V a) (𝟙 (b' ⟶[V] b'')) (eComp V a a a) (eComp V b b' b'')
  calc
    _ = ((λ_ (b ⟶[V] b')).inv ⊗ₘ (λ_ (b' ⟶[V] b'')).inv) ≫
        (((eId V a ⊗ₘ 𝟙 (b ⟶[V] b')) ⊗ₘ (eId V a ⊗ₘ 𝟙 (b' ⟶[V] b''))) ≫
          MonoidalCategory.tensorμ (a ⟶[V] a) (b ⟶[V] b')
            (a ⟶[V] a) (b' ⟶[V] b'') ≫ (eComp V a a a ⊗ₘ eComp V b b' b'')) := by
      rw [← tensorHom_comp_tensorHom_assoc]
    _ = ((λ_ (b ⟶[V] b')).inv ⊗ₘ (λ_ (b' ⟶[V] b'')).inv) ≫
        MonoidalCategory.tensorμ (𝟙_ V) (b ⟶[V] b') (𝟙_ V) (b' ⟶[V] b'') ≫
          (((eId V a ⊗ₘ eId V a) ≫ eComp V a a a) ⊗ₘ
            ((𝟙 (b ⟶[V] b') ⊗ₘ 𝟙 (b' ⟶[V] b'')) ≫ eComp V b b' b'')) :=
      congrArg (fun f => ((λ_ (b ⟶[V] b')).inv ⊗ₘ
        (λ_ (b' ⟶[V] b'')).inv) ≫ f) h
    _ = ((λ_ (b ⟶[V] b')).inv ⊗ₘ (λ_ (b' ⟶[V] b'')).inv) ≫
        MonoidalCategory.tensorμ (𝟙_ V) (b ⟶[V] b') (𝟙_ V) (b' ⟶[V] b'') ≫
          (((λ_ (𝟙_ V)).hom ≫ eId V a) ⊗ₘ eComp V b b' b'') := by
      rw [eId_tensor_eId_comp]
      simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp]
    _ = (((λ_ (b ⟶[V] b')).inv ⊗ₘ (λ_ (b' ⟶[V] b'')).inv) ≫
        MonoidalCategory.tensorμ (𝟙_ V) (b ⟶[V] b') (𝟙_ V) (b' ⟶[V] b'') ≫
          (λ_ (𝟙_ V)).hom ▷ ((b ⟶[V] b') ⊗ (b' ⟶[V] b''))) ≫
        (eId V a ⊗ₘ eComp V b b' b'') := by
      rw [← whiskerRight_comp_tensorHom]
      simp only [Category.assoc]
    _ = (λ_ ((b ⟶[V] b') ⊗ (b' ⟶[V] b''))).inv ≫
        (eId V a ⊗ₘ eComp V b b' b'') :=
      congrArg (fun f => f ≫ (eId V a ⊗ₘ eComp V b b' b''))
        (tensorμ_left_units (b ⟶[V] b') (b' ⟶[V] b''))
    _ = _ := by
      rw [tensorHom_eq_leftUnitor_hom_comp, Iso.inv_hom_id_assoc, tensorHom_id]

/-- Successive coordinate Homs compose to the full product Hom parameter. -/
theorem stepA_comp_stepB (a a' : A) (b b' : B) :
    (stepA a a' b ⊗ₘ stepB a' b b') ≫ eComp V (a, b) (a', b) (a', b') =
      𝟙 ((a ⟶[V] a') ⊗ (b ⟶[V] b')) := by
  rw [MathlibExt.DGSource.eComp_tensor_eq]
  dsimp only [stepA, stepB]
  have h := tensorμ_comp_maps (𝟙 (a ⟶[V] a')) (eId V b)
    (eId V a') (𝟙 (b ⟶[V] b')) (eComp V a a' a') (eComp V b b b')
  calc
    _ = ((ρ_ (a ⟶[V] a')).inv ⊗ₘ (λ_ (b ⟶[V] b')).inv) ≫
        (((𝟙 (a ⟶[V] a') ⊗ₘ eId V b) ⊗ₘ (eId V a' ⊗ₘ 𝟙 (b ⟶[V] b'))) ≫
          MonoidalCategory.tensorμ (a ⟶[V] a') (b ⟶[V] b)
            (a' ⟶[V] a') (b ⟶[V] b') ≫ (eComp V a a' a' ⊗ₘ eComp V b b b')) := by
      rw [← tensorHom_comp_tensorHom_assoc]
    _ = ((ρ_ (a ⟶[V] a')).inv ⊗ₘ (λ_ (b ⟶[V] b')).inv) ≫
        MonoidalCategory.tensorμ (a ⟶[V] a') (𝟙_ V) (𝟙_ V) (b ⟶[V] b') ≫
          (((𝟙 (a ⟶[V] a') ⊗ₘ eId V a') ≫ eComp V a a' a') ⊗ₘ
            ((eId V b ⊗ₘ 𝟙 (b ⟶[V] b')) ≫ eComp V b b b')) :=
      congrArg (fun f => ((ρ_ (a ⟶[V] a')).inv ⊗ₘ (λ_ (b ⟶[V] b')).inv) ≫ f) h
    _ = ((ρ_ (a ⟶[V] a')).inv ⊗ₘ (λ_ (b ⟶[V] b')).inv) ≫
        MonoidalCategory.tensorμ (a ⟶[V] a') (𝟙_ V) (𝟙_ V) (b ⟶[V] b') ≫
          ((ρ_ (a ⟶[V] a')).hom ⊗ₘ (λ_ (b ⟶[V] b')).hom) := by
      simp only [id_tensorHom, tensorHom_id]
      rw [eComp_right_identity, eComp_left_identity]
    _ = _ := tensorμ_side_units (a ⟶[V] a') (b ⟶[V] b')

omit [EnrichedCategory V A] [EnrichedCategory V B] in
private theorem tensorμ_cross_units (H K : V) :
    ((λ_ H).inv ⊗ₘ (ρ_ K).inv) ≫
        MonoidalCategory.tensorμ (𝟙_ V) H K (𝟙_ V) ≫
        ((λ_ K).hom ⊗ₘ (ρ_ H).hom) = (β_ H K).hom := by
  have hPre : ((λ_ H).inv ⊗ₘ (ρ_ K).inv) ≫
      (α_ (𝟙_ V) H (K ⊗ 𝟙_ V)).hom ≫
        (𝟙_ V) ◁ (α_ H K (𝟙_ V)).inv =
      (ρ_ (H ⊗ K)).inv ≫ (λ_ ((H ⊗ K) ⊗ 𝟙_ V)).inv := by
    monoidal
  have hPost : (𝟙_ V) ◁ (α_ K H (𝟙_ V)).hom ≫
      (α_ (𝟙_ V) K (H ⊗ 𝟙_ V)).inv ≫
        ((λ_ K).hom ⊗ₘ (ρ_ H).hom) =
      (λ_ ((K ⊗ H) ⊗ 𝟙_ V)).hom ≫ (ρ_ (K ⊗ H)).hom := by
    monoidal
  dsimp only [MonoidalCategory.tensorμ]
  slice_lhs 1 3 => rw [hPre]
  slice_lhs 4 6 => rw [hPost]
  rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id]
  simp only [Category.comp_id]

/-- Reversing the coordinate order composes through the actual Hom-object braiding. -/
theorem stepB_comp_stepA (a a' : A) (b b' : B) :
    (stepB a b b' ⊗ₘ stepA a a' b') ≫ eComp V (a, b) (a, b') (a', b') =
      (β_ (b ⟶[V] b') (a ⟶[V] a')).hom := by
  rw [MathlibExt.DGSource.eComp_tensor_eq]
  dsimp only [stepA, stepB]
  have h := tensorμ_comp_maps (eId V a) (𝟙 (b ⟶[V] b'))
    (𝟙 (a ⟶[V] a')) (eId V b') (eComp V a a a') (eComp V b b' b')
  calc
    _ = ((λ_ (b ⟶[V] b')).inv ⊗ₘ (ρ_ (a ⟶[V] a')).inv) ≫
        (((eId V a ⊗ₘ 𝟙 (b ⟶[V] b')) ⊗ₘ (𝟙 (a ⟶[V] a') ⊗ₘ eId V b')) ≫
          MonoidalCategory.tensorμ (a ⟶[V] a) (b ⟶[V] b')
            (a ⟶[V] a') (b' ⟶[V] b') ≫ (eComp V a a a' ⊗ₘ eComp V b b' b')) := by
      rw [← tensorHom_comp_tensorHom_assoc]
    _ = ((λ_ (b ⟶[V] b')).inv ⊗ₘ (ρ_ (a ⟶[V] a')).inv) ≫
        MonoidalCategory.tensorμ (𝟙_ V) (b ⟶[V] b') (a ⟶[V] a') (𝟙_ V) ≫
          (((eId V a ⊗ₘ 𝟙 (a ⟶[V] a')) ≫ eComp V a a a') ⊗ₘ
            ((𝟙 (b ⟶[V] b') ⊗ₘ eId V b') ≫ eComp V b b' b')) :=
      congrArg (fun f => ((λ_ (b ⟶[V] b')).inv ⊗ₘ (ρ_ (a ⟶[V] a')).inv) ≫ f) h
    _ = ((λ_ (b ⟶[V] b')).inv ⊗ₘ (ρ_ (a ⟶[V] a')).inv) ≫
        MonoidalCategory.tensorμ (𝟙_ V) (b ⟶[V] b') (a ⟶[V] a') (𝟙_ V) ≫
          ((λ_ (a ⟶[V] a')).hom ⊗ₘ (ρ_ (b ⟶[V] b')).hom) := by
      simp only [id_tensorHom, tensorHom_id]
      rw [eComp_left_identity, eComp_right_identity]
    _ = _ := tensorμ_cross_units (b ⟶[V] b') (a ⟶[V] a')

variable [MonoidalClosed V]
  (W : EnrichedFunctor V (A × B)ᵒᵖ V) (F : EnrichedFunctor V (A × B) V)

/-- The summands of a weighted coend over the product enrichment. -/
abbrev summands : A × B → V := objects W F

/-- First-coordinate relations, with the second coordinate held fixed. -/
abbrev aRelations : (A × A) × B → V := fun p =>
  W.obj (op (p.1.2, p.2)) ⊗ ((p.1.1 ⟶[V] p.1.2) ⊗ F.obj (p.1.1, p.2))

/-- Second-coordinate relations, with the first coordinate held fixed. -/
abbrev bRelations : A × (B × B) → V := fun p =>
  W.obj (op (p.1, p.2.2)) ⊗ ((p.2.1 ⟶[V] p.2.2) ⊗ F.obj (p.1, p.2.1))

/-- The first-coordinate weight face. -/
abbrev aFace0 (p : (A × A) × B) : aRelations W F p ⟶ summands W F (p.1.1, p.2) :=
  face0Along W F (stepA p.1.1 p.1.2 p.2)

/-- The first-coordinate diagram face. -/
abbrev aFace1 (p : (A × A) × B) : aRelations W F p ⟶ summands W F (p.1.2, p.2) :=
  face1Along W F (stepA p.1.1 p.1.2 p.2)

/-- The second-coordinate weight face. -/
abbrev bFace0 (p : A × (B × B)) : bRelations W F p ⟶ summands W F (p.1, p.2.1) :=
  face0Along W F (stepB p.1 p.2.1 p.2.2)

/-- The second-coordinate diagram face. -/
abbrev bFace1 (p : A × (B × B)) : bRelations W F p ⟶ summands W F (p.1, p.2.2) :=
  face1Along W F (stepB p.1 p.2.1 p.2.2)

/-- The two independent, full-Hom balancing conditions. -/
abbrev AxisBalanced {X : V} (q : ∀ p, summands W F p ⟶ X) : Prop :=
  (∀ aa b, aFace0 W F (aa, b) ≫ q (aa.1, b) =
    aFace1 W F (aa, b) ≫ q (aa.2, b)) ∧
  (∀ a bb, bFace0 W F (a, bb) ≫ q (a, bb.1) =
    bFace1 W F (a, bb) ≫ q (a, bb.2))

/-- Full product balancing is equivalent to balancing in both coordinates. -/
theorem balanced_iff_axes {X : V} (q : ∀ p, summands W F p ⟶ X) :
    (∀ p p', face0 W F p p' ≫ q p = face1 W F p p' ≫ q p') ↔
      AxisBalanced W F q := by
  constructor
  · intro h
    constructor
    · intro aa b
      change face0Along W F (stepA aa.1 aa.2 b) ≫ q (aa.1, b) =
        face1Along W F (stepA aa.1 aa.2 b) ≫ q (aa.2, b)
      calc
        _ = (W.obj (op (aa.2, b)) ◁
            (stepA aa.1 aa.2 b ⊗ₘ 𝟙 (F.obj (aa.1, b))) ≫
              face0 W F (aa.1, b) (aa.2, b)) ≫ q (aa.1, b) :=
          congrArg (fun f => f ≫ q (aa.1, b)) (face0Along_eq W F (stepA aa.1 aa.2 b)).symm
        _ = W.obj (op (aa.2, b)) ◁
            (stepA aa.1 aa.2 b ⊗ₘ 𝟙 (F.obj (aa.1, b))) ≫
              (face0 W F (aa.1, b) (aa.2, b) ≫ q (aa.1, b)) := Category.assoc _ _ _
        _ = W.obj (op (aa.2, b)) ◁
            (stepA aa.1 aa.2 b ⊗ₘ 𝟙 (F.obj (aa.1, b))) ≫
              (face1 W F (aa.1, b) (aa.2, b) ≫ q (aa.2, b)) :=
          congrArg (fun f => W.obj (op (aa.2, b)) ◁
            (stepA aa.1 aa.2 b ⊗ₘ 𝟙 (F.obj (aa.1, b))) ≫ f) (h (aa.1, b) (aa.2, b))
        _ = (W.obj (op (aa.2, b)) ◁
            (stepA aa.1 aa.2 b ⊗ₘ 𝟙 (F.obj (aa.1, b))) ≫
              face1 W F (aa.1, b) (aa.2, b)) ≫ q (aa.2, b) := (Category.assoc _ _ _).symm
        _ = _ :=
          congrArg (fun f => f ≫ q (aa.2, b)) (face1Along_eq W F (stepA aa.1 aa.2 b))
    · intro a bb
      change face0Along W F (stepB a bb.1 bb.2) ≫ q (a, bb.1) =
        face1Along W F (stepB a bb.1 bb.2) ≫ q (a, bb.2)
      calc
        _ = (W.obj (op (a, bb.2)) ◁
            (stepB a bb.1 bb.2 ⊗ₘ 𝟙 (F.obj (a, bb.1))) ≫
              face0 W F (a, bb.1) (a, bb.2)) ≫ q (a, bb.1) :=
          congrArg (fun f => f ≫ q (a, bb.1)) (face0Along_eq W F (stepB a bb.1 bb.2)).symm
        _ = W.obj (op (a, bb.2)) ◁
            (stepB a bb.1 bb.2 ⊗ₘ 𝟙 (F.obj (a, bb.1))) ≫
              (face0 W F (a, bb.1) (a, bb.2) ≫ q (a, bb.1)) := Category.assoc _ _ _
        _ = W.obj (op (a, bb.2)) ◁
            (stepB a bb.1 bb.2 ⊗ₘ 𝟙 (F.obj (a, bb.1))) ≫
              (face1 W F (a, bb.1) (a, bb.2) ≫ q (a, bb.2)) :=
          congrArg (fun f => W.obj (op (a, bb.2)) ◁
            (stepB a bb.1 bb.2 ⊗ₘ 𝟙 (F.obj (a, bb.1))) ≫ f) (h (a, bb.1) (a, bb.2))
        _ = (W.obj (op (a, bb.2)) ◁
            (stepB a bb.1 bb.2 ⊗ₘ 𝟙 (F.obj (a, bb.1))) ≫
              face1 W F (a, bb.1) (a, bb.2)) ≫ q (a, bb.2) := (Category.assoc _ _ _).symm
        _ = _ :=
          congrArg (fun f => f ≫ q (a, bb.2)) (face1Along_eq W F (stepB a bb.1 bb.2))
  · rintro ⟨ha, hb⟩ ⟨a, b⟩ ⟨a', b'⟩
    have hc := balancedAlong_comp W F (stepA a a' b) (stepB a' b b')
      (q (a, b)) (q (a', b)) (q (a', b')) (ha (a, a') b) (hb a' (b, b'))
    dsimp only [relations, face0, face1]
    simpa only [stepA_comp_stepB, face0Along, face1Along, actionAlong,
      MathlibExt.DGSource.eHom_tensor_eq, Category.id_comp] using hc

omit [Category V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
  [EnrichedCategory V A] [EnrichedCategory V B] in
/-- The sum of the two coordinate relation index types. -/
abbrev relationIndices := Sum ((A × A) × B) (A × (B × B))

/-- Both coordinate families of weighted relations, retained separately. -/
abbrev simultaneousRelations : relationIndices (A := A) (B := B) → V :=
  Sum.elim (aRelations W F) (bRelations W F)

variable [HasCoproduct (summands W F)] [HasCoproduct (simultaneousRelations W F)]

/-- The parallel map that applies each coordinate weight action. -/
abbrev simultaneousLeft : (∐ simultaneousRelations W F) ⟶ ∐ summands W F :=
  Sigma.desc (Sum.rec
    (motive := fun p : relationIndices (A := A) (B := B) =>
      simultaneousRelations W F p ⟶ ∐ summands W F)
    (fun p => aFace0 W F p ≫ Sigma.ι (summands W F) (p.1.1, p.2))
    (fun p => bFace0 W F p ≫ Sigma.ι (summands W F) (p.1, p.2.1)))

/-- The parallel map that applies each coordinate diagram action. -/
abbrev simultaneousRight : (∐ simultaneousRelations W F) ⟶ ∐ summands W F :=
  Sigma.desc (Sum.rec
    (motive := fun p : relationIndices (A := A) (B := B) =>
      simultaneousRelations W F p ⟶ ∐ summands W F)
    (fun p => aFace1 W F p ≫ Sigma.ι (summands W F) (p.1.2, p.2))
    (fun p => bFace1 W F p ≫ Sigma.ι (summands W F) (p.1, p.2.2)))

variable [HasCoequalizer (simultaneousLeft W F) (simultaneousRight W F)]

/-- Quotient by both coordinate families of weighted Hom relations. -/
abbrev simultaneous := coequalizer (simultaneousLeft W F) (simultaneousRight W F)

/-- Include a summand into the quotient by both coordinate relations. -/
def generator (p : A × B) : summands W F p ⟶ simultaneous W F :=
  Sigma.ι (summands W F) p ≫ coequalizer.π (simultaneousLeft W F) (simultaneousRight W F)

/-- The quotient generators satisfy both full-Hom coordinate relations. -/
theorem generator_axisBalanced : AxisBalanced W F (generator W F) := by
  have h (p : relationIndices (A := A) (B := B)) := congrArg
    (fun k => Sigma.ι (simultaneousRelations W F) p ≫ k)
    (coequalizer.condition (simultaneousLeft W F) (simultaneousRight W F))
  constructor
  · intro aa b
    have hp := h (.inl (aa, b))
    dsimp only [simultaneousLeft, simultaneousRight] at hp
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc] at hp
    change (aFace0 W F (aa, b) ≫ Sigma.ι (summands W F) (aa.1, b)) ≫
        coequalizer.π (simultaneousLeft W F) (simultaneousRight W F) =
      (aFace1 W F (aa, b) ≫ Sigma.ι (summands W F) (aa.2, b)) ≫
        coequalizer.π (simultaneousLeft W F) (simultaneousRight W F) at hp
    exact (Category.assoc (aFace0 W F (aa, b))
      (Sigma.ι (summands W F) (aa.1, b))
      (coequalizer.π (simultaneousLeft W F) (simultaneousRight W F))).symm.trans
        (hp.trans (Category.assoc (aFace1 W F (aa, b))
          (Sigma.ι (summands W F) (aa.2, b))
          (coequalizer.π (simultaneousLeft W F) (simultaneousRight W F))))
  · intro a bb
    have hp := h (.inr (a, bb))
    dsimp only [simultaneousLeft, simultaneousRight] at hp
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc] at hp
    change (bFace0 W F (a, bb) ≫ Sigma.ι (summands W F) (a, bb.1)) ≫
        coequalizer.π (simultaneousLeft W F) (simultaneousRight W F) =
      (bFace1 W F (a, bb) ≫ Sigma.ι (summands W F) (a, bb.2)) ≫
        coequalizer.π (simultaneousLeft W F) (simultaneousRight W F) at hp
    exact (Category.assoc (bFace0 W F (a, bb))
      (Sigma.ι (summands W F) (a, bb.1))
      (coequalizer.π (simultaneousLeft W F) (simultaneousRight W F))).symm.trans
        (hp.trans (Category.assoc (bFace1 W F (a, bb))
          (Sigma.ι (summands W F) (a, bb.2))
          (coequalizer.π (simultaneousLeft W F) (simultaneousRight W F))))

/-- Descend a family balanced in both coordinates. -/
def simultaneousDesc {X : V} (q : ∀ p, summands W F p ⟶ X)
    (hq : AxisBalanced W F q) : simultaneous W F ⟶ X :=
  coequalizer.desc (Sigma.desc q) (by
    apply Sigma.hom_ext
    intro p
    rcases p with p | p
    · dsimp only [simultaneousLeft, simultaneousRight]
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
      change (aFace0 W F p ≫ Sigma.ι (summands W F) (p.1.1, p.2)) ≫ Sigma.desc q =
        (aFace1 W F p ≫ Sigma.ι (summands W F) (p.1.2, p.2)) ≫ Sigma.desc q
      calc
        _ = aFace0 W F p ≫ (Sigma.ι (summands W F) (p.1.1, p.2) ≫ Sigma.desc q) :=
          Category.assoc _ _ _
        _ = aFace0 W F p ≫ q (p.1.1, p.2) :=
          congrArg (fun f => aFace0 W F p ≫ f) (Sigma.ι_comp_desc q (p.1.1, p.2))
        _ = aFace1 W F p ≫ q (p.1.2, p.2) := hq.1 p.1 p.2
        _ = aFace1 W F p ≫ (Sigma.ι (summands W F) (p.1.2, p.2) ≫ Sigma.desc q) :=
          congrArg (fun f => aFace1 W F p ≫ f) (Sigma.ι_comp_desc q (p.1.2, p.2)).symm
        _ = _ := (Category.assoc _ _ _).symm
    · dsimp only [simultaneousLeft, simultaneousRight]
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
      change (bFace0 W F p ≫ Sigma.ι (summands W F) (p.1, p.2.1)) ≫ Sigma.desc q =
        (bFace1 W F p ≫ Sigma.ι (summands W F) (p.1, p.2.2)) ≫ Sigma.desc q
      calc
        _ = bFace0 W F p ≫ (Sigma.ι (summands W F) (p.1, p.2.1) ≫ Sigma.desc q) :=
          Category.assoc _ _ _
        _ = bFace0 W F p ≫ q (p.1, p.2.1) :=
          congrArg (fun f => bFace0 W F p ≫ f) (Sigma.ι_comp_desc q (p.1, p.2.1))
        _ = bFace1 W F p ≫ q (p.1, p.2.2) := hq.2 p.1 p.2
        _ = bFace1 W F p ≫ (Sigma.ι (summands W F) (p.1, p.2.2) ≫ Sigma.desc q) :=
          congrArg (fun f => bFace1 W F p ≫ f) (Sigma.ι_comp_desc q (p.1, p.2.2)).symm
        _ = _ := (Category.assoc _ _ _).symm)

/-- Descent agrees with its defining family on every summand. -/
@[reassoc]
theorem generator_desc {X : V} (q : ∀ p, summands W F p ⟶ X)
    (hq : AxisBalanced W F q) (p : A × B) :
    generator W F p ≫ simultaneousDesc W F q hq = q p := by
  dsimp only [generator, simultaneousDesc]
  rw [Category.assoc, coequalizer.π_desc, Sigma.ι_comp_desc]

/-- The summand generators jointly determine maps from the coordinate quotient. -/
theorem simultaneous_hom_ext {X : V} {f g : simultaneous W F ⟶ X}
    (h : ∀ p, generator W F p ≫ f = generator W F p ≫ g) : f = g := by
  apply coequalizer.hom_ext
  apply Sigma.hom_ext
  intro p
  simpa only [generator, Category.assoc] using h p

variable [HasCoproduct (relations W F)]
  [HasCoequalizer (leftMap W F) (rightMap W F)]

/-- The actual weighted coend over the product is the quotient by its two coordinate relations. -/
def productIso : simultaneous W F ≅ weightedCoend W F where
  hom := simultaneousDesc W F (ι W F)
    ((balanced_iff_axes W F (ι W F)).1 (condition W F))
  inv := desc W F (generator W F)
    ((balanced_iff_axes W F (generator W F)).2 (generator_axisBalanced W F))
  hom_inv_id := by
    apply simultaneous_hom_ext W F
    intro p
    rw [← Category.assoc, generator_desc, ι_desc, Category.comp_id]
  inv_hom_id := by
    apply hom_ext W F
    intro p
    rw [← Category.assoc, ι_desc, generator_desc, Category.comp_id]

/-- The forward comparison preserves each weighted-coend generator. -/
@[reassoc]
theorem productIso_hom_generator (p : A × B) :
    generator W F p ≫ (productIso W F).hom = ι W F p :=
  generator_desc W F (ι W F)
    ((balanced_iff_axes W F (ι W F)).1 (condition W F)) p

/-- The inverse comparison preserves each weighted-coend generator. -/
@[reassoc]
theorem productIso_inv_generator (p : A × B) :
    ι W F p ≫ (productIso W F).inv = generator W F p :=
  ι_desc W F (generator W F)
    ((balanced_iff_axes W F (generator W F)).2 (generator_axisBalanced W F)) p

end CategoryTheory.Enriched.weightedCoend.Fubini
