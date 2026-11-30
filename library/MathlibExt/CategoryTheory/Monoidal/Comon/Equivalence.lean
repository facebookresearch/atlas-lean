/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import MathlibExt.CategoryTheory.Monoidal.Comon.Reconstruction
public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedPrimitives

/-!
# Coaugmentation reduction and noncounital reconstruction

Reduction takes the actual counit kernel of a pointed comonoid. Reconstruction
adjoins the monoidal unit to a noncounital comonoid by a binary biproduct. The
split kernel maps identify both composites with their original objects, including
their coproducts and coaugmentations. Only biproducts of the unit and a given
noncounital carrier are required; general biproducts and tensor-flatness are not.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasKernels C]

attribute [local instance] ComonObj.instTensorUnit

/-- Coaugmented comonoids use the native under category of the standard unit comonoid. -/
abbrev Coaugmented (C : Type u) [Category.{v} C] [MonoidalCategory C] :=
  Under (Comon.trivial C)

local instance underHom_isComonHom (A : Coaugmented C) :
    IsComonHom (show 𝟙_ C ⟶ A.right.X from A.hom.hom) :=
  A.hom.isComonHom_hom

namespace Reduction

/-- The actual coaugmentation triangle gives its underlying morphism equation. -/
theorem under_coaugmentation {A B : Coaugmented C} (f : A ⟶ B) :
    A.hom.hom ≫ f.right.hom = B.hom.hom :=
  congrArg (fun g => g.hom) (Under.w f)

/-- Reduction is a functor on genuinely coaugmented comonoids, using native kernel maps. -/
def functor : Coaugmented C ⥤ Noncounital C where
  obj A := toNoncounital A.right.X A.hom.hom
  map f := mapNoncounital _ _ f.right.hom (under_coaugmentation f)
  map_id A := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    change map (𝟙 A.right.X) = 𝟙 (reduced A.right.X)
    exact map_id
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    change map (f.right.hom ≫ g.right.hom) = map f.right.hom ≫ map g.right.hom
    exact map_comp f.right.hom g.right.hom

end Reduction

namespace Reconstruction

omit [HasKernels C]

variable {B D : Noncounital C}
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier D)]

/-- Reconstruction acts by the identity on the unit and the input map on the other summand. -/
def map (f : B ⟶ D) : carrier B ⟶ carrier D :=
  biprod.map (𝟙 (𝟙_ C)) (Noncounital.map f)

/-- The reconstructed map preserves the unit inclusion by native biproduct naturality. -/
@[reassoc (attr := simp)]
theorem coaug_map (f : B ⟶ D) : coaug B ≫ map f = coaug D := by
  exact (biprod.inl_map _ _).trans (Category.id_comp _)

/-- The reconstructed map preserves the actual second inclusion. -/
@[reassoc (attr := simp)]
theorem inclusion_map (f : B ⟶ D) :
    inclusion B ≫ map f = Noncounital.map f ≫ inclusion D := biprod.inr_map _ _

/-- The reconstructed map preserves the actual counit. -/
@[reassoc (attr := simp)]
theorem map_counit (f : B ⟶ D) : map f ≫ counit D = counit B := by
  exact (biprod.map_fst _ _).trans (Category.comp_id _)

/-- Projection of a reconstructed map is the actual noncounital map. -/
@[reassoc (attr := simp)]
theorem map_projection (f : B ⟶ D) :
    map f ≫ projection D = projection B ≫ Noncounital.map f := biprod.map_snd _ _

/-- The reconstructed map preserves the coproduct, by the two summand equations
and the input noncounital morphism law. -/
@[reassoc]
theorem map_comul (f : B ⟶ D) :
    map f ≫ comul D = comul B ≫ (map f ⊗ₘ map f) := by
  apply biprod.hom_ext'
  · rw [coaug_map_assoc, coaug_comul, coaug_comul_assoc, tensorHom_comp_tensorHom]
    simp only [coaug_map]
  · rw [inclusion_map_assoc, inclusion_comul, inclusion_comul_assoc]
    simp only [summandComul, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
      ← id_tensorHom, ← tensorHom_id]
    simp only [tensorHom_comp_tensorHom, Category.id_comp, coaug_map, inclusion_map,
      ← Noncounital.map_comul_assoc]

/-- Reconstruction maps are genuine comonoid morphisms, using the derived coproduct equation. -/
instance map_isComonHom (f : B ⟶ D) :
    @IsComonHom C _ _ (carrier B) (carrier D) (comonObj B) (comonObj D) (map f) := by
  let _ : ComonObj (carrier B) := comonObj B
  let _ : ComonObj (carrier D) := comonObj D
  exact ⟨map_counit f, map_comul f⟩

end Reconstruction

namespace Reduction

local instance toNoncounital_unitBiproduct
    (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) [IsComonHom η]
    [h : HasBinaryBiproduct (𝟙_ C) (reduced X)] :
    HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier (toNoncounital X η)) := by
  change HasBinaryBiproduct (𝟙_ C) (reduced X)
  exact h

variable (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X) [IsComonHom η]
  [HasBinaryBiproduct (𝟙_ C) (reduced X)]

/-- The actual counit and complement projection give the split carrier isomorphism. -/
def splitIso : X ≅ Reconstruction.carrier (toNoncounital X η) := by
  change X ≅ (𝟙_ C ⊞ reduced X)
  refine
    { hom := biprod.lift ε[X] (projection X η)
      inv := biprod.desc η (inclusion X)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [biprod.lift_desc]
    exact identity_decomposition X η
  · apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst,
          section_counit, Category.id_comp, biprod.inl_fst]
      · simp only [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd,
          coaugmentation_projection, Category.id_comp, biprod.inl_snd]
    · apply biprod.hom_ext
      · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
          inclusion_counit, Category.id_comp, biprod.inr_fst]
      · simp only [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd,
          inclusion_projection, Category.id_comp, biprod.inr_snd]

/-- Reconstruction followed by the split inverse preserves the actual counit. -/
theorem splitIso_inv_counit : (splitIso X η).inv ≫ ε[X] =
    Reconstruction.counit (toNoncounital X η) := by
  change biprod.desc η (inclusion X) ≫ ε[X] =
    (biprod.fst : (𝟙_ C ⊞ reduced X) ⟶ 𝟙_ C)
  apply biprod.hom_ext'
  · simp only [biprod.inl_desc_assoc, section_counit, biprod.inl_fst]
  · simp only [biprod.inr_desc_assoc, inclusion_counit, biprod.inr_fst]

/-- Reconstruction followed by the split inverse preserves the actual coproduct,
using the derived decomposition of the original coproduct on its counit kernel. -/
theorem splitIso_inv_comul : (splitIso X η).inv ≫ Δ[X] =
    Reconstruction.comul (toNoncounital X η) ≫
      ((splitIso X η).inv ⊗ₘ (splitIso X η).inv) := by
  let B := toNoncounital X η
  let i : Noncounital.carrier B ⟶ X := inclusion X
  let f : Reconstruction.carrier B ⟶ X := biprod.desc η i
  have hη : Reconstruction.coaug B ≫ f = η := biprod.inl_desc η i
  have hi : Reconstruction.inclusion B ≫ f = i := biprod.inr_desc η i
  change f ≫ Δ[X] = Reconstruction.comul B ≫ (f ⊗ₘ f)
  apply biprod.hom_ext'
  · rw [← Category.assoc (Reconstruction.coaug B) f, hη,
      Reconstruction.coaug_comul_assoc, tensorHom_comp_tensorHom, hη]
    exact grouplike X η
  · rw [← Category.assoc (Reconstruction.inclusion B) f, hi,
      Reconstruction.inclusion_comul_assoc]
    simp only [Reconstruction.summandComul, Preadditive.add_comp, Category.assoc,
      tensorHom_comp_tensorHom]
    let sum (a : 𝟙_ C ⟶ X) (b : Noncounital.carrier B ⟶ X) :
        Noncounital.carrier B ⟶ X ⊗ X :=
      (λ_ (Noncounital.carrier B)).inv ≫ (a ⊗ₘ b) +
        (ρ_ (Noncounital.carrier B)).inv ≫ (b ⊗ₘ a) +
          Noncounital.comul B ≫ (b ⊗ₘ b)
    calc
      i ≫ Δ[X] = sum η i := inclusion_comul_decomposition X η
      _ = sum (Reconstruction.coaug B ≫ f) (Reconstruction.inclusion B ≫ f) :=
        congrArg₂ sum hη.symm hi.symm

/-- The inverse split carrier comparison is a genuine comonoid morphism. -/
instance splitIso_inv_isComonHom :
    @IsComonHom C _ _ (Reconstruction.carrier (toNoncounital X η)) X
      (Reconstruction.comonObj (toNoncounital X η)) inferInstance (splitIso X η).inv := by
  let _ : ComonObj (Reconstruction.carrier (toNoncounital X η)) :=
    Reconstruction.comonObj (toNoncounital X η)
  exact ⟨splitIso_inv_counit X η, splitIso_inv_comul X η⟩

/-- The native comonoid isomorphism compares the original object with its reconstruction. -/
def splitComonIso : Comon.mk X ≅ Reconstruction.comonoid (toNoncounital X η) :=
  (Comon.mkIso (M := Reconstruction.comonoid (toNoncounital X η)) (N := Comon.mk X)
    (splitIso X η).symm (splitIso_inv_counit X η) (splitIso_inv_comul X η)).symm

local instance underCarrier_unitBiproduct (A : Coaugmented C)
    [h : HasBinaryBiproduct (𝟙_ C) (reduced A.right.X)] :
    HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier (toNoncounital A.right.X A.hom.hom)) := by
  change HasBinaryBiproduct (𝟙_ C) (reduced A.right.X)
  exact h

/-- The split comparison is an isomorphism in the actual coaugmentation under category. -/
def splitCoaugmentedIso (A : Coaugmented C)
    [HasBinaryBiproduct (𝟙_ C) (reduced A.right.X)] :
    A ≅ Reconstruction.coaugmented (toNoncounital A.right.X A.hom.hom) :=
  Under.isoMk (splitComonIso A.right.X A.hom.hom) (by
    apply Comon.ext
    let a : 𝟙_ C ⟶ A.right.X := A.hom.hom
    let _ : IsComonHom a := underHom_isComonHom A
    change a ≫ biprod.lift ε[A.right.X] (projection A.right.X a) =
      (biprod.inl : 𝟙_ C ⟶ (𝟙_ C ⊞ reduced A.right.X))
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, section_counit, biprod.inl_fst]
    · simp only [Category.assoc, biprod.lift_snd, coaugmentation_projection, biprod.inl_snd])

end Reduction

namespace Reconstruction

variable (B : Noncounital C)
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]

local instance : ComonObj (carrier B) := comonObj B

local instance : IsComonHom (coaug B) := coaugIsComonHom B

/-- The kernel of the reconstructed counit is the original second summand,
using the native biproduct kernel isomorphism. -/
def reducedCarrierIso : Reduction.reduced (carrier B) ≅ Noncounital.carrier B :=
  kernelBiprodFstIso

/-- The inverse counit-kernel comparison is the actual second summand inclusion. -/
@[reassoc (attr := simp)]
theorem reducedCarrierIso_inv_inclusion :
    (reducedCarrierIso B).inv ≫ Reduction.inclusion (carrier B) = inclusion B :=
  limit.isoLimitCone_inv_π _ WalkingParallelPair.zero

/-- The forward counit-kernel comparison is the actual second projection after inclusion. -/
theorem reducedCarrierIso_hom :
    (reducedCarrierIso B).hom = Reduction.inclusion (carrier B) ≫ projection B := by
  apply (cancel_epi (reducedCarrierIso B).inv).mp
  rw [Iso.inv_hom_id, ← Category.assoc, reducedCarrierIso_inv_inclusion,
    inclusion_projection]

/-- The kernel comparison inverse preserves the given noncounital coproduct.
Its proof uses the actual reconstructed projection equation, not an output certificate. -/
theorem reducedCarrierIso_inv_comul :
    (reducedCarrierIso B).inv ≫ Reduction.comul (carrier B) (coaug B) =
      Noncounital.comul B ≫
        ((reducedCarrierIso B).inv ⊗ₘ (reducedCarrierIso B).inv) := by
  let _ : Mono (Reduction.inclusion (carrier B) ⊗ₘ Reduction.inclusion (carrier B)) :=
    Reduction.tensor_inclusion_mono (carrier B) (coaug B)
  apply (cancel_mono
    (Reduction.inclusion (carrier B) ⊗ₘ Reduction.inclusion (carrier B))).mp
  rw [Category.assoc, ← Reduction.inclusion_primitive,
    ← Category.assoc (reducedCarrierIso B).inv (Reduction.inclusion (carrier B)),
    reducedCarrierIso_inv_inclusion]
  simp only [Category.assoc, tensorHom_comp_tensorHom, reducedCarrierIso_inv_inclusion]
  change inclusion B ≫ (comul B -
      ((ρ_ (carrier B)).inv ≫ (𝟙 (carrier B) ⊗ₘ coaug B) +
        (λ_ (carrier B)).inv ≫ (coaug B ⊗ₘ 𝟙 (carrier B)))) =
    Noncounital.comul B ≫ (inclusion B ⊗ₘ inclusion B)
  rw [Preadditive.comp_sub, Preadditive.comp_add, inclusion_comul,
    rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    ← tensorHom_id, ← id_tensorHom]
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  dsimp only [summandComul]
  abel

/-- Reducing a reconstruction recovers the input noncounital comonoid by the
native kernel-biproduct comparison, with the coproduct equation proved above. -/
def reducedNoncounitalIso :
    Reduction.toNoncounital (carrier B) (coaug B) ≅ B :=
  ((coassociativeObjects C).isoMk
    (Endofunctor.Coalgebra.isoMk (reducedCarrierIso B).symm
      (reducedCarrierIso_inv_comul B).symm)).symm

end Reconstruction

section Functors

variable [unitBiproducts : ∀ B : Noncounital C,
  HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]

local instance coaugmented_unitBiproduct (A : Coaugmented C) :
    HasBinaryBiproduct (𝟙_ C) (Reduction.reduced A.right.X) := by
  let B := Reduction.toNoncounital A.right.X A.hom.hom
  change HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)
  exact unitBiproducts B

omit [HasKernels C] in
/-- Reconstruction is a functor using only biproducts of the unit and each
noncounital carrier. Its maps retain the actual coaugmentation and coproduct. -/
def reconstructionFunctor : Noncounital C ⥤ Coaugmented C where
  obj B := Reconstruction.coaugmented B
  map {B D} f :=
    Under.homMk (Comon.Hom.mk' (M := Reconstruction.comonoid B)
      (N := Reconstruction.comonoid D) (Reconstruction.map f)
      (Reconstruction.map_counit f) (Reconstruction.map_comul f)) (by
        apply Comon.ext
        change Reconstruction.coaug B ≫ Reconstruction.map f = Reconstruction.coaug D
        exact Reconstruction.coaug_map f)
  map_id B := by
    apply Under.UnderMorphism.ext
    apply Comon.ext
    change biprod.map (𝟙 (𝟙_ C)) (𝟙 (Noncounital.carrier B)) = 𝟙 _
    apply biprod.hom_ext'
    · simp only [biprod.inl_map, Category.id_comp, Category.comp_id]
    · simp only [biprod.inr_map, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply Under.UnderMorphism.ext
    apply Comon.ext
    change biprod.map (𝟙 (𝟙_ C)) (Noncounital.map f ≫ Noncounital.map g) =
      biprod.map (𝟙 (𝟙_ C)) (Noncounital.map f) ≫
        biprod.map (𝟙 (𝟙_ C)) (Noncounital.map g)
    apply biprod.hom_ext'
    · simp only [biprod.inl_map, biprod.inl_map_assoc, Category.id_comp]
    · simp only [biprod.inr_map, biprod.inr_map_assoc, Category.assoc]

/-- The counit-kernel splitting is natural for actual pointed comonoid maps. -/
theorem splitCoaugmentedIso_naturality {A B : Coaugmented C} (f : A ⟶ B) :
    f ≫ (Reduction.splitCoaugmentedIso B).hom =
      (Reduction.splitCoaugmentedIso A).hom ≫
        reconstructionFunctor.map (Reduction.functor.map f) := by
  apply Under.UnderMorphism.ext
  apply Comon.ext
  change f.right.hom ≫ biprod.lift ε[B.right.X]
      (Reduction.projection B.right.X B.hom.hom) =
    biprod.lift ε[A.right.X] (Reduction.projection A.right.X A.hom.hom) ≫
      biprod.map (𝟙 (𝟙_ C)) (Reduction.map f.right.hom)
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, Category.comp_id, biprod.lift_fst,
      IsComonHom.hom_counit]
  · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc]
    exact (Reduction.projection_naturality A.hom.hom B.hom.hom f.right.hom
      (Reduction.under_coaugmentation f)).symm

/-- The native second-summand kernel comparison is natural for noncounital maps. -/
theorem reducedNoncounitalIso_naturality {B D : Noncounital C} (f : B ⟶ D) :
    Reduction.functor.map (reconstructionFunctor.map f) ≫
      (Reconstruction.reducedNoncounitalIso D).hom =
        (Reconstruction.reducedNoncounitalIso B).hom ≫ f := by
  apply ObjectProperty.hom_ext
  apply Endofunctor.Coalgebra.ext
  let _ : ComonObj (Reconstruction.carrier B) := Reconstruction.comonObj B
  let _ : ComonObj (Reconstruction.carrier D) := Reconstruction.comonObj D
  let _ : IsComonHom (Reconstruction.map f) := Reconstruction.map_isComonHom f
  change Reduction.map (Reconstruction.map f) ≫ (Reconstruction.reducedCarrierIso D).hom =
    (Reconstruction.reducedCarrierIso B).hom ≫ Noncounital.map f
  simp only [Reconstruction.reducedCarrierIso_hom, Category.assoc]
  rw [Reduction.map_inclusion_assoc, Reconstruction.map_projection]

/-- The actual split carrier isomorphisms give the natural unit of reduction and reconstruction. -/
def reductionReconstructionUnitIso :
    𝟭 (Coaugmented C) ≅ Reduction.functor ⋙ reconstructionFunctor :=
  NatIso.ofComponents (fun A => Reduction.splitCoaugmentedIso A)
    (fun f => splitCoaugmentedIso_naturality f)

/-- The native counit-kernel comparisons give the natural counit of reconstruction and reduction. -/
def reconstructionReductionCounitIso :
    reconstructionFunctor ⋙ Reduction.functor ≅ 𝟭 (Noncounital C) :=
  NatIso.ofComponents (fun B => Reconstruction.reducedNoncounitalIso B)
    (fun f => reducedNoncounitalIso_naturality f)

/-- Coaugmented comonoids and native coassociative noncounital coalgebras are
equivalent. The triangle is the actual split-kernel identity on the reduced carrier. -/
def reductionEquivalence : Coaugmented C ≌ Noncounital C where
  functor := Reduction.functor
  inverse := reconstructionFunctor
  unitIso := reductionReconstructionUnitIso
  counitIso := reconstructionReductionCounitIso
  functor_unitIso_comp A := by
    refine ObjectProperty.hom_ext (coassociativeObjects C) ?_
    refine Endofunctor.Coalgebra.Hom.ext ?_
    let B := Reduction.toNoncounital A.right.X A.hom.hom
    let g : Comon.mk A.right.X ⟶ Reconstruction.comonoid B :=
      (Reduction.splitComonIso A.right.X A.hom.hom).hom
    let q : A.right.X ⟶ Noncounital.carrier B := Reduction.projection A.right.X A.hom.hom
    let f : A.right.X ⟶ Reconstruction.carrier B := g.hom
    let _ : ComonObj (Reconstruction.carrier B) := Reconstruction.comonObj B
    let _ : IsComonHom f := g.isComonHom_hom
    have hf : f = biprod.lift ε[A.right.X] q := rfl
    have hq : f ≫ Reconstruction.projection B = q := by
      rw [hf]
      exact biprod.lift_snd _ _
    change Reduction.map f ≫ (Reconstruction.reducedCarrierIso B).hom =
      𝟙 (Reduction.reduced A.right.X)
    rw [Reconstruction.reducedCarrierIso_hom, Reduction.map_inclusion_assoc, hq]
    change Reduction.inclusion A.right.X ≫ Reduction.projection A.right.X A.hom.hom =
      𝟙 (Reduction.reduced A.right.X)
    exact Reduction.inclusion_projection A.right.X A.hom.hom

end Functors

end CategoryTheory.ComonObj
