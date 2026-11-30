/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedTransport

/-!
# Reconstruction under an additive strong monoidal functor

An additive functor preserves the specific unit/carrier biproduct of a
noncounital comonoid. Its strong unit comparison identifies the image unit with
the target unit. The resulting native biproduct isomorphism preserves the
actual reconstructed counit, coproduct and coaugmentation, naturally on maps.
No kernel preservation, global biproducts or flatness hypothesis is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v u' v' u'' v''

namespace CategoryTheory.ComonObj.Reconstruction

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]

attribute [local instance] ComonObj.instTensorUnit

local instance reconstructionPreservesBinaryBiproducts (H : C ⥤ D) [H.Additive] :
    PreservesBinaryBiproducts H := by
  letI : PreservesFiniteBiproducts H := Functor.preservesFiniteBiproductsOfAdditive H
  exact preservesBinaryBiproducts_of_preservesBiproducts H

local instance transportObjUnitBiproduct (H : C ⥤ D) [H.OplaxMonoidal]
    (A : Noncounital C) [h : HasBinaryBiproduct (𝟙_ D) (H.obj (Noncounital.carrier A))] :
    HasBinaryBiproduct (𝟙_ D) (Noncounital.carrier (Noncounital.transportObj H A)) := by
  change HasBinaryBiproduct (𝟙_ D) (H.obj (Noncounital.carrier A))
  exact h

local instance transportFunctorUnitBiproduct (H : C ⥤ D) [H.OplaxMonoidal]
    (A : Noncounital C) [h : HasBinaryBiproduct (𝟙_ D) (H.obj (Noncounital.carrier A))] :
    HasBinaryBiproduct (𝟙_ D) (Noncounital.carrier ((Noncounital.transport H).obj A)) := by
  change HasBinaryBiproduct (𝟙_ D) (H.obj (Noncounital.carrier A))
  exact h

variable (B : Noncounital C)
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]
  [HasBinaryBiproduct (𝟙_ D) (F.obj (Noncounital.carrier B))]

/-- Reconstruction carrier transport is native biproduct preservation followed
by the inverse strong monoidal unit comparison on its first summand. -/
def carrierTransportIso : F.obj (carrier B) ≅ carrier (Noncounital.transportObj F B) :=
  let e : F.obj (Noncounital.carrier B) ≅
      Noncounital.carrier (Noncounital.transportObj F B) := eqToIso (by rfl)
  Functor.mapBiprod F (𝟙_ C) (Noncounital.carrier B) ≪≫
    biprod.mapIso (Functor.Monoidal.εIso F).symm e

/-- The transported carrier isomorphism preserves the actual reconstructed
counit, including the inverse monoidal unit map. -/
@[reassoc]
theorem carrierTransportIso_counit :
    (carrierTransportIso F B).hom ≫ counit (Noncounital.transportObj F B) =
      F.map (counit B) ≫ Functor.OplaxMonoidal.η F := by
  change ((Functor.mapBiprod F (𝟙_ C) (Noncounital.carrier B)).hom ≫
    biprod.map (Functor.OplaxMonoidal.η F) (𝟙 _)) ≫ biprod.fst = _
  rw [Category.assoc, biprod.map_fst, ← Category.assoc,
    Functor.mapBiprod_hom, biprod.lift_fst]

/-- The transported carrier isomorphism preserves the actual second projection. -/
@[reassoc]
theorem carrierTransportIso_projection :
    (carrierTransportIso F B).hom ≫ projection (Noncounital.transportObj F B) =
      F.map (projection B) := by
  change ((Functor.mapBiprod F (𝟙_ C) (Noncounital.carrier B)).hom ≫
    biprod.map (Functor.OplaxMonoidal.η F) (𝟙 _)) ≫ biprod.snd = _
  rw [Category.assoc, biprod.map_snd, Category.comp_id,
    Functor.mapBiprod_hom, biprod.lift_snd]

/-- The image unit inclusion is the target unit inclusion after the inverse
strong unit comparison. This is derived by the two native biproduct projections. -/
@[reassoc]
theorem image_coaug_transport :
    F.map (coaug B) ≫ (carrierTransportIso F B).hom =
      Functor.OplaxMonoidal.η F ≫ coaug (Noncounital.transportObj F B) := by
  apply biprod.hom_ext
  · rw [Category.assoc, carrierTransportIso_counit, ← Category.assoc,
      ← F.map_comp, coaug_counit, F.map_id, Category.id_comp,
      Category.assoc, coaug_counit, Category.comp_id]
  · let p : carrier (Noncounital.transportObj F B) ⟶ F.obj (Noncounital.carrier B) :=
      projection (Noncounital.transportObj F B)
    let e := (carrierTransportIso F B).hom
    let h := F.map (coaug B)
    let u := coaug (Noncounital.transportObj F B)
    let η := Functor.OplaxMonoidal.η F
    let q := F.map (projection B)
    have he : e ≫ p = q := carrierTransportIso_projection F B
    have hq : h ≫ q = 0 := by
      change F.map (coaug B) ≫ F.map (projection B) = 0
      rw [← F.map_comp, coaug_projection, F.map_zero]
    have hu : u ≫ p = 0 := coaug_projection (Noncounital.transportObj F B)
    change (h ≫ e) ≫ p = (η ≫ u) ≫ p
    calc
      (h ≫ e) ≫ p = h ≫ (e ≫ p) := Category.assoc h e p
      _ = h ≫ q := congrArg (fun k : F.obj (carrier B) ⟶ _ => h ≫ k) he
      _ = 0 := hq
      _ = (η ≫ u) ≫ p := by
        simp only [Category.assoc, hu, comp_zero]

/-- The image second inclusion is exactly the target second inclusion. -/
@[reassoc]
theorem image_inclusion_transport :
    F.map (inclusion B) ≫ (carrierTransportIso F B).hom =
      inclusion (Noncounital.transportObj F B) := by
  apply biprod.hom_ext
  · let i : F.obj (Noncounital.carrier B) ⟶ carrier (Noncounital.transportObj F B) :=
      inclusion (Noncounital.transportObj F B)
    let q := counit (Noncounital.transportObj F B)
    have hi : i ≫ q = 0 := inclusion_counit (Noncounital.transportObj F B)
    have hSource : (F.map (inclusion B) ≫ (carrierTransportIso F B).hom) ≫ q = 0 := by
      change (F.map (inclusion B) ≫ (carrierTransportIso F B).hom) ≫
        counit (Noncounital.transportObj F B) = 0
      rw [Category.assoc, carrierTransportIso_counit, ← Category.assoc,
        ← F.map_comp, inclusion_counit, F.map_zero, zero_comp]
    exact hSource.trans hi.symm
  · let p : carrier (Noncounital.transportObj F B) ⟶ F.obj (Noncounital.carrier B) :=
      projection (Noncounital.transportObj F B)
    let i : F.obj (Noncounital.carrier B) ⟶ carrier (Noncounital.transportObj F B) :=
      inclusion (Noncounital.transportObj F B)
    let e := (carrierTransportIso F B).hom
    let h := F.map (inclusion B)
    let q := F.map (projection B)
    have he : e ≫ p = q := carrierTransportIso_projection F B
    have hq : h ≫ q = 𝟙 _ := by
      change F.map (inclusion B) ≫ F.map (projection B) = 𝟙 _
      rw [← F.map_comp, inclusion_projection, F.map_id]
    have hi : i ≫ p = 𝟙 _ := inclusion_projection (Noncounital.transportObj F B)
    change (h ≫ e) ≫ p = i ≫ p
    calc
      (h ≫ e) ≫ p = h ≫ (e ≫ p) := Category.assoc h e p
      _ = h ≫ q := congrArg (fun k : F.obj (carrier B) ⟶ _ => h ≫ k) he
      _ = 𝟙 _ := hq
      _ = i ≫ p := hi.symm

/-- The full transported coaugmentation is the target coaugmentation, using
the actual two inverse unit comparisons. -/
@[reassoc]
theorem coaug_transport :
    Functor.LaxMonoidal.ε F ≫ F.map (coaug B) ≫ (carrierTransportIso F B).hom =
      coaug (Noncounital.transportObj F B) := by
  rw [image_coaug_transport, ← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]

@[reassoc]
private theorem unit_comul_transport :
    F.map Δ[𝟙_ C] ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) (𝟙_ C) ≫
      (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) =
        Functor.OplaxMonoidal.η F ≫ Δ[𝟙_ D] := by
  let f : (F.mapComon).obj (Comon.trivial C) ⟶ Comon.trivial D :=
    (Reduction.unitComonIso F).inv
  let d := F.map Δ[𝟙_ C]
  let δ := Functor.OplaxMonoidal.δ F (𝟙_ C) (𝟙_ C)
  let η := Functor.OplaxMonoidal.η F
  have h : (d ≫ δ) ≫ (η ⊗ₘ η) = η ≫ Δ[𝟙_ D] :=
    (IsComonHom.hom_comul f.hom).symm
  change d ≫ (δ ≫ (η ⊗ₘ η)) = η ≫ Δ[𝟙_ D]
  exact (Category.assoc d δ (η ⊗ₘ η)).symm.trans h

private theorem leftInsertion_transport :
    F.map ((λ_ (Noncounital.carrier B)).inv ≫ (coaug B ⊗ₘ inclusion B)) ≫
      Functor.OplaxMonoidal.δ F (carrier B) (carrier B) ≫
        ((carrierTransportIso F B).hom ⊗ₘ (carrierTransportIso F B).hom) =
          (λ_ (F.obj (Noncounital.carrier B))).inv ≫
            (coaug (Noncounital.transportObj F B) ⊗ₘ
              inclusion (Noncounital.transportObj F B)) := by
  let i : F.obj (Noncounital.carrier B) ⟶ carrier (Noncounital.transportObj F B) :=
    inclusion (Noncounital.transportObj F B)
  let u := coaug (Noncounital.transportObj F B)
  let η := Functor.OplaxMonoidal.η F
  have hi : F.map (inclusion B) ≫ (carrierTransportIso F B).hom = i :=
    image_inclusion_transport F B
  have h : ((η ≫ u) ⊗ₘ i) = η ▷ F.obj (Noncounital.carrier B) ≫ (u ⊗ₘ i) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  change _ = (λ_ (F.obj (Noncounital.carrier B))).inv ≫ (u ⊗ₘ i)
  rw [F.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc,
    tensorHom_comp_tensorHom, image_coaug_transport, hi]
  change _ ≫ _ ≫ ((η ≫ u) ⊗ₘ i) = _
  rw [h, ← Functor.OplaxMonoidal.left_unitality_assoc]

private theorem rightInsertion_transport :
    F.map ((ρ_ (Noncounital.carrier B)).inv ≫ (inclusion B ⊗ₘ coaug B)) ≫
      Functor.OplaxMonoidal.δ F (carrier B) (carrier B) ≫
        ((carrierTransportIso F B).hom ⊗ₘ (carrierTransportIso F B).hom) =
          (ρ_ (F.obj (Noncounital.carrier B))).inv ≫
            (inclusion (Noncounital.transportObj F B) ⊗ₘ
              coaug (Noncounital.transportObj F B)) := by
  let i : F.obj (Noncounital.carrier B) ⟶ carrier (Noncounital.transportObj F B) :=
    inclusion (Noncounital.transportObj F B)
  let u := coaug (Noncounital.transportObj F B)
  let η := Functor.OplaxMonoidal.η F
  have hi : F.map (inclusion B) ≫ (carrierTransportIso F B).hom = i :=
    image_inclusion_transport F B
  have h : (i ⊗ₘ (η ≫ u)) = F.obj (Noncounital.carrier B) ◁ η ≫ (i ⊗ₘ u) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  change _ = (ρ_ (F.obj (Noncounital.carrier B))).inv ≫ (i ⊗ₘ u)
  rw [F.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc,
    tensorHom_comp_tensorHom, hi, image_coaug_transport]
  change _ ≫ _ ≫ (i ⊗ₘ (η ≫ u)) = _
  rw [h, ← Functor.OplaxMonoidal.right_unitality_assoc]

private theorem reducedTerm_transport :
    F.map (Noncounital.comul B ≫ (inclusion B ⊗ₘ inclusion B)) ≫
      Functor.OplaxMonoidal.δ F (carrier B) (carrier B) ≫
        ((carrierTransportIso F B).hom ⊗ₘ (carrierTransportIso F B).hom) =
          Noncounital.comul (Noncounital.transportObj F B) ≫
            (inclusion (Noncounital.transportObj F B) ⊗ₘ
              inclusion (Noncounital.transportObj F B)) := by
  let i : F.obj (Noncounital.carrier B) ⟶ carrier (Noncounital.transportObj F B) :=
    inclusion (Noncounital.transportObj F B)
  let d : F.obj (Noncounital.carrier B) ⟶
      F.obj (Noncounital.carrier B) ⊗ F.obj (Noncounital.carrier B) :=
    Noncounital.comul (Noncounital.transportObj F B)
  have hi : F.map (inclusion B) ≫ (carrierTransportIso F B).hom = i :=
    image_inclusion_transport F B
  change _ = d ≫ (i ⊗ₘ i)
  rw [F.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc,
    tensorHom_comp_tensorHom]
  simp only [hi]
  exact (Category.assoc (F.map (Noncounital.comul B))
    (Functor.OplaxMonoidal.δ F (Noncounital.carrier B) (Noncounital.carrier B)) (i ⊗ₘ i)).symm

/-- Reconstruction carrier transport preserves the coproduct. The image unit
and carrier inclusions generate the mapped biproduct; their equations are the
group-like unit law, the two unit insertion laws and inverse tensor naturality. -/
@[reassoc]
theorem carrierTransportIso_comul :
    (carrierTransportIso F B).hom ≫ comul (Noncounital.transportObj F B) =
      F.map (comul B) ≫ Functor.OplaxMonoidal.δ F (carrier B) (carrier B) ≫
        ((carrierTransportIso F B).hom ⊗ₘ (carrierTransportIso F B).hom) := by
  apply (cancel_epi (Functor.mapBiprod F (𝟙_ C) (Noncounital.carrier B)).inv).mp
  apply biprod.hom_ext'
  · simp only [Functor.mapBiprod_inv, biprod.inl_desc_assoc]
    rw [image_coaug_transport_assoc, coaug_comul, ← F.map_comp_assoc,
      coaug_comul, F.map_comp, Category.assoc,
      ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom]
    simp only [image_coaug_transport]
    rw [← tensorHom_comp_tensorHom, unit_comul_transport_assoc]
  · simp only [Functor.mapBiprod_inv, biprod.inr_desc_assoc]
    let i : F.obj (Noncounital.carrier B) ⟶ carrier (Noncounital.transportObj F B) :=
      inclusion (Noncounital.transportObj F B)
    let d := comul (Noncounital.transportObj F B)
    let e := (carrierTransportIso F B).hom
    let t : F.obj (Noncounital.carrier B) ⟶
        carrier (Noncounital.transportObj F B) ⊗ carrier (Noncounital.transportObj F B) :=
      summandComul (Noncounital.transportObj F B)
    have hi : F.map (inclusion B) ≫ e = i := image_inclusion_transport F B
    have hTarget : i ≫ d = t := inclusion_comul (Noncounital.transportObj F B)
    have hImage : F.map (inclusion B) ≫ e ≫ d = t := by
      calc
        F.map (inclusion B) ≫ e ≫ d = (F.map (inclusion B) ≫ e) ≫ d :=
          (Category.assoc (F.map (inclusion B)) e d).symm
        _ = i ≫ d := congrArg (fun k : F.obj (Noncounital.carrier B) ⟶ _ => k ≫ d) hi
        _ = t := hTarget
    change F.map (inclusion B) ≫ e ≫ d = _
    rw [hImage, ← F.map_comp_assoc, inclusion_comul]
    simp only [summandComul, F.map_add, Preadditive.add_comp]
    rw [leftInsertion_transport, rightInsertion_transport, reducedTerm_transport]
    change t = summandComul (Noncounital.transportObj F B)
    rfl

/-- Native reconstruction transport is an isomorphism of actual comonoids. -/
def comonoidTransportIso :
    (F.mapComon).obj (comonoid B) ≅ comonoid (Noncounital.transportObj F B) :=
  Comon.mkIso (carrierTransportIso F B)
    (carrierTransportIso_counit F B) (by
      let e := (carrierTransportIso F B).hom
      let d := F.map (comul B)
      let δ := Functor.OplaxMonoidal.δ F (carrier B) (carrier B)
      change e ≫ comul (Noncounital.transportObj F B) = (d ≫ δ) ≫ (e ⊗ₘ e)
      exact (carrierTransportIso_comul F B).trans (Category.assoc d δ (e ⊗ₘ e)).symm)

/-- The native reconstruction isomorphism preserves the actual coaugmentation
and therefore lives in the target under category of the unit comonoid. -/
def coaugmentedTransportIso :
    (Reduction.transport F).obj (coaugmented B) ≅
      coaugmented (Noncounital.transportObj F B) :=
  Under.isoMk (comonoidTransportIso F B) (by
    apply Comon.ext
    let e := (carrierTransportIso F B).hom
    let unitMap := Functor.LaxMonoidal.ε F
    change (unitMap ≫ F.map (coaug B)) ≫ e = coaug (Noncounital.transportObj F B)
    exact (Category.assoc unitMap (F.map (coaug B)) e).trans (coaug_transport F B))

variable {B} {B' : Noncounital C}
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B')]
  [HasBinaryBiproduct (𝟙_ D) (F.obj (Noncounital.carrier B'))]

/-- Reconstruction transport is natural on actual noncounital maps, retaining
the native counit and second-projection equations on both sides. -/
@[reassoc]
theorem carrierTransportIso_naturality (f : B ⟶ B') :
    F.map (map f) ≫ (carrierTransportIso F B').hom =
      (carrierTransportIso F B).hom ≫ map (Noncounital.transportMap F f) := by
  apply biprod.hom_ext
  · rw [Category.assoc, carrierTransportIso_counit, ← Category.assoc,
      ← F.map_comp, map_counit, Category.assoc, map_counit,
      carrierTransportIso_counit]
  · let p : carrier (Noncounital.transportObj F B) ⟶ F.obj (Noncounital.carrier B) :=
      projection (Noncounital.transportObj F B)
    let p' : carrier (Noncounital.transportObj F B') ⟶ F.obj (Noncounital.carrier B') :=
      projection (Noncounital.transportObj F B')
    let m := F.map (map f)
    let e := (carrierTransportIso F B).hom
    let e' := (carrierTransportIso F B').hom
    let g := map (Noncounital.transportMap F f)
    let q := F.map (projection B)
    let q' := F.map (projection B')
    let a := F.map (Noncounital.map f)
    have he : e ≫ p = q := carrierTransportIso_projection F B
    have he' : e' ≫ p' = q' := carrierTransportIso_projection F B'
    have hg : g ≫ p' = p ≫ a := map_projection (Noncounital.transportMap F f)
    have hm : m ≫ q' = q ≫ a := by
      change F.map (map f) ≫ F.map (projection B') =
        F.map (projection B) ≫ F.map (Noncounital.map f)
      rw [← F.map_comp, map_projection, F.map_comp]
    change (m ≫ e') ≫ p' = (e ≫ g) ≫ p'
    calc
      (m ≫ e') ≫ p' = m ≫ (e' ≫ p') := Category.assoc m e' p'
      _ = m ≫ q' :=
        congrArg (fun k : F.obj (carrier B') ⟶ F.obj (Noncounital.carrier B') => m ≫ k) he'
      _ = q ≫ a := hm
      _ = (e ≫ p) ≫ a :=
        congrArg (fun k : F.obj (carrier B) ⟶ F.obj (Noncounital.carrier B) => k ≫ a) he.symm
      _ = e ≫ (p ≫ a) := Category.assoc e p a
      _ = e ≫ (g ≫ p') :=
        congrArg (fun k : carrier (Noncounital.transportObj F B) ⟶
          F.obj (Noncounital.carrier B') => e ≫ k) hg.symm
      _ = (e ≫ g) ≫ p' := (Category.assoc e g p').symm

/-- The same reconstruction naturality square holds in the actual target
coaugmentation under category, with no chosen comparison compatibility premise. -/
@[reassoc]
theorem coaugmentedTransportIso_naturality (f : B ⟶ B') :
    (Reduction.transport F).map
        (Under.homMk (U := coaugmented B) (V := coaugmented B')
          (Comon.Hom.mk' (M := comonoid B) (N := comonoid B') (map f)
            (map_counit f) (map_comul f)) (by
              apply Comon.ext
              exact coaug_map f)) ≫ (coaugmentedTransportIso F B').hom =
      (coaugmentedTransportIso F B).hom ≫
        Under.homMk (U := coaugmented (Noncounital.transportObj F B))
          (V := coaugmented (Noncounital.transportObj F B'))
          (Comon.Hom.mk' (M := comonoid (Noncounital.transportObj F B))
            (N := comonoid (Noncounital.transportObj F B'))
            (map (Noncounital.transportMap F f))
            (map_counit (Noncounital.transportMap F f))
            (map_comul (Noncounital.transportMap F f))) (by
              apply Comon.ext
              exact coaug_map (Noncounital.transportMap F f)) := by
  apply Under.UnderMorphism.ext
  apply Comon.ext
  change F.map (map f) ≫ (carrierTransportIso F B').hom =
    (carrierTransportIso F B).hom ≫ map (Noncounital.transportMap F f)
  exact carrierTransportIso_naturality F f

local instance identityImageUnitBiproduct (A : Noncounital C)
    [h : HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier A)] :
    HasBinaryBiproduct (𝟙_ C) ((𝟭 C).obj (Noncounital.carrier A)) := h

/-- The canonical identity functor gives the identity carrier reconstruction
comparison, by the two actual native biproduct projections. -/
theorem carrierTransportIso_identity :
    (carrierTransportIso (𝟭 C) B).hom = 𝟙 (carrier B) := by
  apply biprod.hom_ext
  · rw [carrierTransportIso_counit]
    change counit B ≫ 𝟙 _ = 𝟙 _ ≫ counit B
    rw [Category.comp_id, Category.id_comp]
  · rw [carrierTransportIso_projection]
    exact (Category.id_comp (projection B)).symm

/-- Identity reconstruction transport agrees with the native identity
coaugmentation and noncounital transport isomorphisms. -/
theorem coaugmentedTransportIso_identity :
    (coaugmentedTransportIso (𝟭 C) B).hom ≫
        Under.homMk (U := coaugmented ((Noncounital.transport (𝟭 C)).obj B))
          (V := coaugmented B)
          (Comon.Hom.mk' (M := comonoid ((Noncounital.transport (𝟭 C)).obj B))
            (N := comonoid B) (map ((Noncounital.transportIdIso (C := C)).hom.app B))
            (map_counit _) (map_comul _)) (by
              apply Comon.ext
              exact coaug_map _) =
      (Reduction.transportIdIso (C := C)).hom.app (coaugmented B) := by
  let source := (Noncounital.transport (𝟭 C)).obj B
  letI : HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier source) := by
    change HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)
    infer_instance
  let f : source ⟶ B := (Noncounital.transportIdIso (C := C)).hom.app B
  let g : carrier source ⟶ carrier B := map (B := source) (D := B) f
  let e : carrier B ⟶ carrier source := (carrierTransportIso (𝟭 C) B).hom
  let j : carrier source ⟶ carrier B := 𝟙 (carrier B)
  have h : g = j := by
    change biprod.map (𝟙 (𝟙_ C)) (𝟙 (Noncounital.carrier B)) = 𝟙 (carrier B)
    apply biprod.hom_ext'
    · simp only [biprod.inl_map, Category.id_comp, Category.comp_id]
    · simp only [biprod.inr_map, Category.id_comp, Category.comp_id]
  have he : e ≫ j = 𝟙 (carrier B) := by
    change (carrierTransportIso (𝟭 C) B).hom ≫ 𝟙 (carrier B) = 𝟙 (carrier B)
    exact (Category.comp_id (carrierTransportIso (𝟭 C) B).hom).trans
      (carrierTransportIso_identity (B := B))
  have hCarrier : e ≫ g = 𝟙 (carrier B) :=
    (congrArg (fun k : carrier source ⟶ carrier B => e ≫ k) h).trans he
  apply Under.UnderMorphism.ext
  apply Comon.ext
  change e ≫ g = 𝟙 (carrier B)
  exact hCarrier

section Composition

variable {E : Type u''} [Category.{v''} E] [Preadditive E]
  [MonoidalCategory E] [MonoidalPreadditive E]
  (G : D ⥤ E) [G.Additive] [G.Monoidal]
  [HasBinaryBiproduct (𝟙_ E) (G.obj (F.obj (Noncounital.carrier B)))]

local instance compositeImageUnitBiproduct :
    HasBinaryBiproduct (𝟙_ E) ((F ⋙ G).obj (Noncounital.carrier B)) :=
  inferInstanceAs (HasBinaryBiproduct (𝟙_ E) (G.obj (F.obj (Noncounital.carrier B))))

local instance iteratedImageUnitBiproduct :
    HasBinaryBiproduct (𝟙_ E) (G.obj (Noncounital.carrier (Noncounital.transportObj F B))) := by
  change HasBinaryBiproduct (𝟙_ E) (G.obj (F.obj (Noncounital.carrier B)))
  infer_instance

local instance iteratedTransportedUnitBiproduct :
    HasBinaryBiproduct (𝟙_ E)
      (Noncounital.carrier ((Noncounital.transport F ⋙ Noncounital.transport G).obj B)) := by
  change HasBinaryBiproduct (𝟙_ E) (G.obj (F.obj (Noncounital.carrier B)))
  infer_instance

/-- Reconstruction carrier comparison through a composite is the iterated
comparison. The counit equation uses the actual composition of unit maps. -/
theorem carrierTransportIso_composition :
    (carrierTransportIso (F ⋙ G) B).hom =
      G.map (carrierTransportIso F B).hom ≫
        (carrierTransportIso G (Noncounital.transportObj F B)).hom := by
  let T := Noncounital.transportObj (F ⋙ G) B
  let e : G.obj (F.obj (carrier B)) ⟶ carrier T := (carrierTransportIso (F ⋙ G) B).hom
  let eF := (carrierTransportIso F B).hom
  let eG : G.obj (carrier (Noncounital.transportObj F B)) ⟶ carrier T :=
    (carrierTransportIso G (Noncounital.transportObj F B)).hom
  let q := counit T
  let p : carrier T ⟶ G.obj (F.obj (Noncounital.carrier B)) := projection T
  let qF := counit (Noncounital.transportObj F B)
  let pF : carrier (Noncounital.transportObj F B) ⟶ F.obj (Noncounital.carrier B) :=
    projection (Noncounital.transportObj F B)
  let ηF := Functor.OplaxMonoidal.η F
  let ηG := Functor.OplaxMonoidal.η G
  let f := G.map eF
  change e = f ≫ eG
  apply biprod.hom_ext
  · have he : e ≫ q = G.map (F.map (counit B)) ≫ G.map ηF ≫ ηG :=
      carrierTransportIso_counit (F ⋙ G) B
    have hg : eG ≫ q = G.map qF ≫ ηG :=
      carrierTransportIso_counit G (Noncounital.transportObj F B)
    have hf : f ≫ G.map qF = G.map (F.map (counit B)) ≫ G.map ηF :=
      (G.map_comp eF qF).symm.trans
        ((congrArg (fun k : F.obj (carrier B) ⟶ 𝟙_ D => G.map k)
          (carrierTransportIso_counit F B)).trans (G.map_comp _ _))
    change e ≫ q = (f ≫ eG) ≫ q
    calc
      e ≫ q = G.map (F.map (counit B)) ≫ G.map ηF ≫ ηG := he
      _ = (G.map (F.map (counit B)) ≫ G.map ηF) ≫ ηG := (Category.assoc _ _ _).symm
      _ = (f ≫ G.map qF) ≫ ηG :=
        congrArg (fun k : G.obj (F.obj (carrier B)) ⟶ G.obj (𝟙_ D) => k ≫ ηG) hf.symm
      _ = f ≫ (G.map qF ≫ ηG) := Category.assoc _ _ _
      _ = f ≫ (eG ≫ q) :=
        congrArg (fun k : G.obj (carrier (Noncounital.transportObj F B)) ⟶ 𝟙_ E => f ≫ k)
          hg.symm
      _ = (f ≫ eG) ≫ q := (Category.assoc f eG q).symm
  · have he : e ≫ p = G.map (F.map (projection B)) :=
      carrierTransportIso_projection (F ⋙ G) B
    have hg : eG ≫ p = G.map pF :=
      carrierTransportIso_projection G (Noncounital.transportObj F B)
    have hf0 : eF ≫ pF = F.map (projection B) := carrierTransportIso_projection F B
    have hf : f ≫ G.map pF = G.map (F.map (projection B)) :=
      (G.map_comp eF pF).symm.trans
        (congrArg (fun k : F.obj (carrier B) ⟶ F.obj (Noncounital.carrier B) => G.map k) hf0)
    change e ≫ p = (f ≫ eG) ≫ p
    calc
      e ≫ p = G.map (F.map (projection B)) := he
      _ = f ≫ G.map pF := hf.symm
      _ = f ≫ (eG ≫ p) :=
        congrArg (fun k : G.obj (carrier (Noncounital.transportObj F B)) ⟶
          G.obj (F.obj (Noncounital.carrier B)) => f ≫ k) hg.symm
      _ = (f ≫ eG) ≫ p := (Category.assoc f eG p).symm

/-- Reconstruction transport through a composite is coherent with the actual
coaugmentation and noncounital composition isomorphisms. Every carrier and unit
map is derived; no chosen compatibility of the output comparisons is assumed. -/
theorem coaugmentedTransportIso_composition :
    (coaugmentedTransportIso (F ⋙ G) B).hom ≫
        Under.homMk (U := coaugmented ((Noncounital.transport (F ⋙ G)).obj B))
          (V := coaugmented ((Noncounital.transport F ⋙ Noncounital.transport G).obj B))
          (Comon.Hom.mk' (M := comonoid ((Noncounital.transport (F ⋙ G)).obj B))
            (N := comonoid ((Noncounital.transport F ⋙ Noncounital.transport G).obj B))
            (map ((Noncounital.transportCompIso F G).hom.app B))
            (map_counit _) (map_comul _)) (by
              apply Comon.ext
              exact coaug_map _) =
      (Reduction.transportCompIso F G).hom.app (coaugmented B) ≫
        (Reduction.transport G).map ((coaugmentedTransportIso F B).hom) ≫
          (coaugmentedTransportIso G (Noncounital.transportObj F B)).hom := by
  let source := (Noncounital.transport (F ⋙ G)).obj B
  let middle := Noncounital.transportObj F B
  let target := (Noncounital.transport F ⋙ Noncounital.transport G).obj B
  letI : HasBinaryBiproduct (𝟙_ E) (Noncounital.carrier source) := by
    change HasBinaryBiproduct (𝟙_ E) (G.obj (F.obj (Noncounital.carrier B)))
    infer_instance
  letI : HasBinaryBiproduct (𝟙_ E) (Noncounital.carrier target) := by
    change HasBinaryBiproduct (𝟙_ E) (G.obj (F.obj (Noncounital.carrier B)))
    infer_instance
  let f : source ⟶ target := (Noncounital.transportCompIso F G).hom.app B
  let g : carrier source ⟶ carrier target := map (B := source) (D := target) f
  let domain := G.obj (F.obj (carrier B))
  let e : domain ⟶ carrier source := (carrierTransportIso (F ⋙ G) B).hom
  let eF : domain ⟶ G.obj (carrier middle) := G.map (carrierTransportIso F B).hom
  let eG : G.obj (carrier middle) ⟶ carrier target := (carrierTransportIso G middle).hom
  let j : carrier source ⟶ carrier target := 𝟙 (carrier target)
  let eTarget : domain ⟶ carrier target := (carrierTransportIso (F ⋙ G) B).hom
  have h : g = j := by
    change biprod.map (𝟙 (𝟙_ E)) (𝟙 (G.obj (F.obj (Noncounital.carrier B)))) =
      𝟙 (carrier target)
    apply biprod.hom_ext'
    · simp only [biprod.inl_map, Category.id_comp]
      exact (Category.comp_id (biprod.inl : 𝟙_ E ⟶ carrier target)).symm
    · simp only [biprod.inr_map, Category.id_comp]
      exact (Category.comp_id
        (biprod.inr : Noncounital.carrier target ⟶ carrier target)).symm
  have he : e ≫ j = eTarget := by
    change eTarget ≫ 𝟙 (carrier target) = eTarget
    exact Category.comp_id eTarget
  have hComp : eTarget = eF ≫ eG := carrierTransportIso_composition F G
  have hCarrier : e ≫ g = 𝟙 domain ≫ eF ≫ eG := by
    calc
      e ≫ g = e ≫ j := congrArg (fun k : carrier source ⟶ carrier target => e ≫ k) h
      _ = eTarget := he
      _ = eF ≫ eG := hComp
      _ = 𝟙 domain ≫ eF ≫ eG := (Category.id_comp (eF ≫ eG)).symm
  apply Under.UnderMorphism.ext
  apply Comon.ext
  change e ≫ g = 𝟙 domain ≫ eF ≫ eG
  exact hCarrier

end Composition

section FunctorComparison

variable [∀ A : Noncounital C, HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier A)]
  [targetUnitBiproducts : ∀ A : Noncounital D,
    HasBinaryBiproduct (𝟙_ D) (Noncounital.carrier A)]

local instance imageUnitBiproductOfFamily (A : Noncounital C) :
    HasBinaryBiproduct (𝟙_ D) (F.obj (Noncounital.carrier A)) := by
  change HasBinaryBiproduct (𝟙_ D) (Noncounital.carrier (Noncounital.transportObj F A))
  exact targetUnitBiproducts (Noncounital.transportObj F A)

/-- The objectwise reconstruction comparisons assemble into a natural
isomorphism of the two actual coaugmented functors. Only their unit/carrier
biproduct families are used. -/
def transportIso :
    reconstructionFunctor ⋙ Reduction.transport F ≅
      Noncounital.transport F ⋙ reconstructionFunctor :=
  NatIso.ofComponents (fun A => coaugmentedTransportIso F A) (by
    intro A A' f
    exact coaugmentedTransportIso_naturality F f)

end FunctorComparison

end CategoryTheory.ComonObj.Reconstruction
