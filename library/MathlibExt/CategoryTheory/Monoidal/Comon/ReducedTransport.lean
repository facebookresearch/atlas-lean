/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Transport of coaugmentation reduction

A strong monoidal functor transports the standard unit comonoid and an actual
coaugmentation. An additive functor maps the split counit-kernel decomposition.
The reduced comparison is therefore an isomorphism without assuming kernel
preservation: its inverse is target inclusion followed by the image projection.
It preserves the reduced coproduct and is natural on coaugmented comonoid maps.
Source and target object and morphism universes are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v u' v' u'' v''

namespace CategoryTheory.ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

namespace Noncounital

variable (F : C ⥤ D) [F.OplaxMonoidal]

/-- The image reduced coproduct uses the native inverse tensor comparison.
Its coassociativity is transported from the actual input coproduct. -/
def transportObj (B : Noncounital C) : Noncounital D := by
  let d : F.obj (carrier B) ⟶ F.obj (carrier B) ⊗ F.obj (carrier B) :=
    F.map (comul B) ≫ Functor.OplaxMonoidal.δ F (carrier B) (carrier B)
  let A : Endofunctor.Coalgebra (tensorSquare D) :=
    { V := F.obj (carrier B)
      str := by
        change F.obj (carrier B) ⟶ F.obj (carrier B) ⊗ F.obj (carrier B)
        exact d }
  refine ⟨A, ?_⟩
  change d ≫ F.obj (carrier B) ◁ d =
    d ≫ d ▷ F.obj (carrier B) ≫
      (α_ (F.obj (carrier B)) (F.obj (carrier B)) (F.obj (carrier B))).hom
  dsimp only [d]
  simp_rw [comp_whiskerRight, Category.assoc,
    Functor.OplaxMonoidal.δ_natural_left_assoc, whiskerLeft_comp,
    Functor.OplaxMonoidal.δ_natural_right_assoc, ← F.map_comp_assoc,
    coassoc B, F.map_comp, Category.assoc, Functor.OplaxMonoidal.associativity]

/-- Native inverse tensor naturality transports actual noncounital morphisms. -/
def transportMap {B B' : Noncounital C} (f : B ⟶ B') :
    transportObj F B ⟶ transportObj F B' := by
  let g : (transportObj F B).obj.V ⟶ (transportObj F B').obj.V := by
    change F.obj (carrier B) ⟶ F.obj (carrier B')
    exact F.map (map f)
  refine ObjectProperty.homMk (X := transportObj F B) (Y := transportObj F B')
    { f := g, h := ?_ }
  change (F.map (comul B) ≫ Functor.OplaxMonoidal.δ F (carrier B) (carrier B)) ≫
      (F.map (map f) ⊗ₘ F.map (map f)) =
    F.map (map f) ≫ F.map (comul B') ≫ Functor.OplaxMonoidal.δ F (carrier B') (carrier B')
  rw [Category.assoc, Functor.OplaxMonoidal.δ_natural, ← F.map_comp_assoc,
    map_comul, F.map_comp, Category.assoc]

/-- Noncounital transport reuses the native coalgebra and full-subcategory categories. -/
def transport : Noncounital C ⥤ Noncounital D where
  obj := transportObj F
  map := transportMap F
  map_id B := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    change F.map (𝟙 (carrier B)) = 𝟙 (F.obj (carrier B))
    exact F.map_id (carrier B)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Endofunctor.Coalgebra.ext
    change F.map (map f ≫ map g) = F.map (map f) ≫ F.map (map g)
    exact F.map_comp (map f) (map g)

/-- Native identity transport preserves a noncounital comonoid, with the
identity carrier map and the actual identity inverse tensor comparison. -/
def transportIdIso : transport (𝟭 C) ≅ 𝟭 (Noncounital C) :=
  NatIso.ofComponents (fun B => by
    change transportObj (𝟭 C) B ≅ B
    let e : (transportObj (𝟭 C) B).obj.V ≅ B.obj.V := eqToIso (by rfl)
    refine (coassociativeObjects C).isoMk
      (Endofunctor.Coalgebra.isoMk (V₀ := (transportObj (𝟭 C) B).obj)
        (V₁ := B.obj) e ?_)
    change (comul B ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _ ≫ comul B
    simp only [id_tensorHom_id, Category.comp_id, Category.id_comp]) (by
      intro B B' f
      apply ObjectProperty.hom_ext
      apply Endofunctor.Coalgebra.ext
      change map f ≫ 𝟙 _ = 𝟙 _ ≫ map f
      rw [Category.comp_id, Category.id_comp])

variable {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  (G : D ⥤ E) [G.OplaxMonoidal]

/-- Noncounital transport through a composite agrees naturally with iterated
transport. The identity carrier map is compatible by actual inverse tensor composition. -/
def transportCompIso : transport (F ⋙ G) ≅ transport F ⋙ transport G :=
  NatIso.ofComponents (fun B => by
    change transportObj (F ⋙ G) B ≅ transportObj G (transportObj F B)
    let e : (transportObj (F ⋙ G) B).obj.V ≅
        (transportObj G (transportObj F B)).obj.V :=
      eqToIso (by rfl)
    refine (coassociativeObjects E).isoMk
      (Endofunctor.Coalgebra.isoMk (V₀ := (transportObj (F ⋙ G) B).obj)
        (V₁ := (transportObj G (transportObj F B)).obj) e ?_)
    change (G.map (F.map (comul B)) ≫
        (G.map (Functor.OplaxMonoidal.δ F _ _) ≫
          Functor.OplaxMonoidal.δ G _ _)) ≫ (𝟙 _ ⊗ₘ 𝟙 _) =
      𝟙 _ ≫ (G.map (F.map (comul B) ≫ Functor.OplaxMonoidal.δ F _ _) ≫
        Functor.OplaxMonoidal.δ G _ _)
    simp only [G.map_comp, id_tensorHom_id, Category.comp_id,
      Category.id_comp, Category.assoc]) (by
      intro B B' f
      apply ObjectProperty.hom_ext
      apply Endofunctor.Coalgebra.ext
      change G.map (F.map (map f)) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map (map f))
      rw [Category.comp_id, Category.id_comp])

end Noncounital

namespace Reduction

attribute [local instance] ComonObj.instTensorUnit

local instance reducedTransportUnderHom_isComonHom {K : Type*} [Category.{v} K]
    [MonoidalCategory K] (A : Coaugmented K) :
    IsComonHom (show 𝟙_ K ⟶ A.right.X from A.hom.hom) :=
  A.hom.isComonHom_hom

variable (F : C ⥤ D) [F.Monoidal]

/-- The strong monoidal unit comparison is an actual isomorphism of the native
standard unit comonoid with its image comonoid. -/
def unitComonIso : Comon.trivial D ≅ (F.mapComon).obj (Comon.trivial C) :=
  Comon.mkIso (Functor.Monoidal.εIso F) (by
    change Functor.LaxMonoidal.ε F ≫
      (F.map (𝟙 (𝟙_ C)) ≫ Functor.OplaxMonoidal.η F) = 𝟙 (𝟙_ D)
    rw [F.map_id, Category.id_comp, Functor.Monoidal.ε_η]) (by
    change Functor.LaxMonoidal.ε F ≫ F.map (λ_ (𝟙_ C)).inv ≫
      Functor.OplaxMonoidal.δ F (𝟙_ C) (𝟙_ C) =
        (λ_ (𝟙_ D)).inv ≫
          (Functor.LaxMonoidal.ε F ⊗ₘ Functor.LaxMonoidal.ε F)
    rw [Functor.Monoidal.map_leftUnitor_inv]
    simp only [Category.assoc]
    rw [Functor.Monoidal.μ_δ, Category.comp_id,
      leftUnitor_inv_naturality_assoc, ← tensorHom_def'])

/-- A strong monoidal functor acts on actual coaugmented comonoids by native
comonoid transport and native change of the under-category base object. -/
def transport : Coaugmented C ⥤ Coaugmented D :=
  Under.post (X := Comon.trivial C) F.mapComon ⋙ Under.map (unitComonIso F).hom

/-- The transported point is exactly the already public primitive point formula. -/
theorem transport_point (A : Coaugmented C) :
    ((transport F).obj A).hom.hom = primitivePoint F A.hom.hom := rfl

/-- Coaugmentation transport through the identity is naturally the original
pointed comonoid. The unit, counit and coproduct identity comparisons are explicit. -/
def transportIdIso : transport (𝟭 C) ≅ 𝟭 (Coaugmented C) :=
  NatIso.ofComponents (fun A =>
    Under.isoMk (Comon.mkIso (Iso.refl A.right.X) (by
      change 𝟙 _ ≫ ε[A.right.X] = ε[A.right.X] ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]) (by
      change 𝟙 _ ≫ Δ[A.right.X] = (Δ[A.right.X] ≫ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      simp only [id_tensorHom_id, Category.comp_id, Category.id_comp])) (by
        apply Comon.ext
        change (𝟙 _ ≫ A.hom.hom) ≫ 𝟙 _ = A.hom.hom
        rw [Category.id_comp, Category.comp_id])) (by
      intro A B f
      apply Under.UnderMorphism.ext
      apply Comon.ext
      change f.right.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.right.hom
      rw [Category.comp_id, Category.id_comp])

section Composition

variable {E : Type u''} [Category.{v''} E] [MonoidalCategory E]
  (G : D ⥤ E) [G.Monoidal]

/-- Coaugmentation transport through a composite agrees naturally with
iterated transport. The identity carrier isomorphism uses the actual composite
unit, counit and inverse tensor formulas, including their association of maps. -/
def transportCompIso : transport (F ⋙ G) ≅ transport F ⋙ transport G :=
  NatIso.ofComponents (fun A =>
    Under.isoMk (Comon.mkIso (Iso.refl (G.obj (F.obj A.right.X))) (by
      change 𝟙 _ ≫ (G.map (F.map ε[A.right.X] ≫ Functor.OplaxMonoidal.η F) ≫
          Functor.OplaxMonoidal.η G) =
        G.map (F.map ε[A.right.X]) ≫
          (G.map (Functor.OplaxMonoidal.η F) ≫ Functor.OplaxMonoidal.η G)
      simp only [G.map_comp, Category.assoc, Category.id_comp]) (by
      change 𝟙 _ ≫ (G.map (F.map Δ[A.right.X] ≫
          Functor.OplaxMonoidal.δ F _ _) ≫ Functor.OplaxMonoidal.δ G _ _) =
        (G.map (F.map Δ[A.right.X]) ≫
          (G.map (Functor.OplaxMonoidal.δ F _ _) ≫
            Functor.OplaxMonoidal.δ G _ _)) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
      simp only [G.map_comp, id_tensorHom_id, Category.comp_id,
        Category.id_comp, Category.assoc])) (by
        apply Comon.ext
        change ((Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F)) ≫
            G.map (F.map A.hom.hom)) ≫ 𝟙 _ =
          Functor.LaxMonoidal.ε G ≫
            G.map (Functor.LaxMonoidal.ε F ≫ F.map A.hom.hom)
        simp only [G.map_comp, Category.comp_id, Category.assoc])) (by
      intro A B f
      apply Under.UnderMorphism.ext
      apply Comon.ext
      change G.map (F.map f.right.hom) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (F.map f.right.hom)
      rw [Category.comp_id, Category.id_comp])

end Composition

variable [Preadditive C] [Preadditive D] [MonoidalPreadditive C]
  [MonoidalPreadditive D] [HasKernels C] [HasKernels D] [F.Additive]

attribute [local instance] Functor.obj.instComonObj

variable (X : C) [ComonObj X] (η : 𝟙_ C ⟶ X)

/-- The public transported primitive point is a genuine coaugmentation because
the strong monoidal unit comparison and image point are comonoid morphisms. -/
instance primitivePoint_isComonHom [IsComonHom η] :
    IsComonHom (primitivePoint F η) := by
  let point : Comon.trivial C ⟶ Comon.mk X :=
    { hom := η
      isComonHom_hom := by
        change IsComonHom η
        infer_instance }
  let imagePoint : Comon.trivial D ⟶ (F.mapComon).obj (Comon.mk X) :=
    (unitComonIso F).hom ≫ (F.mapComon).map point
  change IsComonHom imagePoint.hom
  exact imagePoint.isComonHom_hom

variable [IsComonHom η]

/-- The native image of the reduced inclusion descends to the target counit kernel. -/
def comparison : F.obj (reduced X) ⟶ reduced (F.obj X) :=
  kernel.lift ε[F.obj X] (F.map (inclusion X)) (by
    change F.map (inclusion X) ≫
      (F.map ε[X] ≫ Functor.OplaxMonoidal.η F) = 0
    rw [← Category.assoc, ← F.map_comp, inclusion_counit, F.map_zero, zero_comp])

/-- The comparison retains the actual image inclusion. -/
@[reassoc (attr := simp)]
theorem comparison_inclusion :
    comparison F X ≫ inclusion (F.obj X) = F.map (inclusion X) := kernel.lift_ι _ _ _

/-- The mapped complement projection equals the actual target projection after
comparison. Additivity transports id−εη and the strong unit equations cancel. -/
@[reassoc]
theorem projection_comparison :
    F.map (projection X η) ≫ comparison F X =
      projection (F.obj X) (primitivePoint F η) := by
  apply (cancel_mono (inclusion (F.obj X))).mp
  rw [Category.assoc, comparison_inclusion, ← F.map_comp, projection_inclusion,
    F.map_sub, F.map_id, F.map_comp, projection_inclusion]
  change 𝟙 (F.obj X) - F.map ε[X] ≫ F.map η =
    𝟙 (F.obj X) -
      (F.map ε[X] ≫ Functor.OplaxMonoidal.η F) ≫
        (Functor.LaxMonoidal.ε F ≫ F.map η)
  rw [Category.assoc, ← Category.assoc (Functor.OplaxMonoidal.η F),
    Functor.Monoidal.η_ε, Category.id_comp]

/-- The actual split maps supply the inverse of the reduced comparison.
No preservation hypothesis is imposed on the counit kernel. -/
def comparisonIso : F.obj (reduced X) ≅ reduced (F.obj X) where
  hom := comparison F X
  inv := inclusion (F.obj X) ≫ F.map (projection X η)
  hom_inv_id := by
    rw [← Category.assoc, comparison_inclusion, ← F.map_comp,
      inclusion_projection, F.map_id]
  inv_hom_id := by
    rw [Category.assoc, projection_comparison, inclusion_projection]

/-- The reduced comparison commutes with the derived reduced coproducts.
Precomposing by the image split projection reduces it to inverse tensor naturality. -/
@[reassoc]
theorem comparison_comul :
    comparison F X ≫ comul (F.obj X) (primitivePoint F η) =
      F.map (comul X η) ≫ Functor.OplaxMonoidal.δ F (reduced X) (reduced X) ≫
        (comparison F X ⊗ₘ comparison F X) := by
  have hep : Epi (F.map (projection X η)) := by
    refine ⟨fun {Y} f g h => ?_⟩
    have hi := congrArg (fun t => F.map (inclusion X) ≫ t) h
    simpa only [← Category.assoc, ← F.map_comp, inclusion_projection,
      F.map_id, Category.id_comp] using hi
  letI := hep
  apply (cancel_epi (F.map (projection X η))).mp
  rw [projection_comparison_assoc, projection_comul, ← F.map_comp_assoc,
    projection_comul, F.map_comp, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural_assoc]
  change (F.map Δ[X] ≫ Functor.OplaxMonoidal.δ F X X) ≫ _ = _
  simp only [Category.assoc, tensorHom_comp_tensorHom, projection_comparison]

/-- Reduction comparison is a morphism of the actual native noncounital coalgebras. -/
def comparisonNoncounital :
    (Noncounital.transport F).obj (toNoncounital X η) ⟶
      toNoncounital (F.obj X) (primitivePoint F η) := by
  let f : ((Noncounital.transport F).obj (toNoncounital X η)).obj.V ⟶
      (toNoncounital (F.obj X) (primitivePoint F η)).obj.V := by
    change F.obj (reduced X) ⟶ reduced (F.obj X)
    exact comparison F X
  refine ObjectProperty.homMk { f := f, h := ?_ }
  change (F.map (comul X η) ≫ Functor.OplaxMonoidal.δ F (reduced X) (reduced X)) ≫
      (comparison F X ⊗ₘ comparison F X) =
    comparison F X ≫ comul (F.obj X) (primitivePoint F η)
  simpa only [Category.assoc] using (comparison_comul F X η).symm

/-- The reduced carrier isomorphism is an isomorphism of noncounital comonoids. -/
def comparisonNoncounitalIso :
    (Noncounital.transport F).obj (toNoncounital X η) ≅
      toNoncounital (F.obj X) (primitivePoint F η) := by
  let e : ((Noncounital.transport F).obj (toNoncounital X η)).obj.V ≅
      (toNoncounital (F.obj X) (primitivePoint F η)).obj.V := by
    change F.obj (reduced X) ≅ reduced (F.obj X)
    exact comparisonIso F X η
  refine (coassociativeObjects D).isoMk (Endofunctor.Coalgebra.isoMk e ?_)
  exact (comparisonNoncounital F X η).hom.h

variable {X η} {Y : C} [ComonObj Y] (η' : 𝟙_ C ⟶ Y) [IsComonHom η']

/-- The canonical reduced comparison is natural for actual comonoid maps.
The comparison map depends only on counits; point preservation is not needed here. -/
@[reassoc]
theorem comparison_naturality (f : X ⟶ Y) [IsComonHom f] :
    F.map (map f) ≫ comparison F Y = comparison F X ≫ map (F.map f) := by
  apply (cancel_mono (inclusion (F.obj Y))).mp
  rw [Category.assoc, comparison_inclusion, ← F.map_comp, map_inclusion,
    F.map_comp, Category.assoc, map_inclusion, ← Category.assoc, comparison_inclusion]

/-- The actual reduced noncounital comparisons form a natural isomorphism
between transport after reduction and reduction after coaugmented transport. -/
def transportIso :
    functor ⋙ Noncounital.transport F ≅ transport F ⋙ functor :=
  NatIso.ofComponents
    (fun A => comparisonNoncounitalIso F A.right.X A.hom.hom) (by
      intro A B f
      apply ObjectProperty.hom_ext
      apply Endofunctor.Coalgebra.ext
      exact comparison_naturality F f.right.hom)

/-- Identity comparison agrees with the actual identity transport isomorphisms.
The point and coproduct dictionaries are compared by native comonoid isomorphisms. -/
theorem comparison_identity (A : Coaugmented C) :
    comparisonNoncounital (𝟭 C) A.right.X A.hom.hom ≫
        functor.map ((transportIdIso (C := C)).hom.app A) =
      (Noncounital.transportIdIso (C := C)).hom.app (functor.obj A) := by
  apply ObjectProperty.hom_ext
  apply Endofunctor.Coalgebra.ext
  apply (cancel_mono (inclusion A.right.X)).mp
  let source : Comon C := ((transport (𝟭 C)).obj A).right
  let f : source ⟶ A.right := ((transportIdIso (C := C)).hom.app A).right
  let sourceKernel := @reduced C _ _ _ _ source.X source.comon
  let sourceInclusion : sourceKernel ⟶ source.X :=
    @inclusion C _ _ _ _ source.X source.comon
  let targetInclusion : reduced A.right.X ⟶ A.right.X := inclusion A.right.X
  let reducedMap : sourceKernel ⟶ reduced A.right.X :=
    @map C _ _ _ _ source.X A.right.X source.comon A.right.comon f.hom f.isComonHom_hom
  let compare : reduced A.right.X ⟶ sourceKernel := comparison (𝟭 C) A.right.X
  have hMap : reducedMap ≫ targetInclusion = sourceInclusion ≫ f.hom :=
    @map_inclusion C _ _ _ _ source.X A.right.X source.comon A.right.comon
      f.hom f.isComonHom_hom
  have hCompare : compare ≫ sourceInclusion = targetInclusion :=
    comparison_inclusion (𝟭 C) A.right.X
  change (compare ≫ reducedMap) ≫ targetInclusion = 𝟙 _ ≫ targetInclusion
  calc
    (compare ≫ reducedMap) ≫ targetInclusion =
        compare ≫ (reducedMap ≫ targetInclusion) :=
      Category.assoc compare reducedMap targetInclusion
    _ = compare ≫ (sourceInclusion ≫ f.hom) :=
      congrArg (fun k : sourceKernel ⟶ A.right.X => compare ≫ k) hMap
    _ = (compare ≫ sourceInclusion) ≫ f.hom := (Category.assoc compare sourceInclusion f.hom).symm
    _ = targetInclusion ≫ f.hom :=
      congrArg (fun k : reduced A.right.X ⟶ source.X => k ≫ f.hom) hCompare
    _ = 𝟙 _ ≫ targetInclusion := by
      change targetInclusion ≫ 𝟙 A.right.X = 𝟙 _ ≫ targetInclusion
      exact (Category.comp_id targetInclusion).trans (Category.id_comp targetInclusion).symm

section ComparisonComposition

variable {E : Type u''} [Category.{v''} E] [Preadditive E]
  [MonoidalCategory E] [MonoidalPreadditive E] [HasKernels E]
  (G : D ⥤ E) [G.Additive] [G.Monoidal]

/-- Reduction comparison through a composite is the iterated comparison after
the actual noncounital and coaugmentation composition isomorphisms. The carrier
identity maps are explicit; no comparison compatibility is supplied as input. -/
theorem comparison_composition (A : Coaugmented C) :
    comparisonNoncounital (F ⋙ G) A.right.X A.hom.hom ≫
        functor.map ((transportCompIso F G).hom.app A) =
      (Noncounital.transportCompIso F G).hom.app (functor.obj A) ≫
        (Noncounital.transport G).map (comparisonNoncounital F A.right.X A.hom.hom) ≫
          comparisonNoncounital G ((transport F).obj A).right.X
            ((transport F).obj A).hom.hom := by
  apply ObjectProperty.hom_ext
  apply Endofunctor.Coalgebra.ext
  apply (cancel_mono (inclusion ((transport G).obj ((transport F).obj A)).right.X)).mp
  let source : Comon E := ((transport (F ⋙ G)).obj A).right
  let target : Comon E := ((transport G).obj ((transport F).obj A)).right
  let f : source ⟶ target := ((transportCompIso F G).hom.app A).right
  let sourceKernel := @reduced E _ _ _ _ source.X source.comon
  let targetKernel := @reduced E _ _ _ _ target.X target.comon
  let sourceInclusion : sourceKernel ⟶ source.X :=
    @inclusion E _ _ _ _ source.X source.comon
  let targetInclusion : targetKernel ⟶ target.X :=
    @inclusion E _ _ _ _ target.X target.comon
  let reducedMap : sourceKernel ⟶ targetKernel :=
    @map E _ _ _ _ source.X target.X source.comon target.comon f.hom f.isComonHom_hom
  let domain := G.obj (F.obj (reduced A.right.X))
  let intermediate := ((transport F).obj A).right.X
  let intermediateKernel := reduced ((transport F).obj A).right.X
  let intermediateInclusion : intermediateKernel ⟶ intermediate :=
    inclusion ((transport F).obj A).right.X
  let compareF : F.obj (reduced A.right.X) ⟶ intermediateKernel := comparison F A.right.X
  let compareSource : domain ⟶ sourceKernel := comparison (F ⋙ G) A.right.X
  let compareTarget : G.obj intermediateKernel ⟶ targetKernel :=
    comparison G ((transport F).obj A).right.X
  let imageCompareF : domain ⟶ G.obj intermediateKernel := G.map compareF
  let imageIntermediateInclusion : G.obj intermediateKernel ⟶ target.X := G.map intermediateInclusion
  let firstImageInclusion : F.obj (reduced A.right.X) ⟶ intermediate := F.map (inclusion A.right.X)
  let imageInclusionSource : domain ⟶ source.X := G.map firstImageInclusion
  let imageInclusionTarget : domain ⟶ target.X := G.map firstImageInclusion
  have hMap : reducedMap ≫ targetInclusion = sourceInclusion ≫ f.hom :=
    @map_inclusion E _ _ _ _ source.X target.X source.comon target.comon
      f.hom f.isComonHom_hom
  have hCompareSource : compareSource ≫ sourceInclusion = imageInclusionSource :=
    comparison_inclusion (F ⋙ G) A.right.X
  have hCompareTarget : compareTarget ≫ targetInclusion = imageIntermediateInclusion :=
    comparison_inclusion G ((transport F).obj A).right.X
  have hCompareF : compareF ≫ intermediateInclusion = firstImageInclusion :=
    comparison_inclusion F A.right.X
  let mappedComposite : domain ⟶ target.X := G.map (compareF ≫ intermediateInclusion)
  have hMappedInclusion : mappedComposite = imageInclusionTarget :=
    congrArg (fun k : F.obj (reduced A.right.X) ⟶ intermediate =>
      (G.map k : domain ⟶ target.X)) hCompareF
  have hMappedComp : mappedComposite = imageCompareF ≫ imageIntermediateInclusion :=
    G.map_comp compareF intermediateInclusion
  have hImageInclusion : imageInclusionTarget = imageCompareF ≫ imageIntermediateInclusion :=
    Eq.trans hMappedInclusion.symm hMappedComp
  change (compareSource ≫ reducedMap) ≫ targetInclusion =
    (𝟙 domain ≫ imageCompareF ≫ compareTarget) ≫ targetInclusion
  calc
    (compareSource ≫ reducedMap) ≫ targetInclusion =
        compareSource ≫ (reducedMap ≫ targetInclusion) :=
      Category.assoc compareSource reducedMap targetInclusion
    _ = compareSource ≫ (sourceInclusion ≫ f.hom) :=
      congrArg (fun k : sourceKernel ⟶ target.X => compareSource ≫ k) hMap
    _ = (compareSource ≫ sourceInclusion) ≫ f.hom :=
      (Category.assoc compareSource sourceInclusion f.hom).symm
    _ = imageInclusionSource ≫ f.hom :=
      congrArg (fun k : domain ⟶ source.X => k ≫ f.hom) hCompareSource
    _ = imageInclusionTarget := by
      change imageInclusionSource ≫ 𝟙 source.X = imageInclusionSource
      exact Category.comp_id imageInclusionSource
    _ = imageCompareF ≫ imageIntermediateInclusion := hImageInclusion
    _ = imageCompareF ≫ (compareTarget ≫ targetInclusion) :=
      congrArg (fun k : G.obj intermediateKernel ⟶ target.X => imageCompareF ≫ k)
        hCompareTarget.symm
    _ = (imageCompareF ≫ compareTarget) ≫ targetInclusion :=
      (Category.assoc imageCompareF compareTarget targetInclusion).symm
    _ = (𝟙 domain ≫ imageCompareF ≫ compareTarget) ≫ targetInclusion :=
      congrArg (fun k : domain ⟶ targetKernel => k ≫ targetInclusion)
        (Category.id_comp (imageCompareF ≫ compareTarget)).symm

end ComparisonComposition

end Reduction

end CategoryTheory.ComonObj
