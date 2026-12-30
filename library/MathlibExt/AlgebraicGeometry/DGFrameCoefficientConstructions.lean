/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits

/-!
# Tensoring the endpoints and retraction of a DG frame

Tensoring with the coefficient category defines an ordinary functor on DG categories.
Consequently it preserves the common retraction of the vertices of each simplex of the frame.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

universe v w u₁ u₂ u₃

namespace MathlibExt.DGSource

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

/-- Tensor an enriched functor with the identity of a fixed enriched category. On each Hom
object this tensors the original Hom map with the identity of the coefficient Hom object.

Sources: Kelly, *Basic Concepts*, §1.4 (symmetric monoidal case); braided case derived here. -/
def tensorWithIdentity {V : Type w} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    {X : Type u₁} {Y : Type u₂} [EnrichedCategory V X] [EnrichedCategory V Y]
    (f : EnrichedFunctor V X Y) (C : Type u₃) [EnrichedCategory V C] :
    EnrichedFunctor V (X × C) (Y × C) where
  obj p := (f.obj p.1, p.2)
  map p q := f.map p.1 q.1 ⊗ₘ 𝟙 (p.2 ⟶[V] q.2)
  map_id p := by
    rw [eId_tensor_eq_assoc, eId_tensor_eq, tensorHom_comp_tensorHom, f.map_id,
      Category.comp_id]
  map_comp p q r := by
    rw [eComp_tensor_eq_assoc, eComp_tensor_eq]
    erw [tensorμ_natural_assoc (f.map p.1 q.1) (𝟙 (p.2 ⟶[V] q.2))
      (f.map q.1 r.1) (𝟙 (q.2 ⟶[V] r.2))]
    simp only [tensorHom_comp_tensorHom, f.map_comp, id_tensorHom_id, Category.comp_id,
      Category.id_comp]

end MathlibExt.DGSource

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits

/-- For every degree of a DG frame, the vertex maps and their common retraction
induce a split retraction of envelopes with the coefficient category fixed. -/
def simplexEnvelopeRetraction {k : Type u} [CommRing k] {T : DGCat k}
    (F : DGFrame k (oppositeCategory T)) (N : ShuffleAlgebraFunctor k) (A : SAlg k)
    (n : SimplexCategory) : SimplexEnvelopeRetraction F (N := N) A n := by
  let C := coefficientCategory N A
  let H {X Y : DGCat k} (f : X ⟶ Y) : TensorMapModel f (𝟙 C) := {
    functor := tensorWithIdentity f C
    object_eq := fun _ => rfl
    map_eq := fun _ _ => Category.comp_id _ }
  let Q : DGCat k ⥤ DGCat k := {
    obj := fun X => MathlibExt.CategoryTheory.DGModelContracts.tensor X C
    map := fun f => (H f).functor
    map_id := fun X => by
      refine EnrichedFunctor.ext (Cochains k) (F := (H (𝟙 X)).functor)
        (G := 𝟙 (MathlibExt.CategoryTheory.DGModelContracts.tensor X C)) (fun _ => rfl) ?_
      intro p q
      change (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
      simp
    map_comp := fun f g => by
      refine EnrichedFunctor.ext (Cochains k) (F := (H (f ≫ g)).functor)
        (G := (H f).functor ≫ (H g).functor) (fun _ => rfl) ?_
      intro p q
      change ((f.map _ _ ≫ g.map _ _) ⊗ₘ 𝟙 _) ≫ 𝟙 _ =
        (f.map _ _ ⊗ₘ 𝟙 _) ≫ (g.map _ _ ⊗ₘ 𝟙 _)
      simp only [tensorHom_comp_tensorHom, Category.comp_id] }
  let s (i : Fin (n.len + 1)) : oppositeCategory (F.diagram.obj ⦋0⦌) ⟶
      oppositeCategory (F.diagram.obj n) :=
    EnrichedFunctor.op (V := Cochains k) (simplexEndpoint F n i)
  let r : oppositeCategory (F.diagram.obj n) ⟶ oppositeCategory (F.diagram.obj ⦋0⦌) :=
    EnrichedFunctor.op (V := Cochains k) (simplexRetraction F n)
  refine ⟨fun i => H (s i), H r, ?_⟩
  intro i
  change Q.map (s i) ≫ Q.map r = 𝟙 _
  have h : s i ≫ r = 𝟙 _ :=
    congrArg (EnrichedFunctor.op (V := Cochains k)) (simplexEndpoint_retraction F n i)
  rw [← Q.map_comp, h, Q.map_id]

end MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits

namespace WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted

open MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits

/--
The actual source endpoint and degeneracy maps induce their fixed tensor-generator envelope maps.
-/
def native_frame_envelope_retraction (k : Type u) [CommRing k]
    (T : DGCat k) (F : DGFrame k (oppositeCategory T))
    (N : ShuffleAlgebraFunctor k) (A : SAlg k) :
  FrameEnvelopeRetraction F (N := N) A :=
  let B := simplexEnvelopeRetraction F N A ⦋1⦌
  ⟨B.endpoint, B.retraction, B.commutes⟩

end WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted
