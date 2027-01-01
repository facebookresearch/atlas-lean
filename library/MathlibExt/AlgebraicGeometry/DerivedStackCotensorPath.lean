/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
public import MathlibExt.AlgebraicTopology.IntervalCotensor
public import MathlibExt.AlgebraicGeometry.SimplicialKanPathModel
import MathlibExt.AlgebraicTopology.RealizedCylinderExtension

/-!
# The interval cotensor path model of a derived stack

Let `F` be an injectively fibrant prestack over a commutative ring. Consider a commutative
square against the two endpoint evaluations of its interval cotensor. Suppose the left map
is objectwise a monomorphism and induces a weak homotopy equivalence on each realization.
The square gives compatible maps to `F` on the side and both ends of a cylinder. The comparison
to the full cylinder has the same two properties as the left map, so there exists a natural
extension to the cylinder. Currying it gives a lift in the square.

For a derived stack with a fixed algebra replacement functor, the values are Kan complexes.
Each component therefore uses the constant paths and endpoint fibration of the Kan path model.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open SSet.IntervalCylinder
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicGeometry.DerivedStackFibreModels

variable {k : Type u} [CommRing k] {A B F : Prestack k} (i : A ⟶ B)

private def cornerMap {U V : SAlg k} (f : U ⟶ V) :
    (corner (i.app U)).pt ⟶ (corner (i.app V)).pt :=
  glue (i.app U) (Δ[1] ◁ A.map f ≫ (corner (i.app V)).inl)
    (fun t ↦ B.map f ≫ cap (i.app V) t) (by
      intro t
      rw [face_naturality_assoc, face_inl, ← Category.assoc, i.naturality, Category.assoc])

private abbrev corners : Prestack k where
  obj U := (corner (i.app U)).pt
  map f := cornerMap i f
  map_id U := by
    apply SSet.IntervalCylinder.hom_ext
    · rw [cornerMap, inl_glue, A.map_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
    · intro b
      rw [cornerMap, cap_glue, B.map_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply SSet.IntervalCylinder.hom_ext
    · rw [cornerMap, cornerMap, cornerMap, inl_glue, inl_glue_assoc, Category.assoc, inl_glue,
        A.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    · intro b
      rw [cornerMap, cornerMap, cornerMap, cap_glue, cap_glue_assoc, Category.assoc, cap_glue,
        B.map_comp, Category.assoc]

private def comparison : corners i ⟶ B ⋙ tensorLeft Δ[1] where
  app U := (corner (i.app U)).ι
  naturality U V f := by
    change cornerMap i f ≫ (corner (i.app V)).ι = (corner (i.app U)).ι ≫ Δ[1] ◁ B.map f
    apply SSet.IntervalCylinder.hom_ext
    · rw [cornerMap, inl_glue_assoc, Category.assoc, Functor.PushoutObjObj.inl_ι,
        Functor.PushoutObjObj.inl_ι_assoc]
      change Δ[1] ◁ A.map f ≫ Δ[1] ◁ i.app V = Δ[1] ◁ i.app U ≫ Δ[1] ◁ B.map f
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        i.naturality]
    · intro b
      rw [cornerMap, cap_glue_assoc, Category.assoc, cap_ι, cap_ι_assoc, face_naturality]

/-- For a prestack over a commutative ring, evaluate its interval cotensor at vertex `t`,
using `MonoidalClosed.evalAt` and `MonoidalClosed.map_comp_evalAt`. -/
@[expose] public def intervalEndpoint (F : Prestack k) (t : Fin 2) : F ⋙ ihom Δ[1] ⟶ F where
  app U := evalAt (vertex t) (F.obj U)
  naturality _ _ f := map_comp_evalAt (vertex t) (F.map f)

/-- The interval cotensor gives a natural prepath object for any prestack over a
commutative ring. -/
@[expose] public def intervalPrepath (F : Prestack k) : HomotopicalAlgebra.PrepathObject F where
  P := F ⋙ ihom Δ[1]
  p₀ := intervalEndpoint F 0
  p₁ := intervalEndpoint F 1
  ι :=
    { app U := curry (snd Δ[1] (F.obj U))
      naturality U V f := by
        change F.map f ≫ curry (snd _ _) = curry (snd _ _) ≫ (ihom Δ[1]).map (F.map f)
        rw [← curry_natural_left, ← curry_natural_right]
        rfl }
  ι_p₀ := NatTrans.ext (funext fun U ↦ SSet.FreePath.constantPath_evaluate (F.obj U) 0)
  ι_p₁ := NatTrans.ext (funext fun U ↦ SSet.FreePath.constantPath_evaluate (F.obj U) 1)

private lemma extend (hF : IsInjectivelyFibrant F)
    (hi : ∀ U, Mono (i.app U) ∧ SimplicialDerivedModels.WeakEquivalence (i.app U))
    (a : A ⟶ F ⋙ ihom Δ[1]) (g : Fin 2 → (B ⟶ F))
    (h : ∀ t, a ≫ intervalEndpoint F t = i ≫ g t) :
    ∃ l : B ⟶ F ⋙ ihom Δ[1], i ≫ l = a ∧ ∀ t, l ≫ intervalEndpoint F t = g t := by
  have w (U) (t) : face t (A.obj U) ≫ uncurry (a.app U) = i.app U ≫ (g t).app U := by
    rw [← show a.app U ≫ evalAt (vertex t) (F.obj U) = face t (A.obj U) ≫ uncurry (a.app U)
      from comp_evalAt _ _]
    exact NatTrans.congr_app (h t) U
  let m : corners i ⟶ F :=
    { app U := glue (i.app U) (uncurry (a.app U)) (fun t ↦ (g t).app U) (w U)
      naturality U V f := by
        apply SSet.IntervalCylinder.hom_ext (i.app U)
        · change (corner (i.app U)).inl ≫ cornerMap i f ≫ _ = _
          rw [cornerMap, inl_glue_assoc, Category.assoc, inl_glue, inl_glue_assoc,
            ← uncurry_natural_left, a.naturality]
          exact uncurry_natural_right _ _
        · intro b
          change cap (i.app U) b ≫ cornerMap i f ≫ _ = _
          rw [cornerMap, cap_glue_assoc, Category.assoc, cap_glue, cap_glue_assoc,
            (g b).naturality] }
  obtain ⟨p, hp⟩ := hF _ _ (comparison i) (fun U ↦ by
    have : Mono (i.app U) := (hi U).1
    have : Mono (Arrow.mk edge.{u + 1}).hom := instMonoEdge
    have : Mono (Arrow.mk (i.app U)).hom := (hi U).1
    exact ⟨inferInstanceAs (Mono (Arrow.mk edge □ Arrow.mk (i.app U)).hom),
      weakEquivalence_corner _ (hi U).2⟩) m
  let l : B ⟶ F ⋙ ihom Δ[1] :=
    { app U := curry (p.app U)
      naturality U V f := by
        change B.map f ≫ curry (p.app V) = curry (p.app U) ≫ (ihom Δ[1]).map (F.map f)
        rw [← curry_natural_left, ← curry_natural_right]
        exact congrArg curry (p.naturality f) }
  have hl (U) := curry_extension (i.app U) (a.app U) (fun t ↦ (g t).app U) (w U)
    (p.app U) (NatTrans.congr_app hp U)
  exact ⟨l, NatTrans.ext (funext fun U ↦ (hl U).1),
    fun t ↦ NatTrans.ext (funext fun U ↦ (hl U).2 t)⟩

private lemma injective (hF : IsInjectivelyFibrant F) :
    IsInjectiveFibration (prod.lift (intervalEndpoint F 0) (intervalEndpoint F 1)) := by
  intro A B i hi a b sq
  let g : Fin 2 → (B ⟶ F) := ![b ≫ prod.fst, b ≫ prod.snd]
  have w (t) : a ≫ intervalEndpoint F t = i ≫ g t := by
    fin_cases t
    · simpa only [Category.assoc, prod.lift_fst] using!
        congrArg (fun f ↦ f ≫ prod.fst) sq
    · simpa only [Category.assoc, prod.lift_snd] using!
        congrArg (fun f ↦ f ≫ prod.snd) sq
  obtain ⟨l, hl, h⟩ := extend i hF hi a g w
  exact ⟨l, hl, prod.hom_ext (by rw [Category.assoc, prod.lift_fst]; exact h 0)
    (by rw [Category.assoc, prod.lift_snd]; exact h 1)⟩

end MathlibExt.AlgebraicGeometry.DerivedStackFibreModels

/-- Construct a genuine natural path factorization of an actual stack. -/
@[expose] public def derived_stack_natural_path (k : Type u) [CommRing k]
    (Q : AlgebraReplacementFunctor k) (G : DerivedStack Q) : NaturalPathModel G where
  toPrepathObject := intervalPrepath G.functor
  diagonal_weak U := by
    have := G.kan U
    exact (simplicial_kan_path_model (G.functor.obj U)).diagonal_weak
  injective_fibration := by exact injective G.fibrant
  endpoints_fibration U := by
    have := G.kan U
    exact SSet.FreePath.endpoints_fibration (G.functor.obj U)
