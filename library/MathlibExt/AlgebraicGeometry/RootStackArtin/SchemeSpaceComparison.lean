/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralStackGeometry

/-!
# Schemes as algebraic spaces in a relative stack atlas

Present a scheme by its identity relation and identify its relative presheaf with the lifted
Yoneda presheaf. This permits both atlas conditions to be checked using ordinary schemes over
each test scheme.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace SchemeSpaceComparison
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open EtaleSpacePresentations GeneralStackGeometry
universe u

/-- The presentation of a scheme by its identity relation. -/
def presentation (Y : Scheme.{u}) : EtaleEquivalencePresentation where
  U := Y
  R := Y
  source := 𝟙 Y
  target := 𝟙 Y
  source_etale := inferInstance
  target_etale := inferInstance
  relation_mono := by
    constructor
    intro Z f g h
    simpa using h =≫ Limits.prod.fst
  equivalence T := by
    have rel (f g : T ⟶ Y) : schemeRelation (𝟙 Y) (𝟙 Y) T f g ↔ f = g := by
      constructor
      · rintro ⟨a, h, k⟩
        exact h.symm.trans k
      · rintro rfl
        exact ⟨f, Category.comp_id _, Category.comp_id _⟩
    exact ⟨fun f ↦ (rel f f).2 rfl, fun h ↦ (rel _ _).2 ((rel _ _).1 h).symm,
      fun h k ↦ (rel _ _).2 (((rel _ _).1 h).trans ((rel _ _).1 k))⟩

/-- The quotient by the identity relation is the represented fppf sheaf. -/
def quotientIso (Y : Scheme.{u}) : represented.obj Y ≅ quotientSheaf (presentation Y) := by
  have iso : IsIso (atlas (presentation Y)) :=
    coequalizer.π_of_eq (f := represented.map (𝟙 Y)) rfl
  exact @asIso _ _ _ _ (atlas (presentation Y)) iso

/-- A scheme over the test scheme regarded as an algebraic space over it. -/
def space {T : Scheme.{u}} (P : Over T) : AlgebraicSpaceOver T :=
  ⟨presentation P.left, (quotientIso P.left).inv ≫ represented.map P.hom⟩

/-- The structural map is its own chart. -/
def chart {T : Scheme.{u}} (P : Over T) : (space P).Chart where
  map := P.hom
  normalization := (quotientIso P.left).hom_inv_id_assoc (represented.map P.hom)

/-- The relative presheaf of the trivial presentation has exactly the ordinary points over T. -/
def fibreEquiv {T : Scheme.{u}} (P V : Over T) :
    ULift.{u + 1} (V ⟶ P) ≃ (space P).relativePresheaf.obj (op V) := by
  let q := ((sheafToPresheaf _ _).mapIso (quotientIso P.left)).app (op V.left)
  let h (x : (space P).relativePresheaf.obj (op V)) : (q.inv x.val).down ≫ P.hom = V.hom :=
    congrArg ULift.down x.property
  exact {
    toFun := fun f ↦ ⟨q.hom (ULift.up f.down.left), by
      change ULift.up ((q.inv (q.hom (ULift.up f.down.left))).down ≫ P.hom) = _
      rw [Iso.hom_inv_id_apply, Over.w]⟩
    invFun := fun x ↦ ULift.up (Over.homMk ((q.inv x.val).down) (h x))
    left_inv := fun f ↦ by
      apply ULift.ext
      apply Over.OverMorphism.ext
      change (q.inv (q.hom (ULift.up f.down.left))).down = _
      rw [Iso.hom_inv_id_apply]
    right_inv := fun x ↦ Subtype.ext (q.inv_hom_id_apply x.val) }

/-- The comparison with relative Yoneda is natural on all test schemes. -/
def spaceIso {T : Scheme.{u}} (P : Over T) :
    yoneda.obj P ⋙ uliftFunctor.{u + 1, u} ≅ (space P).relativePresheaf := by
  refine NatIso.ofComponents (fun V ↦ (fibreEquiv P V.unop).toIso) ?_
  intro V W a
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  let t : (represented.obj P.left).obj.obj (op V.unop.left) := ULift.up x.down.left
  have h := ConcreteCategory.congr_hom ((quotientIso P.left).hom.hom.naturality a.unop.left.op) t
  exact h

/-- A representing scheme on the iterated slice gives a presentation in the precise universe
and category used by the relative-stack atlas and diagonal. -/
def iteratedSpaceIso {S : Scheme.{u}} {T : Over S} (P : Over T) :
    yoneda.obj P ⋙ uliftFunctor.{u + 1, u} ≅
      relativeSpacePresheaf T (space (T.iteratedSliceForward.obj P)) := by
  let H := T.iteratedSliceForward
  let i : yoneda.obj P ⋙ uliftFunctor.{u + 1, u} ≅
      H.op ⋙ (yoneda.obj (H.obj P) ⋙ uliftFunctor.{u + 1, u}) :=
    NatIso.ofComponents (fun V ↦ (Equiv.ulift.trans
      ((T.iteratedSliceEquiv.fullyFaithfulFunctor.homEquiv (X := V.unop) (Y := P)).trans
        Equiv.ulift.symm)).toIso) (by
        intro V W f
        apply ConcreteCategory.hom_ext
        intro x
        exact congrArg ULift.up (H.map_comp f.unop x.down))
  exact i ≪≫ Functor.isoWhiskerLeft H.op (spaceIso (H.obj P))

/-- In the scheme-representable case one can work with ordinary relative Yoneda throughout. -/
theorem artin_of_schemes {S : Scheme.{u}} (F : RelativeStack S)
    (diagonal : ∀ (T : Over S) (x y : F.Fibre T), (F.toPseudofunctor.presheafHom x
      y).IsRepresentable)
    (U : Over S) (x : F.Fibre U)
    (fibres : ∀ (T : Over S) (y : F.Fibre T), ∃ P : Over T,
      Nonempty ((pointComparisonPresheaf F.toPseudofunctor x y).RepresentableBy P) ∧
        Smooth P.hom.left ∧ Surjective P.hom.left) : F.IsArtinStack := by
  constructor
  · intro T y z
    obtain ⟨P, ⟨rep⟩⟩ := diagonal T y z
    exact ⟨space (T.iteratedSliceForward.obj P), ⟨(iteratedSpaceIso P).symm ≪≫
      Functor.isoWhiskerRight (Functor.representableByEquiv rep) _⟩⟩
  · choose P rep sm surj using fibres
    exact ⟨{
      U := U
      point := x
      baseChange := fun T y ↦ space (T.iteratedSliceForward.obj (P T y))
      comparison := fun T y ↦ (iteratedSpaceIso (P T y)).symm ≪≫
        Functor.isoWhiskerRight (Functor.representableByEquiv (rep T y).some) _
      surjective := fun T y ↦ ⟨chart _, surj T y⟩
      smooth := fun T y ↦ ⟨chart _, sm T y⟩ }⟩

end SchemeSpaceComparison
end AlgebraicGeometry.RootStackArtin
