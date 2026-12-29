/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.CategoryTheory.Adhesive.PushoutProduct

/-!
# Cylinders with both ends attached

For a simplicial map `i : A ⟶ B`, a map on the cylinder on `A` and two maps on `B` glue
uniquely when they agree along `i` at both ends. The comparison with the cylinder on `B`
is the pushout product of the vertex inclusion and `i`. If `i` is mono, Mathlib's
pushout-product instance gives a monomorphism since simplicial sets form an adhesive category.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace SSet.IntervalCylinder

variable {A B X Y : SSet.{u}}

/-- The two vertices as a discrete simplicial set. -/
public abbrev vertices : SSet.{u} := (Functor.const _).obj (ULift.{u} (Fin 2))

/-- The inclusion of the two vertices into the simplicial interval. -/
@[expose] public def edge : vertices.{u} ⟶ Δ[1] where
  app n := ↾fun b ↦ (SSet.const (stdSimplex.obj₀Equiv.symm b.down) :
    (𝟙_ SSet.{u}) ⟶ Δ[1]).app n PUnit.unit
  naturality _ _ _ := rfl

/-- The two constant simplices at the endpoints are distinct in every degree. -/
public instance instMonoEdge : Mono edge.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  obtain ⟨⟨n⟩⟩ := n
  rw [mono_iff_injective]
  intro b c h
  exact ULift.ext (congrArg (fun z : (Δ[1] : SSet.{u}) _⦋n⦌ ↦ z 0) h)

/-- The copy at vertex `b` of the pair of copies of `X`. -/
private def copy (b : Fin 2) (X : SSet.{u}) : X ⟶ vertices ⊗ X where
  app _ := ↾fun x ↦ (ULift.up b, x)
  naturality _ _ _ := rfl

/-- Vertex `b` as a global element of the simplicial interval. -/
public abbrev vertex (b : Fin 2) : 𝟙_ SSet.{u} ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm b)

/-- The end of the cylinder on `X` at vertex `b`. -/
@[expose] public def face (b : Fin 2) (X : SSet.{u}) : X ⟶ Δ[1] ⊗ X :=
  lift (toUnit X ≫ vertex b) (𝟙 X)

/-- Assemble two simplicial maps on the two copies of their common domain. -/
private def pair (f : Fin 2 → (X ⟶ Y)) : vertices ⊗ X ⟶ Y where
  app n := ↾fun z ↦ (f z.1.down).app n z.2
  naturality _ _ g := by
    ext z
    exact ConcreteCategory.congr_hom ((f z.1.down).naturality g) z.2

/-- Maps from a pair of copies are determined by the two restrictions. -/
private lemma pair_ext {f g : vertices ⊗ X ⟶ Y}
    (h : ∀ b, copy b X ≫ f = copy b X ≫ g) : f = g := by
  ext n z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h z.1.down) n) z.2

/-- The pushout of the cylinder on `A` with two copies of `B` along the two copies of `A`,
using `Functor.PushoutObjObj.ofHasPushout` for the vertex inclusion and `i`. -/
public abbrev corner (i : A ⟶ B) := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) edge i

variable (i : A ⟶ B)

/-- The end of the pushout at vertex `b`. -/
public def cap (b : Fin 2) : B ⟶ (corner i).pt :=
  copy b B ≫ (corner i).inr

/-- Each cap restricts along `i` to the matching end of the side cylinder. -/
@[reassoc] public lemma face_inl (b : Fin 2) :
    face b A ≫ (corner i).inl = i ≫ cap i b := by
  exact congrArg (fun g ↦ copy b A ≫ g) (corner i).isPushout.w

/-- The pushout comparison sends each cap to the corresponding end of the cylinder. -/
@[reassoc] public lemma cap_ι (b : Fin 2) : cap i b ≫ (corner i).ι = face b B := by
  rw [cap, Category.assoc, Functor.PushoutObjObj.inr_ι]
  rfl

/-- Glue a map on the side and a map on each cap, assuming agreement on both seams. -/
public def glue (f : Δ[1] ⊗ A ⟶ X) (g : Fin 2 → (B ⟶ X))
    (h : ∀ b, face b A ≫ f = i ≫ g b) : (corner i).pt ⟶ X :=
  (corner i).isPushout.desc f (pair g) (by
    apply pair_ext
    intro b
    exact h b)

/-- When the maps agree at both ends, restricting their gluing to the side recovers `f`
by `IsPushout.inl_desc`. -/
@[reassoc] public lemma inl_glue (f : Δ[1] ⊗ A ⟶ X) (g : Fin 2 → (B ⟶ X))
    (h : ∀ b, face b A ≫ f = i ≫ g b) : (corner i).inl ≫ glue i f g h = f :=
  (corner i).isPushout.inl_desc _ _ _

/-- When the maps agree at both ends, restricting their gluing to cap `b` recovers `g b`
by `IsPushout.inr_desc`. -/
@[reassoc] public lemma cap_glue (f : Δ[1] ⊗ A ⟶ X) (g : Fin 2 → (B ⟶ X))
    (h : ∀ b, face b A ≫ f = i ≫ g b) (b : Fin 2) : cap i b ≫ glue i f g h = g b := by
  rw [cap, Category.assoc, glue, IsPushout.inr_desc]
  rfl

/-- Agreement on the side cylinder and on each cap suffices for equality. -/
public lemma hom_ext {f g : (corner i).pt ⟶ X}
    (hl : (corner i).inl ≫ f = (corner i).inl ≫ g) (hr : ∀ b, cap i b ≫ f = cap i b ≫ g) :
    f = g := by
  apply (corner i).hom_ext hl
  apply pair_ext
  exact hr

/-- The two ends are natural in the base simplicial set by
`CartesianMonoidalCategory.lift_whiskerLeft`. -/
@[reassoc] public lemma face_naturality (b : Fin 2) :
    face b A ≫ Δ[1] ◁ i = i ≫ face b B := by
  simpa only [face, comp_lift, comp_toUnit_assoc, Category.id_comp, Category.comp_id] using
    (lift_whiskerLeft (toUnit A ≫ vertex b) (𝟙 A) i)

end SSet.IntervalCylinder
