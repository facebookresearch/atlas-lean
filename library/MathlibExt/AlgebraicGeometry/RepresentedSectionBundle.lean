/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SectionStackDescent

/-!
# Vector bundles representing prescribed module sections

The affine comparison uses evaluation at the identity. On arbitrary scheme fibres,
the map to the section space remembers both the base map and the chosen section.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AlgebraicGeometry.StackVectorBundles

open CategoryTheory CategoryTheory.Limits Opposite
open StackCycleGeometry StackFibreModels StackAffineModules

variable {S : Scheme.{0}} {X : Stack S}

namespace Sections

variable {M : FPModule X} {r : ℕ} (h : HasConstantRank M r)

private abbrev P := totalMap (bundleProjection h)

private abbrev value (a : Total (sectionStack h)) : Sections M ((P h).obj a) := a.fiber.val

private def attach (a : Total X) (s : Sections M a) : Total (sectionStack h) :=
  ⟨a.base, (⟨a.fiber, s⟩ : Pair M a.base)⟩

variable {a b : Total (sectionStack h)}

/-- Compute the total projection of an arrow of pairs using
`Pseudofunctor.CoGrothendieck.Hom.ext` on its base and fibre components. -/
private lemma proj_eq (f : a ⟶ b) :
    (P h).map f =
      (⟨f.base, f.fiber.val⟩ : Pseudofunctor.CoGrothendieck.Hom ((P h).obj a) ((P h).obj b)) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by rfl) ?_
  change f.fiber.val ≫ 𝟙 _ = f.fiber.val ≫ eqToHom _
  rfl

private lemma section_eq (f : a ⟶ b) : res ((P h).map f) (value h b) = value h a := by
  rw [proj_eq]
  erw [← vert_cart (X := X) (x := b.fiber.obj) f.base f.fiber.val, res_comp]
  exact f.fiber.property

private lemma lift (f : (P h).obj a ⟶ (P h).obj b) (w : res f (value h b) = value h a) :
    ∃ g : a ⟶ b, (P h).map g = f := by
  have he : vert (X := X) f.fiber ≫ cart f.base b.fiber.obj = f := vert_cart f.base f.fiber
  rw [← he, res_comp] at w
  let g : a ⟶ b := ⟨f.base, ⟨f.fiber, w⟩⟩
  exact ⟨g, proj_eq h g⟩

private lemma faithful (f g : a ⟶ b) (w : (P h).map f = (P h).map g) : f = g := by
  obtain ⟨k, u⟩ := f
  obtain ⟨l, v⟩ := g
  have e : k = l := congrArg (fun m => m.base) w
  subst l
  rw [proj_eq, proj_eq] at w
  have he : u.val = v.val := by
    have hw := Pseudofunctor.CoGrothendieck.Hom.congr w
    exact hw.trans (Category.comp_id _)
  rw [show u = v from Subtype.ext he]

private abbrev basePoint (a : AffinePoint (sectionStack h)) : AffinePoint X :=
  (affineMap (bundleProjection h)).obj a

private abbrev atPoint (a : AffinePoint (sectionStack h)) :=
  eval M (basePoint h a) (value h a.obj)

private def compare : AffinePoint (sectionStack h) ⥤ (sectionPresheaf M).Elementsᵒᵖ where
  obj a := op ((sectionPresheaf M).elementsMk (op (basePoint h a)) (atPoint h a))
  map {a b} k := (Functor.Elements.homMk ((affineMap (bundleProjection h)).map k).op (by
    change M.presheaf.restrictₛₗ _ (atPoint h b) = atPoint h a
    unfold atPoint
    rw [← eval_res]
    exact congrArg (eval M _) (section_eq h k.hom))).op
  map_id a := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    exact congrArg Quiver.Hom.op ((affineMap (bundleProjection h)).map_id a)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    exact congrArg Quiver.Hom.op ((affineMap (bundleProjection h)).map_comp f g)

private theorem compare_equiv : (compare h).IsEquivalence := by
  constructor
  · constructor
    intro a b f g e
    apply ObjectProperty.hom_ext
    exact faithful h f.hom g.hom (congrArg (fun k => k.unop.hom.unop.hom) e)
  · constructor
    intro a b k
    let f : basePoint h a ⟶ basePoint h b := k.unop.hom.unop
    have e : res f.hom (value h b.obj) = value h a.obj := by
      apply (eval M (basePoint h a)).injective
      rw [eval_res f]
      exact k.unop.map_val
    obtain ⟨g, hg⟩ := lift h (a := a.obj) (b := b.obj) f.hom e
    refine ⟨ObjectProperty.homMk g, Quiver.Hom.unop_inj (Functor.Elements.hom_ext ?_)⟩
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact hg
  · constructor
    intro c
    let a := c.unop.obj.unop
    let s := (eval M a).symm c.unop.val
    let b : AffinePoint (sectionStack h) := ⟨attach h a.obj s, a.property⟩
    refine ⟨b, ⟨(Functor.Elements.isoMk (x := c.unop) (y := ((compare h).obj b).unop)
      (Iso.refl _) ?_).op⟩⟩
    change (sectionPresheaf M).map (𝟙 _) c.unop.val = eval M a s
    erw [(sectionPresheaf M).map_id]
    exact ((eval M a).apply_symm_apply _).symm

variable {T : Over S} {x : X.Fibre T} (A : Representation M (point T x))

private def fibreCoord (a : FibreCategory (bundleProjection h) T x) :
    a.left.base.left ⟶ A.space := A.coord a.hom (value h a.left)

/-- The fibre coordinate lies over its structural map by `Representation.over`. -/
private theorem fibreCoord_proj (a : FibreCategory (bundleProjection h) T x) :
    fibreCoord h A a ≫ A.proj = a.hom.base.left := A.over _ _

private def fibreFunctor : FibreCategory (bundleProjection h) T x ⥤ Over A.space where
  obj a := Over.mk (fibreCoord h A a)
  map {a b} k := Over.homMk k.left.base.left (by
    change ((P h).map k.left).base.left ≫ A.coord b.hom (value h b.left) = _
    rw [A.natural, section_eq, show (P h).map k.left ≫ b.hom = a.hom from k.w]
    rfl)
  map_id a := rfl
  map_comp k l := rfl

private theorem fibre_equiv : (fibreFunctor h A).IsEquivalence := by
  constructor
  · constructor
    intro a b k l e
    have eh := congrArg Over.Hom.left e
    have eq : ((P h).map k.left).base.left = ((P h).map l.left).base.left :=
      eh
    have w : ((P h).map l.left).base.left ≫ b.hom.base.left = a.hom.base.left :=
      congrArg (fun m => m.base.left) l.w
    have he := (factor a.hom b.hom _ w).unique
      (y₁ := (P h).map k.left) (y₂ := (P h).map l.left) ⟨eq, k.w⟩ ⟨rfl, l.w⟩
    apply CostructuredArrow.hom_ext
    exact faithful h _ _ he
  · constructor
    intro a b k
    have e : k.left ≫ fibreCoord h A b = fibreCoord h A a := Over.w k
    have w : k.left ≫ b.hom.base.left = a.hom.base.left := by
      rw [← fibreCoord_proj h A b, ← Category.assoc, e, fibreCoord_proj]
    obtain ⟨f, ⟨hf, hw⟩, _⟩ := factor a.hom b.hom k.left w
    have hs : res f (value h b.left) = value h a.left := by
      apply A.inj a.hom
      have p := A.natural f b.hom (value h b.left)
      rw [hf, hw] at p
      exact p.symm.trans e
    obtain ⟨l, hl⟩ := lift h (a := a.left) (b := b.left) f hs
    let m : a ⟶ b := CostructuredArrow.homMk l (by
      change (P h).map l ≫ b.hom = a.hom
      rw [hl, hw])
    exact ⟨m, Over.OverMorphism.ext ((congrArg (fun r => r.base.left) hl).trans hf)⟩
  · constructor
    intro b
    let f := arrow (point T x) (b.hom ≫ A.proj)
    obtain ⟨s, hs⟩ := A.surj f b.hom rfl
    let a : FibreCategory (bundleProjection h) T x := CostructuredArrow.mk
      (Y := attach h _ s) f
    refine ⟨a, ⟨Over.isoMk (Iso.refl b.left) ?_⟩⟩
    exact (Category.id_comp b.hom).trans hs.symm

private def model : SchemeFibreModel (bundleProjection h) T x where
  scheme := Over.mk A.proj
  comparison := let _ := fibre_equiv h A; (fibreFunctor h A).asEquivalence
  overBase := NatIso.ofComponents (fun a => Over.isoMk (Iso.refl a.left.base.left)
    ((Category.id_comp _).trans (fibreCoord_proj h A a).symm)) (fun {a b} k => by
      apply Over.OverMorphism.ext
      exact (Category.comp_id k.left.base.left).trans (Category.id_comp _).symm)

/-- A finitely presented cartesian module of constant finite rank on the affine points of
a stack over a small scheme is realized by a vector bundle of that rank, with the original
module of sections. -/
public def representedBundle (M : FPModule X) {r : ℕ} (h : HasConstantRank M r) :
    {E : VectorBundle X // E.rank = r ∧ E.module.val = M} :=
  ⟨{ rank := r
     module := ⟨M, h⟩
     total := sectionStack h
     projection := bundleProjection h
     comparison := let _ := compare_equiv h; (compare h).asEquivalence
     overBase := Iso.refl _
     fibres := fun T x => model h (sectionSpace h (point T x)) }, rfl, rfl⟩

end Sections
end AlgebraicGeometry.StackVectorBundles
