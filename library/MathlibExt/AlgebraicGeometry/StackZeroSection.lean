/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StackBundleCones
import MathlibExt.AlgebraicGeometry.FiberedInGroupoids
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization

/-!
# Zero sections of vector bundles on stacks

The bundle comparison is only on affine points. For a point of the base over a scheme `T`,
use the scheme representing the projection fibre. The zero elements on affine tests give
compatible maps into this scheme and glue to a section over `T`. Between objects so obtained,
projection induces a bijection on arrows. This determines the restriction isomorphisms and
allows all coherence identities to be checked after projection.

Over a point of the total stack the fibre of the section is the equalizer of the given
point and the zero point in the represented projection fibre. This is an immersion. To see
that its image is closed, work in an affine chart and test the value of the point against
all linear forms. The argument uses projectivity, not a global trivialization, and also
works in rank zero. It uses no separation hypothesis on the base stack.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AlgebraicGeometry.StackVectorBundles.ZeroLocus

open CategoryTheory CategoryTheory.Limits Opposite
open StackCycleGeometry StackFibreModels StackAffineModules StackBundleCones
open Pseudofunctor.CoGrothendieck

variable {S : Scheme.{0}} {X Y : Stack S}

/- An arrow into a fixed point lifts uniquely through any other such arrow once a compatible
base map is specified: the fibres of a stack are groupoids. -/
private theorem factors {a b c : Total X} (f : a ⟶ c) (g : b ⟶ c) (k : a.base ⟶ b.base)
    (w : k ≫ g.base = f.base) : ∃! h : a ⟶ b, h.base = k ∧ h ≫ g = f := by
  let P := Pseudofunctor.CoGrothendieck.forget X.toPseudofunctor
  have ht := WantedExt.AlgebraicGeometry.FiberedInGroupoids.characterization _ _ P
  have hgr (T : Over S) : IsGroupoid (P.Fiber T) := by
    let F := Functor.Fiber.inducedFunctor (comp_const X.toPseudofunctor T)
    let G := F.asEquivalence.inverse
    refine ⟨fun {x y} h => ?_⟩
    have : IsIso (G.map h) := X.isGroupoid T |>.all_isIso _
    exact isIso_of_reflects_iso h G
  have h : P.IsFibered ∧ ∀ U : Over S, IsGroupoid (P.Fiber U) := ⟨inferInstance, hgr⟩
  have h' := (ht.out 3 1).mp h
  exact h'.2 c a b f g k w

variable {p : StackHom Y X} {T : Over S} {x : X.Fibre T}
    (M : SchemeFibreModel p T x)

/- The scheme representing a fibre gives coordinates on the actual test scheme, not just
on an isomorphic copy of it. Transport along `overBase` is essential here. -/
private def coord (a : FibreCategory p T x) : a.left.base.left ⟶ M.scheme.left :=
  (M.overBase.inv.app a).left ≫ (M.comparison.functor.obj a).hom

private theorem coord_base (a : FibreCategory p T x) :
    coord M a ≫ M.scheme.hom = a.hom.base.left := by
  rw [coord, Category.assoc]
  exact Over.w (M.overBase.inv.app a)

private theorem coord_nat {a b : FibreCategory p T x} (f : a ⟶ b) :
    f.left.base.left ≫ coord M b = coord M a := by
  have h := congrArg Over.Hom.left (M.overBase.inv.naturality f)
  change f.left.base.left ≫ (M.overBase.inv.app b).left =
    (M.overBase.inv.app a).left ≫ (M.comparison.functor.map f).left at h
  rw [coord, coord, ← Category.assoc, h, Category.assoc, Over.w]

private theorem lift_coord (a b : FibreCategory p T x) (k : a.left.base.left ⟶ b.left.base.left)
    (w : k ≫ coord M b = coord M a) : ∃ f : a ⟶ b, f.left.base.left = k := by
  let h : M.comparison.functor.obj a ⟶ M.comparison.functor.obj b :=
    Over.homMk ((M.overBase.hom.app a).left ≫ k ≫ (M.overBase.inv.app b).left) (by
      have u := congrArg Over.Hom.left (M.overBase.hom_inv_id_app a)
      change (M.overBase.hom.app a).left ≫ (M.overBase.inv.app a).left =
        𝟙 (M.comparison.functor.obj a).left at u
      simp only [Category.assoc]
      rw [← coord, w, coord, ← Category.assoc, u, Category.id_comp])
  let f := M.comparison.functor.preimage h
  have hn := congrArg Over.Hom.left (M.overBase.hom.naturality f)
  simp only [Functor.comp_map, f, Functor.map_preimage] at hn
  change h.left ≫ (M.overBase.hom.app b).left =
    (M.overBase.hom.app a).left ≫ f.left.base.left at hn
  have u := congrArg Over.Hom.left (M.overBase.inv_hom_id_app b)
  change (M.overBase.inv.app b).left ≫ (M.overBase.hom.app b).left = 𝟙 b.left.base.left at u
  refine ⟨f, ?_⟩
  apply (cancel_epi (M.overBase.hom.app a).left).mp
  rw [← hn]
  simp [h, u]

include M in
private theorem coord_faithful {a b : FibreCategory p T x} (f g : a ⟶ b)
    (h : f.left.base.left = g.left.base.left) : f = g := by
  have eq : (fibreForget p T x).map f = (fibreForget p T x).map g := by
    ext1; exact Over.OverMorphism.ext h
  apply M.comparison.functor.map_injective
  have hm : (Over.map M.scheme.hom).map (M.comparison.functor.map f) =
      (Over.map M.scheme.hom).map (M.comparison.functor.map g) := by
    apply (cancel_mono (M.overBase.hom.app b)).mp
    exact (M.overBase.hom.naturality f).trans (by
      rw [Functor.comp_map, eq]; exact (M.overBase.hom.naturality g).symm)
  have e := congrArg Over.Hom.left hm
  exact Over.OverMorphism.ext e

private theorem coord_surj {V : Scheme.{0}} (k : V ⟶ M.scheme.left) :
    ∃ (a : FibreCategory p T x) (i : a.left.base.left ≅ V), coord M a = i.hom ≫ k := by
  let a := M.comparison.functor.objPreimage (Over.mk k)
  let j : M.comparison.functor.obj a ≅ Over.mk k :=
    M.comparison.functor.objObjPreimageIso (Over.mk k)
  exact ⟨a, (Over.forget T.left).mapIso (M.overBase.symm.app a) ≪≫
    (Over.forget M.scheme.left).mapIso j, by
      change coord M a = ((M.overBase.inv.app a).left ≫ j.hom.left) ≫ k
      rw [Category.assoc, show j.hom.left ≫ k = _ from Over.w j.hom]; rfl⟩

variable (E : VectorBundle X)

private abbrev idx (a : AffinePoint E.total) := (E.comparison.functor.obj a).unop.obj

private def valAt (a : AffinePoint E.total) : E.module.val.presheaf.obj (idx E a) :=
  (E.comparison.functor.obj a).unop.val

/- Test against every affine point, retaining its arrow into the given object. -/
private def Vanishes (q : Total E.total) : Prop :=
  ∀ (a : AffinePoint E.total) (_ : a.obj ⟶ q), valAt E a = 0

private theorem vanishes_map {a b : Total E.total} (f : a ⟶ b) (h : Vanishes E b) :
    Vanishes E a := fun c g => h c (g ≫ f)

private theorem affine_vanishes (a : AffinePoint E.total) : Vanishes E a.obj ↔ valAt E a = 0 := by
  refine ⟨fun h => h a (𝟙 _), fun h b f => ?_⟩
  let g := (E.comparison.functor.map (ObjectProperty.homMk (X := b) (Y := a) f)).unop
  have w : E.module.val.presheaf.presheaf.map g.hom (valAt E a) = valAt E b := g.map_val
  rw [← w, h, map_zero]

private theorem affine_lift {a b : AffinePoint E.total} (ha : Vanishes E a.obj)
    (hb : Vanishes E b.obj) (f : (affineMap E.projection).obj a ⟶ (affineMap E.projection).obj b) :
    ∃ g : a ⟶ b, (affineMap E.projection).map g = f := by
  let k := E.overBase.hom.app a ≫ f ≫ E.overBase.inv.app b
  let h : E.comparison.functor.obj a ⟶ E.comparison.functor.obj b :=
    (Functor.Elements.homMk k.op (by
      change E.module.val.presheaf.presheaf.map k.op (valAt E b) = valAt E a
      rw [(affine_vanishes E a).mp ha, (affine_vanishes E b).mp hb, map_zero])).op
  let g := E.comparison.functor.preimage h
  refine ⟨g, ?_⟩
  apply (cancel_epi (E.overBase.hom.app a)).mp
  rw [← E.overBase.hom.naturality, Functor.comp_map, show E.comparison.functor.map g = h from
    E.comparison.functor.map_preimage h]
  change k ≫ E.overBase.hom.app b = _
  simp [k]

private theorem affine_exists (b : AffinePoint X) :
    ∃ a : AffinePoint E.total, Vanishes E a.obj ∧
      Nonempty ((affineMap E.projection).obj a ≅ b) := by
  let t := (zeroElementFunctor E).obj b
  let a := E.comparison.inverse.obj t
  let j : E.comparison.functor.obj a ≅ t := E.comparison.counitIso.app t
  refine ⟨a, (affine_vanishes E a).mpr ?_,
    ⟨(E.overBase.app a).symm ≪≫ (sectionForget E.module.val).mapIso j⟩⟩
  have h : E.module.val.presheaf.presheaf.map j.hom.unop.hom 0 = valAt E a := j.hom.unop.map_val
  exact h.symm.trans (map_zero _)

private def restrictTo (q : Total Y) {V : Scheme.{0}} (u : V ⟶ q.base.left) : Total Y :=
  ⟨Over.mk (u ≫ q.base.hom), (pull Y (Over.homMk u rfl)).obj q.fiber⟩

private def res (q : Total Y) {V : Scheme.{0}} (u : V ⟶ q.base.left) : restrictTo q u ⟶ q :=
  ⟨Over.homMk u rfl, 𝟙 _⟩

private theorem lift_base {a b c : Total X} (f : a ⟶ c) (g : b ⟶ c) (k : a.base.left ⟶ b.base.left)
    (w : k ≫ g.base.left = f.base.left) : ∃ h : a ⟶ b, h.base.left = k ∧ h ≫ g = f := by
  let l : a.base ⟶ b.base := Over.homMk k (by
    rw [← Over.w g.base, ← Category.assoc, w, Over.w])
  obtain ⟨h, ⟨hh, hf⟩, _⟩ := factors f g l (Over.OverMorphism.ext w)
  exact ⟨h, congrArg Over.Hom.left hh, hf⟩

private theorem affine_unique (a b : FibreCategory E.projection T x)
    [IsAffine a.left.base.left] [IsAffine b.left.base.left]
    (ha : Vanishes E a.left) (hb : Vanishes E b.left)
    (k : a.left.base.left ⟶ b.left.base.left) (w : k ≫ b.hom.base.left = a.hom.base.left) :
    k ≫ coord (E.fibres T x) b = coord (E.fibres T x) a := by
  obtain ⟨h, hk, he⟩ := lift_base a.hom b.hom k w
  let A : AffinePoint E.total := ⟨a.left, inferInstance⟩
  let B : AffinePoint E.total := ⟨b.left, inferInstance⟩
  obtain ⟨g, hg⟩ := affine_lift E (a := A) (b := B) ha hb (ObjectProperty.homMk h)
  have h' : (totalMap E.projection).map g.hom = h := congrArg (fun z => z.hom) hg
  let m : a ⟶ b := CostructuredArrow.homMk g.hom (h'.symm ▸ he)
  have hbase : m.left.base.left = k := (congrArg (fun t => t.base.left) h').trans hk
  rw [← hbase, coord_nat]

private def changeTest (a : FibreCategory p T x) {U : Scheme.{0}} (f : U ⟶ a.left.base.left) :
    FibreCategory p T x :=
  CostructuredArrow.mk ((totalMap p).map (res a.left f) ≫ a.hom)

private lemma coord_changeTest (a : FibreCategory p T x) {U : Scheme.{0}}
    (f : U ⟶ a.left.base.left) : coord M (changeTest a f) = f ≫ coord M a :=
  (coord_nat M
    (CostructuredArrow.homMk (f := a) (f' := changeTest a f) (res a.left f) rfl)).symm

/- Check equality of two zero lifts on an affine cover of their common source. -/
private theorem zero_unique (a b : FibreCategory E.projection T x)
    (ha : Vanishes E a.left) (hb : Vanishes E b.left) {U : Scheme.{0}}
    (f : U ⟶ a.left.base.left) (g : U ⟶ b.left.base.left)
    (w : f ≫ a.hom.base.left = g ≫ b.hom.base.left) :
    f ≫ coord (E.fibres T x) a = g ≫ coord (E.fibres T x) b := by
  apply U.affineCover.hom_ext
  intro i
  let u := U.affineCover.f i
  let A := changeTest a (u ≫ f)
  let B := changeTest b (u ≫ g)
  have hA : IsAffine A.left.base.left := inferInstanceAs (IsAffine (U.affineCover.X i))
  have hB : IsAffine B.left.base.left := inferInstanceAs (IsAffine (U.affineCover.X i))
  have h := affine_unique E A B (vanishes_map E (res a.left (u ≫ f)) ha)
    (vanishes_map E (res b.left (u ≫ g)) hb) (𝟙 (U.affineCover.X i)) (by
      change 𝟙 _ ≫ (u ≫ g) ≫ b.hom.base.left = (u ≫ f) ≫ a.hom.base.left
      rw [Category.id_comp, Category.assoc, Category.assoc, w])
  change 𝟙 _ ≫ coord _ (changeTest b (u ≫ g)) = coord _ (changeTest a (u ≫ f)) at h
  rw [coord_changeTest, coord_changeTest, Category.id_comp, Category.assoc, Category.assoc] at h
  exact h.symm

private theorem local_zero (x : X.Fibre T) {U : Scheme.{0}} [IsAffine U] (f : U ⟶ T.left) :
    ∃ (a : FibreCategory E.projection T x) (u : U ⟶ a.left.base.left),
      u ≫ a.hom.base.left = f ∧ Vanishes E a.left := by
  let b : AffinePoint X := ⟨restrictTo (point T x) f, inferInstanceAs (IsAffine U)⟩
  obtain ⟨a, ha, ⟨j⟩⟩ := affine_exists E b
  let h := j.hom.hom ≫ res (point T x) f
  refine ⟨CostructuredArrow.mk h, j.inv.hom.base.left, ?_, ha⟩
  have e := congrArg (fun k : b ⟶ b => k.hom.base.left) j.inv_hom_id
  change j.inv.hom.base.left ≫ j.hom.hom.base.left = 𝟙 U at e
  change j.inv.hom.base.left ≫ j.hom.hom.base.left ≫ f = f
  rw [← Category.assoc, e]
  exact Category.id_comp f

/- Glue the coordinate maps of local zero lifts. The second conclusion characterizes the
result even on non-affine tests. -/
private theorem glue_zero (x : X.Fibre T) :
    ∃ s : T.left ⟶ (E.fibres T x).scheme.left,
      s ≫ (E.fibres T x).scheme.hom = 𝟙 T.left ∧
      ∀ a : FibreCategory E.projection T x, Vanishes E a.left →
        a.hom.base.left ≫ s = coord (E.fibres T x) a := by
  let C := T.left.affineCover
  choose b u w hb using fun i => local_zero E x (T.left.affineCover.f i)
  let l := fun i => u i ≫ coord (E.fibres T x) (b i)
  have compat (i j : C.I₀) : pullback.fst (C.f i) (C.f j) ≫ l i =
      pullback.snd (C.f i) (C.f j) ≫ l j := by
    dsimp only [l]
    rw [← Category.assoc, ← Category.assoc]
    apply zero_unique E _ _ (hb i) (hb j)
    rw [Category.assoc, Category.assoc, w, w]; exact pullback.condition
  let s := C.glueMorphisms l compat
  have hs (i : C.I₀) : C.f i ≫ s = l i := C.ι_glueMorphisms l compat i
  refine ⟨s, C.hom_ext _ _ (fun i => ?_), fun a ha => ?_⟩
  · rw [← Category.assoc, hs, Category.comp_id]
    dsimp only [l]
    rw [Category.assoc, coord_base, w]
  · apply Scheme.Cover.hom_ext (C.pullback₁ a.hom.base.left)
    intro i
    let g := a.hom.base.left
    change pullback.fst g (C.f i) ≫ g ≫ s = pullback.fst g (C.f i) ≫ _
    rw [pullback.condition_assoc, hs]
    dsimp only [l]
    rw [← Category.assoc]
    apply zero_unique E _ _ (hb i) ha
    rw [Category.assoc, w]; exact pullback.condition.symm

private def origin (x : X.Fibre T) := (glue_zero E x).choose

private theorem origin_base (x : X.Fibre T) :
    origin E x ≫ (E.fibres T x).scheme.hom = 𝟙 T.left := (glue_zero E x).choose_spec.1

private theorem vanishes_iff (a : FibreCategory E.projection T x) :
    Vanishes E a.left ↔ a.hom.base.left ≫ origin E x = coord (E.fibres T x) a := by
  refine ⟨(glue_zero E x).choose_spec.2 a, fun h b f => ?_⟩
  have : IsAffine b.obj.base.left := b.property
  let q : FibreCategory E.projection T x := CostructuredArrow.mk
    ((totalMap E.projection).map f ≫ a.hom)
  let l : q ⟶ a := CostructuredArrow.homMk f rfl
  obtain ⟨c, u, w, hc⟩ := local_zero E x (f.base.left ≫ a.hom.base.left)
  have e : u ≫ coord (E.fibres T x) c = coord (E.fibres T x) q := by
    rw [← (glue_zero E x).choose_spec.2 c hc, ← Category.assoc, w,
      Category.assoc, ← coord_nat _ l]
    exact congrArg (f.base.left ≫ ·) h
  obtain ⟨g, _⟩ := lift_coord _ q c u e
  exact (affine_vanishes E b).mp (vanishes_map E g.left hc)

/- Transport the point representing the glued coordinate back to the specified base `T`. -/
private theorem zero_object (x : X.Fibre T) :
    ∃ y : E.total.Fibre T, Vanishes E (point T y) ∧
      Nonempty ((component E.projection T).obj y ≅ x) := by
  obtain ⟨a, i, he⟩ := coord_surj (E.fibres T x) (origin E x)
  have hb := coord_base (E.fibres T x) a
  rw [he, Category.assoc, origin_base, Category.comp_id] at hb
  have ha := (vanishes_iff E a).mpr (by rw [← hb, he])
  let u : T ⟶ a.left.base := Over.homMk i.inv (by
    have w : i.hom ≫ T.hom = a.left.base.hom := hb.symm ▸ Over.w a.hom.base
    rw [← w, Iso.inv_hom_id_assoc])
  let y := (pull E.total u).obj a.left.fiber
  let k : point T y ⟶ a.left := ⟨u, 𝟙 _⟩
  let d := (totalMap E.projection).map k ≫ a.hom
  have hd : d.base = 𝟙 T := by
    apply Over.OverMorphism.ext
    change i.inv ≫ a.hom.base.left = 𝟙 T.left
    rw [← hb, Iso.inv_hom_id]
  have c : (component E.projection T).obj y ⟶ (pull X (𝟙 T)).obj x := by
    have m : (component E.projection T).obj y ⟶ (pull X d.base).obj x := d.fiber
    rw [hd] at m; exact m
  let _ := X.isGroupoid T
  exact ⟨y, vanishes_map E k ha, ⟨asIso c ≪≫ (Cat.Hom.toNatIso
    (X.toPseudofunctor.mapId ⟨op T⟩)).app x⟩⟩

/- Faithfulness comes from the full fibre model over the image of the target. Fullness
on zero objects uses equality of their coordinates. -/
private theorem projection_inj {a b : Total E.total} (f g : a ⟶ b)
    (e : (totalMap E.projection).map f = (totalMap E.projection).map g) : f = g := by
  let B : FibreCategory E.projection b.base ((totalMap E.projection).obj b).fiber :=
    CostructuredArrow.mk (Y := b) (𝟙 _)
  let A : FibreCategory E.projection b.base ((totalMap E.projection).obj b).fiber :=
    CostructuredArrow.mk ((totalMap E.projection).map f)
  let u : A ⟶ B := CostructuredArrow.homMk f (Category.comp_id _)
  let v : A ⟶ B := CostructuredArrow.homMk g ((Category.comp_id _).trans e.symm)
  have w := congrArg (fun k => k.base.left) e
  exact congrArg (fun k : A ⟶ B => k.left) (coord_faithful (E.fibres _ _) u v w)

private theorem projection_full {a b : Total E.total} (ha : Vanishes E a) (hb : Vanishes E b)
    (f : (totalMap E.projection).obj a ⟶ (totalMap E.projection).obj b) :
    ∃ g : a ⟶ b, (totalMap E.projection).map g = f := by
  let B : FibreCategory E.projection b.base ((totalMap E.projection).obj b).fiber :=
    CostructuredArrow.mk (Y := b) (𝟙 _)
  let A : FibreCategory E.projection b.base ((totalMap E.projection).obj b).fiber :=
    CostructuredArrow.mk (Y := a) f
  have hw := zero_unique E B A hb ha f.base.left (𝟙 A.left.base.left)
    ((Category.comp_id f.base.left).trans (Category.id_comp _).symm)
  obtain ⟨g, _⟩ := lift_coord (E.fibres _ _) A B f.base.left
    (hw.trans (Category.id_comp (coord (E.fibres _ _) A)))
  exact ⟨g.left, (Category.comp_id _).symm.trans g.w⟩

/- Pass from arrows in the total category to arrows in a single groupoid fibre. -/
private theorem component_inj {a b : E.total.Fibre T} {f g : a ⟶ b}
    (e : (component E.projection T).map f = (component E.projection T).map g) : f = g := by
  let I := ι E.total.toPseudofunctor T
  have h : I.map f = I.map g := by
    apply projection_inj E
    refine Hom.ext _ _ rfl ?_
    change (component E.projection T).map (f ≫ _) ≫ _ =
      ((component E.projection T).map (g ≫ _) ≫ _) ≫ eqToHom _
    rw [Functor.map_comp, Functor.map_comp, e, eqToHom_refl, Category.comp_id]
    rfl
  have m := Hom.congr h
  change f ≫ (E.total.toPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app b =
    (g ≫ (E.total.toPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app b) ≫ eqToHom _ at m
  rw [eqToHom_refl, Category.comp_id] at m
  let _ := E.total.isGroupoid T
  exact (cancel_mono _).mp m

private theorem component_full {a b : E.total.Fibre T} (ha : Vanishes E (point T a))
    (hb : Vanishes E (point T b)) (f : (component E.projection T).obj a ⟶
      (component E.projection T).obj b) : ∃ g : a ⟶ b, (component E.projection T).map g = f := by
  let p := component E.projection T
  let i := (Cat.Hom.toNatIso (E.total.toPseudofunctor.mapId ⟨op T⟩)).app b
  let j := (Cat.Hom.toNatIso (E.projection.naturality (𝟙 T).op.toLoc)).app b
  let k : (totalMap E.projection).obj (point T a) ⟶ (totalMap E.projection).obj (point T b) :=
    ⟨𝟙 T, (f ≫ p.map i.inv) ≫ j.hom⟩
  obtain ⟨⟨u, g⟩, h⟩ := projection_full E ha hb k
  have hu : u = 𝟙 T := congrArg (fun m => m.base) h
  subst u
  have m := Hom.congr h
  change p.map g ≫ j.hom = ((f ≫ p.map i.inv) ≫ j.hom) ≫ eqToHom _ at m
  rw [eqToHom_refl, Category.comp_id, cancel_mono] at m
  refine ⟨g ≫ i.hom, ?_⟩
  change p.map (g ≫ i.hom) = f
  rw [Functor.map_comp, m, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, p.map_id b]
  exact Category.comp_id _

/- Choose zero lifts and their identifications over the base. The arrows and coherence cells
are forced by these choices. -/
private def z (x : X.Fibre T) := (zero_object E x).choose

private lemma hz (x : X.Fibre T) : Vanishes E (point T (z E x)) :=
  (zero_object E x).choose_spec.1

private def iz (x : X.Fibre T) : (component E.projection T).obj (z E x) ≅ x :=
  (zero_object E x).choose_spec.2.some

private def zmap {x y : X.Fibre T} (f : x ⟶ y) : z E x ⟶ z E y :=
  (component_full E (hz E x) (hz E y) ((iz E x).hom ≫ f ≫ (iz E y).inv)).choose

private lemma zmap_proj {x y : X.Fibre T} (f : x ⟶ y) :
    (component E.projection T).map (zmap E f) = (iz E x).hom ≫ f ≫ (iz E y).inv :=
  (component_full E (hz E x) (hz E y) ((iz E x).hom ≫ f ≫ (iz E y).inv)).choose_spec

private def zfun (T : Over S) : X.Fibre T ⥤ E.total.Fibre T where
  obj x := z E x
  map f := zmap E f
  map_id x := by apply component_inj E; simp [zmap_proj]
  map_comp f g := by apply component_inj E; simp [zmap_proj]

variable {U V : Over S}

private def pn (f : U ⟶ T) : pull E.total f ⋙ component E.projection U ≅
    component E.projection T ⋙ pull X f := Cat.Hom.toNatIso (E.projection.naturality f.op.toLoc)

private theorem zn_exists (f : U ⟶ T) (x : X.Fibre T) :
    ∃ k : z E ((pull X f).obj x) ⟶ (pull E.total f).obj (z E x),
      (component E.projection U).map k ≫ (pn E f).hom.app (z E x) =
        (iz E ((pull X f).obj x)).hom ≫ (pull X f).map (iz E x).inv := by
  have h : Vanishes E (point U ((pull E.total f).obj (z E x))) :=
    vanishes_map E (b := point T (z E x)) ⟨f, 𝟙 _⟩ (hz E x)
  obtain ⟨k, hk⟩ := component_full E (hz E ((pull X f).obj x)) h
    ((iz E ((pull X f).obj x)).hom ≫ (pull X f).map (iz E x).inv ≫ (pn E f).inv.app (z E x))
  exact ⟨k, by rw [hk]; simp⟩

private def zn (f : U ⟶ T) (x : X.Fibre T) := (zn_exists E f x).choose

private lemma zn_proj (f : U ⟶ T) (x : X.Fibre T) :
    (component E.projection U).map (zn E f x) ≫ (pn E f).hom.app (z E x) =
      (iz E ((pull X f).obj x)).hom ≫ (pull X f).map (iz E x).inv :=
  (zn_exists E f x).choose_spec

private lemma pn_nat (f : U ⟶ T) {a b : E.total.Fibre T} (g : a ⟶ b) :
    (component E.projection U).map ((pull E.total f).map g) ≫ (pn E f).hom.app b =
      (pn E f).hom.app a ≫ (pull X f).map ((component E.projection T).map g) :=
  (pn E f).hom.naturality g

private def znIso (f : U ⟶ T) : pull X f ⋙ zfun E U ≅ zfun E T ⋙ pull E.total f := by
  let _ := E.total.isGroupoid U
  refine NatIso.ofComponents (fun x => asIso (zn E f x)) (fun {a b} g => ?_)
  change zmap E ((pull X f).map g) ≫ zn E f b = zn E f a ≫ (pull E.total f).map (zmap E g)
  apply component_inj E
  apply (cancel_mono ((pn E f).hom.app (z E b))).mp
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    zn_proj, pn_nat, ← Category.assoc _ ((pn E f).hom.app _), zn_proj, zmap_proj, zmap_proj]
  simp [← Functor.map_comp]

private def unitIso (X : Stack S) (T : Over S) : pull X (𝟙 T) ≅ 𝟭 _ :=
  Cat.Hom.toNatIso (X.toPseudofunctor.mapId ⟨op T⟩)

private def pullComp (X : Stack S) (f : U ⟶ T) (g : V ⟶ U) :
    pull X (g ≫ f) ≅ pull X f ⋙ pull X g :=
  Cat.Hom.toNatIso (X.toPseudofunctor.mapComp f.op.toLoc g.op.toLoc)

private lemma pn_id (a : E.total.Fibre T) :
    (pn E (𝟙 T)).hom.app a ≫ (unitIso X T).hom.app ((component E.projection T).obj a) =
      (component E.projection T).map ((unitIso E.total T).hom.app a) := by
  have h := congrArg (fun e => e.toNatTrans.app a) (E.projection.naturality_id ⟨op T⟩)
  refine h.trans ?_
  change (component E.projection T).map ((unitIso E.total T).hom.app a) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

private lemma pn_comp (f : U ⟶ T) (g : V ⟶ U) (a : E.total.Fibre T) :
    (pn E (g ≫ f)).hom.app a ≫ (pullComp X f g).hom.app ((component E.projection T).obj a) =
      (component E.projection V).map ((pullComp E.total f g).hom.app a) ≫
        (pn E g).hom.app ((pull E.total f).obj a) ≫ (pull X g).map ((pn E f).hom.app a) := by
  have h := congrArg (fun e => e.toNatTrans.app a)
    (E.projection.naturality_comp f.op.toLoc g.op.toLoc)
  refine h.trans ?_
  change (component E.projection V).map ((pullComp E.total f g).hom.app a) ≫
    𝟙 _ ≫ (pn E g).hom.app ((pull E.total f).obj a) ≫ 𝟙 _ ≫
    (pull X g).map ((pn E f).hom.app a) ≫ 𝟙 _ = _
  simp

private lemma zn_id (x : X.Fibre T) :
    zn E (𝟙 T) x ≫ (unitIso E.total T).hom.app (z E x) = zmap E ((unitIso X T).hom.app x) := by
  apply component_inj E
  rw [Functor.map_comp, ← pn_id, ← Category.assoc, zn_proj, zmap_proj, Category.assoc]
  exact congrArg ((iz E _).hom ≫ ·) ((unitIso X T).hom.naturality (iz E x).inv)

/- After projection and transport along the two restriction isomorphisms, the assertion
reduces to naturality of the base composition cell. -/
private lemma zn_comp (f : U ⟶ T) (g : V ⟶ U) (x : X.Fibre T) :
    zn E (g ≫ f) x ≫ (pullComp E.total f g).hom.app (z E x) =
      zmap E ((pullComp X f g).hom.app x) ≫ zn E g ((pull X f).obj x) ≫
        (pull E.total g).map (zn E f x) := by
  apply component_inj E
  apply (cancel_mono ((pn E g).hom.app ((pull E.total f).obj (z E x)) ≫
    (pull X g).map ((pn E f).hom.app (z E x)))).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [← pn_comp, ← Category.assoc, zn_proj, Category.assoc,
    ← Category.assoc _ ((pn E g).hom.app _), pn_nat, Category.assoc, ← Functor.map_comp,
    zn_proj, ← Category.assoc _ ((pn E g).hom.app _), zn_proj, zmap_proj]
  have h := (pullComp X f g).hom.naturality (iz E x).inv
  rw [h]
  simp [← Functor.map_comp]

open scoped Pseudofunctor.StrongTrans

private def zeroMap : StackHom X E.total where
  app a := (zfun E a.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (znIso E f.as.unop)
  naturality_naturality := by
    intro a b f g η
    have he : f = g := Discrete.ext (Discrete.eq_of_hom η)
    subst g
    have e : η = 𝟙 f := Subsingleton.elim _ _
    simp [e]
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext x
    simpa using! zn_id E (T := a.as.unop) x
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    ext x
    simpa using! zn_comp E f.as.unop g.as.unop x

private def overProjection : TwoIso (Pseudofunctor.StrongTrans.vcomp (zeroMap E) E.projection)
    (Pseudofunctor.StrongTrans.id X.toPseudofunctor) where
  app T := NatIso.ofComponents (fun x => iz E x) (fun {a b} f => by
    change (component E.projection T).map (zmap E f) ≫ (iz E b).hom = (iz E a).hom ≫ f
    rw [zmap_proj]; simp)
  naturality {T U} f := by
    ext x
    have v : (Pseudofunctor.StrongTrans.vcomp (zeroMap E) E.projection).naturality f.op.toLoc =
        ((zeroMap E ≫ E.projection) : X.toPseudofunctor ⟶
          X.toPseudofunctor).naturality f.op.toLoc := rfl
    rw [v]
    simp only [Functor.comp_obj, Cat.Hom.comp_toFunctor, Cat.Hom.toNatIso_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, NatIso.ofComponents_hom_app,
      Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom, Cat.Hom.toNatTrans_comp,
      Cat.associator_inv_toNatTrans, Cat.whiskerRight_toNatTrans, Cat.associator_hom_toNatTrans,
      Cat.whiskerLeft_toNatTrans, Category.assoc, Functor.associator_inv_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Category.id_comp]
    change (iz E ((pull X f).obj x)).hom ≫ 𝟙 _ ≫ 𝟙 _ =
      𝟙 _ ≫ (component E.projection U).map (zn E f x) ≫ (pn E f).hom.app (z E x) ≫
        (pull X f).map (iz E x).hom
    rw [Category.id_comp, Category.comp_id, Category.id_comp, ← Category.assoc, zn_proj,
      Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (pull X f).map_id x, Category.comp_id]

/- Composition with a vertical arrow in the Grothendieck construction, on either side. -/
private theorem vert_left {a b : Total X} (f : a ⟶ b) {d : X.Fibre a.base}
    (k : d ⟶ a.fiber) :
    (ι X.toPseudofunctor a.base).map k ≫ f =
      (⟨f.base, k ≫ f.fiber⟩ : Hom (point a.base d) b) := by
  have h := Hom.congr (Category.id_comp f)
  refine Hom.ext _ _ (Category.id_comp _) ?_
  change (k ≫ (𝟙 a : a ⟶ a).fiber) ≫ _ = (k ≫ f.fiber) ≫ _
  rw [Category.assoc, Category.assoc]
  exact congrArg (k ≫ ·) h

private theorem vert_right {a b : Total X} (f : a ⟶ b) {d : X.Fibre b.base}
    (k : b.fiber ⟶ d) :
    f ≫ (ι X.toPseudofunctor b.base).map k =
      (⟨f.base, f.fiber ≫ (pull X f.base).map k⟩ : Hom a (point b.base d)) := by
  let l : a ⟶ point b.base d := ⟨f.base, f.fiber ≫ (pull X f.base).map k⟩
  have h := Hom.congr (Category.comp_id l)
  refine Hom.ext _ _ (Category.comp_id _) ?_
  change f.fiber ≫ (pull X f.base).map (k ≫ _) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, ← Category.assoc]
  exact h

private def totalIso : totalMap (zeroMap E) ⋙ totalMap E.projection ≅ 𝟭 (Total X) := by
  refine NatIso.ofComponents (fun a => (ι X.toPseudofunctor a.base).mapIso (iz E a.fiber)) ?_
  intro a b f
  change (totalMap E.projection).map ((totalMap (zeroMap E)).map f) ≫
    (ι X.toPseudofunctor b.base).map (iz E b.fiber).hom =
    (ι X.toPseudofunctor a.base).map (iz E a.fiber).hom ≫ f
  rw [vert_left f (iz E a.fiber).hom]
  refine (vert_right (X := X) ((totalMap E.projection).map ((totalMap (zeroMap E)).map f))
    (d := b.fiber) (iz E b.fiber).hom).trans ?_
  refine Hom.ext _ _ rfl ?_
  change ((component E.projection a.base).map (zmap E f.fiber ≫ zn E f.base b.fiber) ≫
    (pn E f.base).hom.app (z E b.fiber)) ≫ (pull X f.base).map (iz E b.fiber).hom =
      ((iz E a.fiber).hom ≫ f.fiber) ≫ eqToHom _
  rw [Functor.map_comp, Category.assoc _ ((component E.projection a.base).map _), zn_proj,
    zmap_proj, eqToHom_refl, Category.comp_id]
  simp [← Functor.map_comp]

private def affineIso : affineMap (zeroMap E) ⋙ affineMap E.projection ≅ 𝟭 (AffinePoint X) :=
  NatIso.ofComponents (fun a => ObjectProperty.isoMk _ ((totalIso E).app a.obj))
    (fun f => ObjectProperty.hom_ext _ ((totalIso E).hom.naturality f.hom))

private def toBase : (affineMap (zeroMap E) ⋙ E.comparison.functor) ⋙
    sectionForget E.module.val ≅ 𝟭 (AffinePoint X) :=
  Functor.isoWhiskerLeft (affineMap (zeroMap E)) E.overBase ≪≫ affineIso E

private def normalized :
    affineMap (zeroMap E) ⋙ E.comparison.functor ≅ zeroElementFunctor E := by
  refine NatIso.ofComponents (fun a => (Functor.Elements.isoMk
    (x := ((zeroElementFunctor E).obj a).unop)
    (y := (E.comparison.functor.obj ((affineMap (zeroMap E)).obj a)).unop)
    ((toBase E).app a).op ?_).op) ?_
  · change E.module.val.presheaf.presheaf.map ((toBase E).app a).op.hom 0 =
      valAt E ((affineMap (zeroMap E)).obj a)
    rw [map_zero]
    exact ((affine_vanishes E _).mp (hz E a.obj.fiber)).symm
  · intro a b f
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    exact congrArg Quiver.Hom.op ((toBase E).hom.naturality f)

/- In the fibre over the projection of `t`, compare `t` itself with the zero section. -/
private abbrev baseObject (t : Total E.total) :
    FibreCategory E.projection t.base ((totalMap E.projection).obj t).fiber :=
  CostructuredArrow.mk (Y := t) (𝟙 _)

private abbrev original (t : Total E.total) :=
  coord (E.fibres t.base ((totalMap E.projection).obj t).fiber) (baseObject E t)

private abbrev zeroAt (t : Total E.total) :=
  origin E (T := t.base) ((totalMap E.projection).obj t).fiber

private abbrev locus (t : Total E.total) := equalizer.ι (zeroAt E t) (original E t)

private theorem eq_on {q t : Total E.total} (g : q ⟶ t) :
    Vanishes E q ↔ g.base.left ≫ zeroAt E t = g.base.left ≫ original E t := by
  let a : FibreCategory E.projection t.base ((totalMap E.projection).obj t).fiber :=
    CostructuredArrow.mk (Y := q) ((totalMap E.projection).map g)
  let k : a ⟶ baseObject E t := CostructuredArrow.homMk g (Category.comp_id _)
  rw [show Vanishes E q ↔ g.base.left ≫ zeroAt E t = coord (E.fibres _ _) a from vanishes_iff E a,
    ← coord_nat (E.fibres _ _) k]
  rfl

private theorem into_zero {q : Total E.total} (h : Vanishes E q) :
    ∃ g : (totalMap (zeroMap E)).obj ((totalMap E.projection).obj q) ⟶ q,
      g.base.left = 𝟙 q.base.left := by
  obtain ⟨g, hg⟩ := projection_full E (a := (totalMap (zeroMap E)).obj
    ((totalMap E.projection).obj q)) (hz E _) h
    ((totalIso E).hom.app ((totalMap E.projection).obj q))
  have w := congrArg (fun k => k.base.left) hg
  exact ⟨g, w⟩

private abbrev baseTest {t : E.total.Fibre T} (a : FibreCategory (zeroMap E) T t) :=
  a.hom.base.left

private lemma baseTest_comp {t : E.total.Fibre T} {a b : FibreCategory (zeroMap E) T t}
    (f : a ⟶ b) : f.left.base.left ≫ baseTest E b = baseTest E a := by
  have e := congrArg (fun k => k.base.left) f.w
  exact e

/- The forgetful functor on the fibre of the zero section is fully faithful. -/
private lemma baseTest_lift {t : E.total.Fibre T} {a b : FibreCategory (zeroMap E) T t}
    (k : a.left.base.left ⟶ b.left.base.left) (hk : k ≫ baseTest E b = baseTest E a) :
    ∃! f : a ⟶ b, f.left.base.left = k := by
  have hp : (totalMap E.projection).Faithful := ⟨fun {_ _} f g => projection_inj E f g⟩
  have hs := Functor.Full.of_comp_faithful_iso (totalIso E)
  have hf := Functor.Faithful.of_comp_iso (totalIso E)
  obtain ⟨u, hu, he⟩ := lift_base a.hom b.hom k hk
  obtain ⟨v, hv⟩ := (totalMap (zeroMap E)).map_surjective u
  subst u
  refine ⟨CostructuredArrow.homMk v he, hu, fun g h => ?_⟩
  apply CostructuredArrow.hom_ext
  apply (totalMap (zeroMap E)).map_injective
  have w := factors a.hom b.hom ((totalMap (zeroMap E)).map v).base
    (congrArg (fun k => k.base) he)
  exact w.unique ⟨Over.OverMorphism.ext (h.trans hu.symm), g.w⟩ ⟨rfl, he⟩

/- Its image consists precisely of the test maps factoring through the equalizer. -/
private def fibreMap (t : E.total.Fibre T) (a : FibreCategory (zeroMap E) T t) :
    a.left.base.left ⟶ equalizer (zeroAt E (point T t)) (original E (point T t)) :=
  equalizer.lift (baseTest E a) ((eq_on E a.hom).mp (hz E a.left.fiber))

private lemma fibreMap_base {t : E.total.Fibre T} (a : FibreCategory (zeroMap E) T t) :
    fibreMap E t a ≫ locus E (point T t) = baseTest E a := equalizer.lift_ι _ _

private def fibreFunctor (t : E.total.Fibre T) :
    FibreCategory (zeroMap E) T t ⥤ Over (equalizer (zeroAt E (point T t))
      (original E (point T t))) where
  obj a := Over.mk (fibreMap E t a)
  map {a b} h := Over.homMk h.left.base.left (by
    apply (cancel_mono (locus E (point T t))).mp
    change (h.left.base.left ≫ fibreMap E t b) ≫ _ = fibreMap E t a ≫ _
    rw [Category.assoc, fibreMap_base, fibreMap_base, baseTest_comp])
  map_id a := rfl
  map_comp f g := rfl

private theorem fibre_equiv (t : E.total.Fibre T) : (fibreFunctor E t).IsEquivalence := by
  let i := locus E (point T t)
  constructor
  · constructor
    intro a b f g h
    have e := congrArg Over.Hom.left h
    exact (baseTest_lift E _ (baseTest_comp E g)).unique e rfl
  · constructor
    intro a b k
    have w : k.left ≫ baseTest E b = baseTest E a := by
      rw [← fibreMap_base, ← fibreMap_base, ← Category.assoc]
      exact congrArg (· ≫ i) (Over.w k)
    obtain ⟨f, h, _⟩ := baseTest_lift E _ w
    exact ⟨f, Over.OverMorphism.ext h⟩
  · constructor
    intro b
    let u := b.hom ≫ i
    let r := res (point T t) u
    have h : Vanishes E (restrictTo (point T t) u) := by
      apply (eq_on E r).mpr
      change (b.hom ≫ i) ≫ _ = (b.hom ≫ i) ≫ _
      rw [Category.assoc, Category.assoc, equalizer.condition]
    obtain ⟨g, hg⟩ := into_zero E h
    let a : FibreCategory (zeroMap E) T t := CostructuredArrow.mk (g ≫ r)
    refine ⟨a, ⟨Over.isoMk (Iso.refl b.left) ?_⟩⟩
    change 𝟙 b.left ≫ b.hom = fibreMap E t a
    rw [Category.id_comp]
    apply (cancel_mono (locus E (point T t))).mp
    rw [fibreMap_base]
    change u = g.base.left ≫ u
    rw [hg]
    exact (Category.id_comp u).symm

private def fibreModel (t : E.total.Fibre T) : SchemeFibreModel (zeroMap E) T t where
  scheme := Over.mk (locus E (point T t))
  comparison := let _ := fibre_equiv E t; (fibreFunctor E t).asEquivalence
  overBase := NatIso.ofComponents (fun a => Over.isoMk (Iso.refl a.left.base.left) (by
    change 𝟙 _ ≫ baseTest E a = fibreMap E t a ≫ locus E (point T t)
    rw [fibreMap_base]; exact Category.id_comp _)) (fun {a b} h => by
      apply Over.OverMorphism.ext
      exact (Category.comp_id h.left.base.left).trans (Category.id_comp _).symm)

/- The given principal neighborhoods cover the spectrum, hence the finitely presented
module is flat and therefore projective. -/
private theorem projective (a : (AffinePoint X)ᵒᵖ) :
    Module.Projective ((rings X).obj a) (E.module.val.presheaf.obj a) := by
  let R := (rings X).obj a
  let N := E.module.val.presheaf.obj a
  let s : Set R := {r | Nonempty (Module.Basis (Fin E.rank) (Localization.Away r)
    (LocalizedModule (Submonoid.powers r) N))}
  have h : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨I, hm, hI⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨r, hr, hr'⟩ := E.module.property a ⟨I, hm.isPrime⟩
    exact hr (hI (Ideal.subset_span (show r ∈ s from hr')))
  have hf : Module.Flat R N := by
    apply Module.flat_of_localized_span R N s h
    intro r
    have := Module.Free.of_basis (show Nonempty (Module.Basis (Fin E.rank) (Localization.Away r.val)
      (LocalizedModule.Away r.val N)) from r.property).some
    exact Module.Flat.trans R (Localization.Away r.val) (LocalizedModule.Away r.val N)
  have := E.module.val.finitePresentation a
  exact Module.Flat.projective_of_finitePresentation

/- A semilinear image vanishes if all coefficients of a splitting into a free module
vanish after scalar change. -/
private theorem detect_zero {R A P Q : Type} [CommRing R] [CommRing A] [AddCommGroup P]
    [Module R P] [AddCommGroup Q] [Module A Q] [Module.Projective R P]
    {φ : R →+* A} (g : P →ₛₗ[φ] Q) (m : P) (h : ∀ l : P →ₗ[R] R, φ (l m) = 0) :
    g m = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective R P)
  conv_lhs => rw [← hs m, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have w : φ (s m i) = 0 := h ((Finsupp.lapply i).comp s)
  rw [map_smulₛₗ, w, zero_smul]

/- Conversely, the cartesian property extends each scalar-changed linear form to the
module on the new test scheme. -/
private theorem restrict_zero {a b : (AffinePoint X)ᵒᵖ} (f : a ⟶ b)
    (m : E.module.val.presheaf.obj a) : E.module.val.presheaf.restrictₛₗ f m = 0 ↔
      ∀ l : E.module.val.presheaf.obj a →ₗ[(rings X).obj a] (rings X).obj a,
      ((rings X).map f).hom (l m) = 0 := by
  have := projective E a
  let B := (rings X).obj b
  let φ := ((rings X).map f).hom
  refine ⟨fun h l => ?_, detect_zero (R := (rings X).obj a) (A := B) (φ := φ)
    (E.module.val.presheaf.restrictₛₗ f) m⟩
  let u : E.module.val.presheaf.obj a →ₛₗ[φ] B := φ.toSemilinearMap.comp l
  obtain ⟨k, hk⟩ := (E.module.val.cartesian f (ModuleCat.of B B)).surjective u
  have w := DFunLike.congr_fun hk m
  change k (E.module.val.presheaf.restrictₛₗ f m) = φ (l m) at w
  exact w.symm.trans (by rw [h, map_zero])

private abbrev dualAt (a : AffinePoint E.total) :=
  E.module.val.presheaf.obj (idx E a) →ₗ[(rings X).obj (idx E a)] (rings X).obj (idx E a)

/- Transport the scalar equation to the actual affine test scheme using the base comparison. -/
private def equation (a : AffinePoint E.total) (l : dualAt E a) : Γ(a.obj.base.left, ⊤) :=
  ((rings X).map (E.overBase.inv.app a).op).hom (l (valAt E a))

private theorem affine_equations {a b : AffinePoint E.total} (f : b ⟶ a) :
    Vanishes E b.obj ↔ ∀ l : dualAt E a, f.hom.base.left.appTop (equation E a l) = 0 := by
  let g := (E.comparison.functor.map f).unop
  have w : E.module.val.presheaf.restrictₛₗ g.hom (valAt E a) = valAt E b := g.map_val
  rw [affine_vanishes, ← w, restrict_zero]
  apply forall_congr'
  intro l
  have h := E.overBase.inv.naturality f
  have H : (E.overBase.inv.app a).op ≫ ((affineMap E.projection).map f).op =
      g.hom ≫ (E.overBase.inv.app b).op := congrArg Quiver.Hom.op h
  have eq := congrArg (fun k => ((rings X).map k).hom (l (valAt E a))) H
  simp only [Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply] at eq
  let k := (rings X).map (E.overBase.inv.app b).op
  constructor
  · intro t
    exact eq.trans ((congrArg k.hom t).trans (map_zero _))
  · intro t
    exact (ConcreteCategory.bijective_of_isIso k).injective
      ((eq.symm.trans t).trans (map_zero k.hom).symm)

/- The image is locally the common zero locus of the scalar equations. Use the residue
field for one direction, and an affine cover of the pullback for the other. -/
private lemma closed_chart {Z U T : Scheme.{0}} (i : Z ⟶ T) (f : U ⟶ T) [IsOpenImmersion f]
    {L : Type} (e : L → Γ(U, ⊤))
    (test : ∀ (V : Scheme.{0}) [IsAffine V] (g : V ⟶ U),
      (∃ p : V ⟶ Z, p ≫ i = g ≫ f) ↔ ∀ l, g.appTop (e l) = 0) :
    _root_.IsClosed (f ⁻¹' Set.range i) := by
  suffices h : f ⁻¹' Set.range i = ⋂ l, (U.basicOpen (e l) : Set U)ᶜ by
    rw [h]; exact isClosed_iInter fun l => (U.basicOpen (e l)).isOpen.isClosed_compl
  ext x
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨y, hy⟩ l
    have h : y ∈ Set.range (pullback.snd f i) := by
      rw [IsOpenImmersion.range_pullbackSnd]
      exact (show i y ∈ Set.range f from ⟨x, hy.symm⟩)
    obtain ⟨z, hz⟩ := h
    obtain ⟨j, v, hv⟩ := (pullback f i).affineCover.exists_eq z
    let a := (pullback f i).affineCover.f j
    let g := a ≫ pullback.fst f i
    have hg : g v = x := by
      apply f.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply]
      dsimp only [g, a]
      rw [Category.assoc, pullback.condition, Scheme.Hom.comp_apply, hv,
        Scheme.Hom.comp_apply, hz, hy]
    have he := (test _ g).mp ⟨a ≫ pullback.snd f i, by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]⟩ l
    intro hx
    have w : v ∈ g ⁻¹ᵁ U.basicOpen (e l) := show g v ∈ U.basicOpen (e l) from hg.symm ▸ hx
    rw [Scheme.preimage_basicOpen_top, he, Scheme.basicOpen_zero] at w
    exact w
  · intro h
    let g := U.fromSpecResidueField x
    have w : ∀ l, g.appTop (e l) = 0 := by
      intro l
      rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen_top]
      apply eq_bot_iff.mpr
      intro v hv
      exact h l (by rw [← U.fromSpecResidueField_apply x v]; exact hv)
    obtain ⟨p, hp⟩ := (test _ g).mpr w
    let v := IsLocalRing.closedPoint (U.residueField x)
    refine ⟨p v, ?_⟩
    rw [← Scheme.Hom.comp_apply, hp, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

private theorem closed_locus (t : Total E.total) : IsClosedImmersion (locus E t) := by
  apply IsClosedImmersion.of_isPreimmersion
  let C := t.base.left.affineCover
  have closed (j : C.I₀) : _root_.IsClosed ((C.f j) ⁻¹' Set.range (locus E t)) := by
    let a : AffinePoint E.total := ⟨restrictTo t (C.f j), inferInstanceAs (IsAffine (C.X j))⟩
    apply closed_chart (locus E t) (C.f j) (equation E a)
    intro V hV g
    let b : AffinePoint E.total := ⟨restrictTo a.obj g, hV⟩
    let k : b ⟶ a := ObjectProperty.homMk (res a.obj g)
    let w : b.obj ⟶ t := k.hom ≫ res t (C.f j)
    refine Iff.trans ?_ (affine_equations E k)
    rw [eq_on E w]
    constructor
    · rintro ⟨p, hp⟩
      change (g ≫ C.f j) ≫ _ = (g ≫ C.f j) ≫ _
      rw [← hp, Category.assoc, Category.assoc, equalizer.condition]
    · intro h
      exact ⟨equalizer.lift (g ≫ C.f j) h, equalizer.lift_ι _ _⟩
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨j, v, hv⟩ := C.exists_eq x
  refine ⟨C.f j '' ((C.f j) ⁻¹' Set.range (locus E t))ᶜ, ?_,
    (C.f j).isOpenMap _ (closed j).isOpen_compl, v, ?_, hv⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hy
  · exact show C.f j v ∉ Set.range (locus E t) from hv.symm ▸ hx

end AlgebraicGeometry.StackVectorBundles.ZeroLocus

namespace WantedExt.AlgebraicGeometry

open _root_.AlgebraicGeometry StackCycleGeometry StackCycleRelations StackVectorBundles

namespace StackFirstChernOperatorsWanted

/-- **The zero section of a vector bundle on a stack.** For a scheme $S$, a stack $X$ over $S$ and a
vector bundle $E$ on $X$: a morphism of stacks $s : X \to E$ to the total space of $E$, with a
2-isomorphism from its composite with the projection $E \to X$ to the identity of $X$, which on
affine points of $X$ is identified with the zero sections of $E$, and which is a closed immersion
(over every scheme point of $E$ its fibre is represented by a closed immersion)
(`StackBundleCones.ZeroSection E`). -/
public def stackZeroSection {S : Scheme.{0}} (X : Stack S) (E : VectorBundle X) :
    StackBundleCones.ZeroSection E where
  map := ZeroLocus.zeroMap E
  overBase := ZeroLocus.overProjection E
  normalized := ZeroLocus.normalized E
  closed T t := ⟨ZeroLocus.fibreModel E t, ZeroLocus.closed_locus E (StackFibreModels.point T t)⟩

end StackFirstChernOperatorsWanted

end WantedExt.AlgebraicGeometry
