/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import MathlibExt.AlgebraicGeometry.FiberedInGroupoids

/-!
# Equivalences of categories fibered in groupoids

We work with categories over the base, without choosing a cleavage. To construct the inverse
we choose preimages in the individual fibers, not just in the total category. For descent we
use the sieve formulation: sections on a slice restrict to sections on a covering sieve.
All sections are cartesian since every arrow in the target is strongly cartesian.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Functor
open WantedExt.AlgebraicGeometry.FiberedInGroupoids

universe v u v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u} [Category.{v} C] {X : BasedCategory.{v₁, u₁} C}
  {Y : BasedCategory.{v₂, u₂} C} {Z : BasedCategory.{v₃, u₃} C}

/-- A functor over `C` induces a functor between the fibers at `U`. -/
def BasedFunctor.onFiber (F : X ⥤ᵇ Y) (U : C) : X.p.Fiber U ⥤ Y.p.Fiber U :=
  Fiber.inducedFunctor (F := Fiber.fiberInclusion ⋙ F.toFunctor)
    (by rw [Functor.assoc, F.w, Fiber.fiberInclusion_comp_eq_const])

/-- A quasi-inverse and both natural isomorphisms are required to lie over the base. -/
def BasedFunctor.IsEquivalenceOver (F : X ⥤ᵇ Y) : Prop :=
  ∃ H : Y ⥤ᵇ X, Nonempty (F.comp H ≅ BasedFunctor.id X) ∧ Nonempty (H.comp F ≅ BasedFunctor.id Y)

private def fiberIso {F G : X ⥤ᵇ Y} (e : F ≅ G) (U : C) : F.onFiber U ≅ G.onFiber U :=
  NatIso.ofComponents (fun x => {
    hom := ⟨e.hom.toNatTrans.app x.val, e.hom.isHomLift x.property⟩
    inv := ⟨e.inv.toNatTrans.app x.val, e.inv.isHomLift x.property⟩
    hom_inv_id := Fiber.hom_ext
      (congr_app ((BasedNatTrans.forgetful X Y).mapIso e).hom_inv_id x.val)
    inv_hom_id := Fiber.hom_ext
      (congr_app ((BasedNatTrans.forgetful X Y).mapIso e).inv_hom_id x.val)
  }) (fun f => Fiber.hom_ext (e.hom.toNatTrans.naturality f.val))

/-- An equivalence over the base restricts to an equivalence on every fiber. -/
theorem BasedFunctor.IsEquivalenceOver.onFiber {F : X ⥤ᵇ Y} (h : F.IsEquivalenceOver) (U : C) :
    (F.onFiber U).IsEquivalence := by
  obtain ⟨H, ⟨η⟩, ⟨ε⟩⟩ := h
  exact IsEquivalence.mk' (H.onFiber U) (fiberIso η U).symm (fiberIso ε U)

private theorem cartesian_of_groupoid [X.p.IsFibered] (hX : ∀ U, IsGroupoid (X.p.Fiber U))
    {U V : C} (f : U ⟶ V) {x y : X.obj} (g : x ⟶ y) [X.p.IsHomLift f g] :
    X.p.IsCartesian f g := by
  subst_hom_lift X.p f g
  have h := (characterization C X.obj X.p).out 3 2
  have : X.p.IsStronglyCartesian (X.p.map g) g := (h.mp ⟨inferInstance, hX⟩).2 x y g
  infer_instance

private theorem faithful_of_fiber [X.p.IsFibered] [Y.p.IsFibered]
    (hX : ∀ U, IsGroupoid (X.p.Fiber U)) (hY : ∀ U, IsGroupoid (Y.p.Fiber U))
    (F : X ⥤ᵇ Y) (hF : ∀ U, (F.onFiber U).IsEquivalence) : F.toFunctor.Faithful where
  map_injective {x y} g g' h := by
    have : X.p.IsHomLift (X.p.map g) g' := (F.isHomLift_iff _ _).mp (by rw [← h]; infer_instance)
    have := cartesian_of_groupoid hX (X.p.map g) g
    obtain ⟨i, ⟨hi, hi'⟩, _⟩ := IsCartesian.universal_property (p := X.p) (f := X.p.map g)
      (φ := g) g'
    have := cartesian_of_groupoid hY (X.p.map g) (F.map g)
    have he : F.map i = 𝟙 (F.obj x) := by
      apply IsCartesian.ext Y.p (X.p.map g) (F.map g)
      rw [Category.id_comp, ← F.toFunctor.map_comp, hi', h]
    let a : X.p.Fiber (X.p.obj x) := ⟨x, rfl⟩
    have := hF (X.p.obj x)
    have hiid : (⟨i, hi⟩ : a ⟶ a) = 𝟙 a := by
      apply (F.onFiber (X.p.obj x)).map_injective
      rw [Functor.map_id]
      exact Fiber.hom_ext he
    have : i = 𝟙 x := congrArg (fun k : a ⟶ a => k.val) hiid
    rwa [this, Category.id_comp] at hi'

private theorem full_of_fiber [X.p.IsFibered] [Y.p.IsFibered]
    (hY : ∀ U, IsGroupoid (Y.p.Fiber U)) (F : X ⥤ᵇ Y)
    (hF : ∀ U, (F.onFiber U).IsEquivalence) : F.toFunctor.Full where
  map_surjective {x y} g := by
    let f := eqToHom (F.w_obj x).symm ≫ Y.p.map g ≫ eqToHom (F.w_obj y)
    have : Y.p.IsHomLift f g := IsHomLift.of_fac Y.p f g (F.w_obj x) (F.w_obj y) rfl
    obtain ⟨z, k, hk⟩ := IsPreFibered.exists_isCartesian X.p (a := y) rfl f
    have := cartesian_of_groupoid hY f (F.map k)
    obtain ⟨i, ⟨hi, hi'⟩, _⟩ := IsCartesian.universal_property (p := Y.p) (f := f)
      (φ := F.map k) g
    let a : X.p.Fiber (X.p.obj x) := ⟨x, rfl⟩
    let b : X.p.Fiber (X.p.obj x) := ⟨z, IsHomLift.domain_eq X.p f k⟩
    have := hF (X.p.obj x)
    obtain ⟨j, hj⟩ := (F.onFiber (X.p.obj x)).map_surjective (X := a) (Y := b) ⟨i, hi⟩
    have hj' : F.map j.val = i := congrArg Subtype.val hj
    exact ⟨j.val ≫ k, by rw [Functor.map_comp, hj', hi']⟩

-- A global preimage need not have the right base object. The comparison isomorphisms
-- below are chosen in the fibers so that conjugation preserves the base arrows too.
private theorem equivalenceOver_of_preimages (F : X ⥤ᵇ Y) [F.toFunctor.Full]
    [F.toFunctor.Faithful] (s : Y.obj → X.obj) (hs : ∀ y, X.p.obj (s y) = Y.p.obj y)
    (e : ∀ y, F.obj (s y) ≅ y) (he : ∀ y, Y.p.IsHomLift (𝟙 (Y.p.obj y)) (e y).hom) :
    F.IsEquivalenceOver := by
  let H : Y.obj ⥤ X.obj := {
    obj := s
    map := fun {a b} g => F.toFunctor.preimage ((e a).hom ≫ g ≫ (e b).inv)
    map_id := fun a => F.toFunctor.map_injective (by simp)
    map_comp := fun f g => F.toFunctor.map_injective (by simp) }
  have hH : H ⋙ X.p = Y.p := by
    refine Functor.ext hs fun a b g => ?_
    change X.p.map (H.map g) = _
    have : X.p.IsHomLift (Y.p.map g) (H.map g) := by
      apply (F.isHomLift_iff _ _).mp
      dsimp [H]
      rw [Functor.map_preimage]
      have := he a
      have := he b
      infer_instance
    exact IsHomLift.fac' X.p (Y.p.map g) (H.map g)
  let G : Y ⥤ᵇ X := ⟨H, hH⟩
  refine ⟨G, ⟨BasedNatIso.mkNatIso ?_ ?_⟩, ⟨BasedNatIso.mkNatIso ?_ ?_⟩⟩
  · exact NatIso.ofComponents (fun x => F.toFunctor.preimageIso (e (F.obj x)))
      (fun f => F.toFunctor.map_injective (by
        simp [BasedFunctor.comp, BasedFunctor.id, G, H, Functor.preimageIso]))
  · intro x
    apply (F.isHomLift_iff _ _).mp
    change Y.p.IsHomLift _ (F.map (F.toFunctor.preimage (e (F.obj x)).hom))
    rw [Functor.map_preimage, ← F.w_obj x]
    exact he _
  · exact NatIso.ofComponents e (by simp [BasedFunctor.comp, BasedFunctor.id, G, H])
  · exact he

/-- For categories fibered in groupoids over `C`, a functor over `C` admits a quasi-inverse
with both isomorphisms over the identity exactly when each of its fiber functors is an
equivalence.

Source: The Stacks Project, revision `a04446e57ec1`,
[Tag 003Z](https://stacks.math.columbia.edu/tag/003Z) (not read; unverified). -/
theorem BasedFunctor.isEquivalenceOver_iff_onFiber [X.p.IsFibered] [Y.p.IsFibered]
    (hX : ∀ U, IsGroupoid (X.p.Fiber U)) (hY : ∀ U, IsGroupoid (Y.p.Fiber U))
    (F : X ⥤ᵇ Y) : F.IsEquivalenceOver ↔ ∀ U, (F.onFiber U).IsEquivalence := by
  refine ⟨fun h => h.onFiber, fun h => ?_⟩
  have := faithful_of_fiber hX hY F h
  have := full_of_fiber hY F h
  let a (y : Y.obj) : Y.p.Fiber (Y.p.obj y) := ⟨y, rfl⟩
  let b (y : Y.obj) := (F.onFiber (Y.p.obj y)).objPreimage (a y)
  let e (y : Y.obj) := (F.onFiber (Y.p.obj y)).objObjPreimageIso (a y)
  exact equivalenceOver_of_preimages F (fun y => (b y).val) (fun y => (b y).property)
    (fun y => Fiber.fiberInclusion.mapIso (e y)) (fun y => (e y).hom.property)

section Sections

/-- Restriction of based functors along `i`, acting on transformations by left whiskering. -/
def BasedFunctor.precompOver (i : Z ⥤ᵇ X) (Y : BasedCategory.{v₂, u₂} C) :
    (X ⥤ᵇ Y) ⥤ (Z ⥤ᵇ Y) where
  obj F := i.comp F
  map α := BasedCategory.whiskerLeft i α

private def postcompOver (Z : BasedCategory.{v₃, u₃} C) (F : X ⥤ᵇ Y) :
    (Z ⥤ᵇ X) ⥤ (Z ⥤ᵇ Y) where
  obj i := i.comp F
  map α := BasedCategory.whiskerRight α F
  map_id i := by
    apply BasedNatTrans.ext
    ext z
    exact F.toFunctor.map_id _
  map_comp α β := by
    apply BasedNatTrans.ext
    ext z
    exact F.toFunctor.map_comp _ _

private def postcompIso (Z : BasedCategory.{v₃, u₃} C) {F G : X ⥤ᵇ Y} (e : F ≅ G) :
    postcompOver Z F ≅ postcompOver Z G :=
  NatIso.ofComponents (fun i => (i.precompOver Y).mapIso e) (by
    intro i j α
    apply BasedNatTrans.ext
    ext z
    exact e.hom.toNatTrans.naturality (α.toNatTrans.app z))

private theorem postcomp_equivalence (Z : BasedCategory.{v₃, u₃} C) {F : X ⥤ᵇ Y}
    (hF : F.IsEquivalenceOver) : (postcompOver Z F).IsEquivalence := by
  obtain ⟨H, ⟨η⟩, ⟨ε⟩⟩ := hF
  exact IsEquivalence.mk' (postcompOver Z H) (postcompIso Z η).symm (postcompIso Z ε)

/-- A sieve on `U` as a full subcategory of `C/U`, with its inclusion over `C`. -/
def Sieve.basedInclusion {U : C} (R : Sieve U) :
    BasedCategory.ofFunctor R.arrows.diagram ⥤ᵇ BasedCategory.ofFunctor (Over.forget U) where
  toFunctor := ObjectProperty.ι (fun f : Over U => R f.hom)
  w := rfl

/-- A category fibered in groupoids is a stack for `J` when for every covering sieve
`R` on `U`, restriction of sections from `C/U` to `R` is an equivalence. Full faithfulness
expresses descent of morphisms, and essential surjectivity expresses effective descent of
objects. Sections and their morphisms are functors and natural transformations over `C`. -/
def BasedCategory.IsStackInGroupoids (X : BasedCategory.{v₁, u₁} C)
    (J : GrothendieckTopology C) : Prop :=
  X.p.IsFibered ∧ (∀ U, IsGroupoid (X.p.Fiber U)) ∧
    ∀ (U : C) (R : Sieve U), R ∈ J U → (R.basedInclusion.precompOver X).IsEquivalence

private theorem restriction_equivalence {W : BasedCategory C} (i : Z ⥤ᵇ W) {F : X ⥤ᵇ Y}
    (hF : F.IsEquivalenceOver) (hi : (i.precompOver X).IsEquivalence) :
    (i.precompOver Y).IsEquivalence := by
  have := postcomp_equivalence Z hF
  have := postcomp_equivalence W hF
  have : (postcompOver W F ⋙ i.precompOver Y).IsEquivalence :=
    inferInstanceAs (i.precompOver X ⋙ postcompOver Z F).IsEquivalence
  exact Functor.isEquivalence_of_comp_left (postcompOver W F) _

/-- An equivalence over the underlying category of a site preserves and reflects the stack
condition for categories fibered in groupoids.

Source: The Stacks Project, revision `a04446e57ec1`,
[Tag 042X](https://stacks.math.columbia.edu/tag/042X) (not read; unverified). -/
theorem BasedFunctor.IsEquivalenceOver.isStackInGroupoids_iff [X.p.IsFibered] [Y.p.IsFibered]
    (hX : ∀ U, IsGroupoid (X.p.Fiber U)) (hY : ∀ U, IsGroupoid (Y.p.Fiber U))
    {F : X ⥤ᵇ Y} (hF : F.IsEquivalenceOver) (J : GrothendieckTopology C) :
    X.IsStackInGroupoids J ↔ Y.IsStackInGroupoids J := by
  constructor
  · exact fun h => ⟨inferInstance, hY, fun U R hR =>
      restriction_equivalence R.basedInclusion hF (h.2.2 U R hR)⟩
  · obtain ⟨H, η, ε⟩ := hF
    have hH : H.IsEquivalenceOver := ⟨F, ε, η⟩
    exact fun h => ⟨inferInstance, hX, fun U R hR =>
      restriction_equivalence R.basedInclusion hH (h.2.2 U R hR)⟩

end Sections

end CategoryTheory
