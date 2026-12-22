/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.PicardGroup
import MathlibExt.AlgebraicGeometry.ProperDescent
public import MathlibExt.AlgebraicGeometry.EquivariantCharacterLineModels

/-!
# The Cartesian module of character sections

Over an affine point of the quotient, take the equivariant functions on its torsor. Pullback
along the map of total torsors defines restriction. To prove local freeness, pair the character
with its inverse: their product is invariant, so it descends to the parameter scheme.

On an affine faithfully flat cover with a chosen torsor point, the torsor is a product with `Gm`.
There the character itself is an equivariant function with value one at the identity. Flat base
change for global sections and for equalizers shows that the original weight sections generate
the unit ideal on this cover. Applying this to both weights and descending the product ideal
gives mutually inverse submodules. The same product identity makes every restriction a scalar
extension, including along nonflat maps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WantedExt.AlgebraicGeometry.EquivariantCharacterSources

/-! ## Restriction maps on the original torsors -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels AlgebraicEquivariantChowModels
open GroupTorsorGeometry EquivariantCharacterLineModels StackAffineModules StackCycleGeometry

variable {X : Over base} [ModObj Gm X] (Q : EquivariantSource X)

private abbrev pointTorsor (a : AffinePoint Q.quotient.stack) :=
  ((Q.quotient.fibre a.obj.base).functor.obj a.obj.fiber).torsor

private def totalAt (T : Over base) : Q.quotient.stack.Fibre T ⥤ Over base :=
  (Q.quotient.fibre T).functor ⋙ {
    obj := fun P => P.torsor.total
    map := fun f => f.iso.hom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

private abbrev reindexMap {T V : Over base} (f : V ⟶ T) (x : Q.quotient.stack.Fibre T) :=
  (Q.quotient.restriction f x).iso.hom ≫ (Q.quotient.reindex f x).original Gm

private theorem torsorMap_id (a : AffinePoint Q.quotient.stack) :
    torsorMap Q (𝟙 a) = 𝟙 (pointTorsor Q a).total := by
  let e := Cat.Hom.toNatIso (Q.quotient.stack.toPseudofunctor.mapId ⟨op a.obj.base⟩)
  change (totalAt Q _).map (e.inv.app _) ≫ reindexMap Q (𝟙 _) _ = _
  rw [show reindexMap Q (𝟙 _) _ = (totalAt Q _).map (e.hom.app a.obj.fiber) from
    Q.quotient.identity_normalized _ _, ← CategoryTheory.Functor.map_comp, e.inv_hom_id_app]
  exact (totalAt Q _).map_id _

private theorem torsorMap_comp {a b c : AffinePoint Q.quotient.stack} (f : a ⟶ b) (g : b ⟶ c) :
    torsorMap Q (f ≫ g) = torsorMap Q f ≫ torsorMap Q g := by
  let F := Q.quotient.stack.toPseudofunctor
  let e := Cat.Hom.toNatIso (F.mapComp g.hom.base.op.toLoc f.hom.base.op.toLoc)
  let p := (F.map f.hom.base.op.toLoc).toFunctor.map g.hom.fiber
  change (totalAt Q _).map (f.hom.fiber ≫ p ≫ e.inv.app c.obj.fiber) ≫
      reindexMap Q (f.hom.base ≫ g.hom.base) c.obj.fiber =
    ((totalAt Q _).map f.hom.fiber ≫ reindexMap Q f.hom.base b.obj.fiber) ≫
      (totalAt Q _).map g.hom.fiber ≫ reindexMap Q g.hom.base c.obj.fiber
  have hcomp : reindexMap Q (f.hom.base ≫ g.hom.base) c.obj.fiber =
      (totalAt Q _).map (e.hom.app _) ≫ reindexMap Q f.hom.base _ ≫ reindexMap Q g.hom.base _ :=
    Q.quotient.composition_normalized _ _ _
  have hnat : (totalAt Q _).map p ≫ reindexMap Q f.hom.base _ =
      reindexMap Q f.hom.base _ ≫ (totalAt Q _).map g.hom.fiber :=
    Q.quotient.arrow_naturality _ _
  have he : (totalAt Q _).map (e.inv.app c.obj.fiber) ≫ (totalAt Q _).map (e.hom.app _) = 𝟙 _ :=
    ((totalAt Q _).map_comp _ _).symm.trans
      (((totalAt Q _).congr_map (e.inv_hom_id_app _)).trans ((totalAt Q _).map_id _))
  rw [hcomp]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% he]
  simpa only [Category.assoc] using
    ((totalAt Q _).map f.hom.fiber ≫= (hnat =≫ reindexMap Q g.hom.base c.obj.fiber))

private theorem torsorMap_over {a b : AffinePoint Q.quotient.stack} (f : a ⟶ b) :
    torsorMap Q f ≫ (pointTorsor Q b).projection = (pointTorsor Q a).projection ≫ f.hom.base := by
  let u := (Q.quotient.fibre a.obj.base).functor.map f.hom.fiber
  let v := Q.quotient.restriction f.hom.base b.obj.fiber
  let R := Q.quotient.reindex f.hom.base b.obj.fiber
  change (u.iso.hom ≫ v.iso.hom ≫ R.original Gm) ≫ _ = _
  simp only [Category.assoc]
  rw [R.square, ← Category.assoc v.iso.hom, show v.iso.hom ≫ R.torsor.projection = _ from v.over,
    ← Category.assoc u.iso.hom, u.over]

private theorem torsorMap_equivariant {a b : AffinePoint Q.quotient.stack} (f : a ⟶ b) :
    IsModHom Gm (torsorMap Q f) := by
  let u := (Q.quotient.fibre a.obj.base).functor.map f.hom.fiber
  let v := Q.quotient.restriction f.hom.base b.obj.fiber
  let R := Q.quotient.reindex f.hom.base b.obj.fiber
  let _ : IsModHom Gm u.iso.hom := ⟨u.equivariant⟩
  let _ : IsModHom Gm v.iso.hom := ⟨v.equivariant⟩
  let _ : IsModHom Gm (R.original Gm) := ⟨R.action⟩
  exact inferInstanceAs (IsModHom Gm (u.iso.hom ≫ v.iso.hom ≫ R.original Gm))

private theorem appTop_comp {U V W : Over base} (f : U ⟶ V) (g : V ⟶ W) (r : Γ(W.left, ⊤)) :
    (f ≫ g).left.appTop r = f.left.appTop (g.left.appTop r) := by
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

private theorem pullSection {T V : Over base} {P : Torsor Gm T} {D : Torsor Gm V}
    (u : D.total ⟶ P.total) [IsModHom Gm u] (chi : Character Gm) (s : Γ(P.total.left, ⊤))
    (hs : IsCharacterSection chi P s) : IsCharacterSection chi D (u.left.appTop s) := by
  let z : Γ(Gm.left, ⊤) := chi.map.left.appTop (gmUnit : Γ(Gm.left, ⊤))
  have hc : (Gm ◁ u).left.appTop (characterFunction chi P.total) = characterFunction chi D.total :=
    (appTop_comp _ _ z).symm.trans (congrArg (fun f => f.left.appTop z) (whiskerLeft_fst Gm u))
  have hp : (Gm ◁ u).left.appTop ((snd Gm P.total).left.appTop s) =
      (snd Gm D.total).left.appTop (u.left.appTop s) := by
    rw [← appTop_comp, whiskerLeft_snd, appTop_comp]
  change γ[Gm,D.total].left.appTop (u.left.appTop s) = _
  rw [← appTop_comp, IsModHom.smul_hom, appTop_comp]
  change γ[Gm,P.total].left.appTop s = _ at hs
  rw [hs, map_mul]
  exact congrArg₂ (· * ·) hc hp

private abbrev sectionsAt (chi : Character Gm) (a : (AffinePoint Q.quotient.stack)ᵒᵖ) :
    ModuleCat ((rings Q.quotient.stack).obj a) := by
  let P := pointTorsor Q a.unop
  letI := P.projection.left.appTop.hom.toAlgebra
  exact ModuleCat.of Γ(a.unop.obj.base.left, ⊤) (characterSections chi P)

private def restrictionHom (chi : Character Gm) {a b : (AffinePoint Q.quotient.stack)ᵒᵖ}
    (f : a ⟶ b) : sectionsAt Q chi a ⟶
      (ModuleCat.restrictScalars ((rings Q.quotient.stack).map f).hom).obj (sectionsAt Q chi b) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars
        ((rings Q.quotient.stack).map f).hom).obj (sectionsAt Q chi b)) {
    toFun := fun s => ⟨(torsorMap Q f.unop).left.appTop s.val, by
      let _ := torsorMap_equivariant Q f.unop
      exact pullSection (P := pointTorsor Q a.unop) (D := pointTorsor Q b.unop)
        (torsorMap Q f.unop) chi s.val s.property⟩
    map_add' := fun s t => Subtype.ext (map_add (torsorMap Q f.unop).left.appTop.hom s.val t.val)
    map_smul' := by
      intro r s
      apply Subtype.ext
      let u := torsorMap Q f.unop
      change u.left.appTop.hom ((pointTorsor Q a.unop).projection.left.appTop r * s.val) =
        (pointTorsor Q b.unop).projection.left.appTop (f.unop.hom.base.left.appTop r) * _
      rw [map_mul]
      exact congrArg (· * _) ((appTop_comp u _ r).symm.trans
        ((congrArg (fun j => j.left.appTop r) (torsorMap_over Q f.unop)).trans
          (appTop_comp _ _ r))) }

set_option maxHeartbeats 800000 in
-- The presheaf laws compare semilinear maps through the slice and its ring presheaf.
private def sectionsPresheaf (chi : Character Gm) : ModulePresheaf Q.quotient.stack where
  obj := sectionsAt Q chi
  map := restrictionHom Q chi
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    change (torsorMap Q (𝟙 a.unop)).left.appTop s.val = s.val
    rw [torsorMap_id]; simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact (congrArg (fun k => k.left.appTop s.val) (torsorMap_comp Q g.unop f.unop)).trans
      (appTop_comp _ _ _)
end

/-! ## Descent of scalars and affine splitting covers -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels GroupTorsorGeometry

private theorem scalar_desc {U V : Scheme.{0}} (f : U ⟶ V) [EffectiveEpi f] (s : Γ(U, ⊤))
    (hs : ∀ {Z : Scheme.{0}} (p q : Z ⟶ U), p ≫ f = q ≫ f → p.appTop s = q.appTop s) :
    ∃! r : Γ(V, ⊤), f.appTop r = s := by
  let a := (AffineSpace.toSpecMvPolyIntEquiv Unit).symm (fun _ => s)
  have compat {Z : Scheme.{0}} (p q : Z ⟶ U) (h : p ≫ f = q ≫ f) : p ≫ a = q ≫ a := by
    apply (AffineSpace.toSpecMvPolyIntEquiv Unit).injective
    funext i
    simpa only [AffineSpace.toSpecMvPolyIntEquiv_comp, a, Equiv.apply_symm_apply] using hs p q h
  let d := EffectiveEpi.desc f a compat
  have hd : f ≫ d = a := EffectiveEpi.fac _ _ _
  refine ⟨AffineSpace.toSpecMvPolyIntEquiv Unit d (), ?_, ?_⟩
  · simpa only [AffineSpace.toSpecMvPolyIntEquiv_comp, a, Equiv.apply_symm_apply] using
      congrArg (fun g => AffineSpace.toSpecMvPolyIntEquiv Unit g ()) hd
  · intro r hr
    let b := (AffineSpace.toSpecMvPolyIntEquiv Unit).symm (fun _ => r)
    have hb : f ≫ b = a := by
      apply (AffineSpace.toSpecMvPolyIntEquiv Unit).injective
      funext i
      simpa only [AffineSpace.toSpecMvPolyIntEquiv_comp, b, a, Equiv.apply_symm_apply] using hr
    simpa only [b, Equiv.apply_symm_apply] using congrArg
      (fun g => AffineSpace.toSpecMvPolyIntEquiv Unit g ()) ((cancel_epi f).mp (hb.trans hd.symm))

private theorem descend_invariant {T : Over base} (P : Torsor Gm T) (s : Γ(P.total.left, ⊤))
    (hs : P.action.smul.left.appTop s = (snd Gm P.total).left.appTop s) :
    ∃! r : Γ(T.left, ⊤), P.projection.left.appTop r = s := by
  apply scalar_desc _ _
  intro Z p q h
  let m := pullback.lift p q h ≫ inv (relation Gm P.action.smul P.projection P.invariant)
  have hm : m ≫ relation Gm P.action.smul P.projection P.invariant = pullback.lift p q h := by
    simp [m]
  have hp : m ≫ (snd Gm P.total).left = p := by
    simpa only [relation, Category.assoc, pullback.lift_fst] using hm =≫ pullback.fst _ _
  have hq : m ≫ P.action.smul.left = q := by
    simpa only [relation, Category.assoc, pullback.lift_snd] using hm =≫ pullback.snd _ _
  rw [← hp, ← hq]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg (fun x => m.appTop x) hs.symm

private theorem affine_split_cover {T : Over base} [IsAffine T.left] (P : Torsor Gm T) :
    ∃ (U : Scheme.{0}) (u : U ⟶ P.total.left), IsAffine U ∧
      Surjective (u ≫ P.projection.left) ∧ Flat (u ≫ P.projection.left) := by
  let f := P.projection.left
  obtain ⟨V, hV, h⟩ := f.isOpenMap.exists_opens_image_eq_of_prespectralSpace
    f.continuous (by simp) isOpen_univ isCompact_univ
  change P.total.left.Opens at V
  let _ : CompactSpace V := isCompact_iff_compactSpace.mp hV
  obtain ⟨U, p, hp, hl, hU⟩ := V.toScheme.exists_hom_isAffine_of_isZariskiLocalAtSource (P := @Flat)
  have hsurj : Surjective (V.ι ≫ f) := ⟨fun t => by
    obtain ⟨x, hx, e⟩ := h.ge (Set.mem_univ t)
    exact ⟨⟨x, hx⟩, e⟩⟩
  refine ⟨U, p ≫ V.ι, hU, ?_, inferInstance⟩
  rw [Category.assoc]
  exact ⟨hsurj.1.comp hp.1⟩

private theorem rank_one_chart (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] (q : PrimeSpectrum R) :
    ∃ f : R, f ∉ q.asIdeal ∧ Nonempty (Module.Basis (Fin 1) (Localization.Away f)
      (LocalizedModule.Away f M)) := by
  obtain ⟨s, hs, hfree⟩ := Module.Invertible.exists_finset_free_localization R M
  have hex : ∃ f ∈ s, f ∉ q.asIdeal := by
    by_contra! h
    exact q.isPrime.ne_top (top_unique (hs ▸ Ideal.span_le.mpr h))
  obtain ⟨f, hfs, hf⟩ := hex
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp (hfree f hfs)
  exact ⟨f, hf, ⟨(Module.Basis.singleton (Fin 1) (Localization.Away f)).map e.symm⟩⟩
end

/-! ## The coordinate unit is multiplicative -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels GroupTorsorGeometry
open EquivariantCharacterLineModels
open scoped TensorProduct

private abbrev coord {A : Type} [CommRing A] (x : A) := (Scheme.ΓSpecIso (.of A)).inv x

private theorem coord_pull {A B : Type} [CommRing A] [CommRing B] (k : A →+* B) (v : A) :
    (Spec.map (CommRingCat.ofHom k)).appTop (coord v) = coord (k v) :=
  congrArg (fun a : CommRingCat.of A ⟶ Γ(Spec (.of B), ⊤) => a v)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom k)).symm

private theorem gmUnit_coord : (gmUnit : Γ(Gm.left, ⊤)) = coord (LaurentPolynomial.T 1) :=
  congrArg (fun t => (Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))).inv t)
    (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit_spec

private theorem coord_coproduct : μ[Gm].left.appTop (gmUnit : Γ(Gm.left, ⊤)) =
    (fst Gm Gm).left.appTop (gmUnit : Γ(Gm.left, ⊤)) *
    (snd Gm Gm).left.appTop (gmUnit : Γ(Gm.left, ⊤)) := by
  let L := LaurentPolynomial ℂ
  let t : L := LaurentPolynomial.T 1
  let e := pullbackSpecIso ℂ L L
  have h (a : Γ(Gm.left, ⊤)) : (fst Gm Gm).left.appTop a =
      e.hom.appTop ((Spec.map (CommRingCat.ofHom
        Algebra.TensorProduct.includeLeftRingHom)).appTop a) :=
    congrArg (fun j => j.appTop a) (pullbackSpecIso_hom_fst ℂ L L).symm
  have k (a : Γ(Gm.left, ⊤)) : (snd Gm Gm).left.appTop a =
      e.hom.appTop ((Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := ℂ) (A := L) (B := L)).toRingHom)).appTop a) :=
    congrArg (fun j => j.appTop a) (pullbackSpecIso_hom_snd ℂ L L).symm
  change (e.hom ≫ Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom ℂ L).toRingHom)).appTop _ = _
  rw [h, k, gmUnit_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coord_pull, coord_pull,
    coord_pull]
  let v := (e.hom.appTop.hom).comp (Scheme.ΓSpecIso (.of (L ⊗[ℂ] L))).inv.hom
  change v (Coalgebra.comul (R := ℂ) t) = v (t ⊗ₜ[ℂ] 1) * v (1 ⊗ₜ[ℂ] t)
  rw [← v.map_mul]
  apply congrArg v
  rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  exact LaurentPolynomial.comul_T (R := ℂ) (A := ℂ) 1

private def value {Z : Over base} (chi : Character Gm) (g : Z ⟶ Gm) : Γ(Z.left, ⊤)ˣ :=
  Units.map (g ≫ chi.map).left.appTop.hom.toMonoidHom gmUnit

private theorem value_mul {Z : Over base} (chi : Character Gm) (g h : Z ⟶ Gm) :
    value chi (g * h) = value chi g * value chi h := by
  let g' := g ≫ chi.map
  let h' := h ≫ chi.map
  have m : (g * h) ≫ chi.map = g' * h' := MonObj.mul_comp g h chi.map
  apply Units.ext
  change ((g * h) ≫ chi.map).left.appTop (gmUnit : Γ(Gm.left, ⊤)) =
    g'.left.appTop _ * h'.left.appTop _
  rw [m, Hom.mul_def, Over.comp_left, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, coord_coproduct,
    map_mul]
  congr 1
  · exact congrArg (fun f : Z ⟶ Gm => f.left.appTop (gmUnit : Γ(Gm.left, ⊤))) (lift_fst g' h')
  · exact congrArg (fun f : Z ⟶ Gm => f.left.appTop (gmUnit : Γ(Gm.left, ⊤))) (lift_snd g' h')
end

/-! ## The regular action on the split torsor -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels GroupTorsorGeometry

private abbrev unitValue {Z : Over base} (g : Z ⟶ Gm) (z : Γ(Gm.left, ⊤)ˣ) :=
  Units.map g.left.appTop.hom.toMonoidHom z

private abbrev GroupLikeUnit (z : Γ(Gm.left, ⊤)ˣ) :=
  ∀ (Z : Over base) (g h : Z ⟶ Gm), unitValue (g * h) z = unitValue g z * unitValue h z

private theorem groupLike_inv {z : Γ(Gm.left, ⊤)ˣ} (h : GroupLikeUnit z) : GroupLikeUnit z⁻¹ := by
  intro Z g k
  calc
    _ = (unitValue (g * k) z)⁻¹ := map_inv _ _
    _ = (unitValue g z * unitValue k z)⁻¹ := congrArg Inv.inv (h Z g k)
    _ = (unitValue g z)⁻¹ * (unitValue k z)⁻¹ := mul_inv ..
    _ = _ := congrArg₂ (· * ·) (map_inv _ _).symm (map_inv _ _).symm

private theorem unitValue_one {z : Γ(Gm.left, ⊤)ˣ} (hz : GroupLikeUnit z) (Z : Over base) :
    unitValue (1 : Z ⟶ Gm) z = 1 := by
  have h := hz Z 1 1
  rw [_root_.one_mul] at h
  exact mul_left_cancel (a := unitValue (1 : Z ⟶ Gm) z) (h.symm.trans (_root_.mul_one _).symm)

private def regularAction (U : Over base) : Gm ⊗ (Gm ⊗ U) ⟶ Gm ⊗ U :=
  lift (fst Gm _ * (snd Gm _ ≫ fst Gm U)) (snd Gm _ ≫ snd Gm U)

private theorem regularAction_over (U : Over base) : regularAction U ≫ snd Gm U =
    snd Gm _ ≫ snd Gm U := lift_snd _ _

private theorem regularAction_eigen (U : Over base) (z : Γ(Gm.left, ⊤)ˣ) (hz : GroupLikeUnit z) :
    (regularAction U).left.appTop ((fst Gm U).left.appTop z.val) =
      (fst Gm (Gm ⊗ U)).left.appTop z.val *
        (snd Gm _).left.appTop ((fst Gm U).left.appTop z.val) := by
  have hp := congrArg (fun f => f.left.appTop z.val) (lift_fst
    (fst Gm (Gm ⊗ U) * (snd Gm _ ≫ fst Gm U)) (snd Gm _ ≫ snd Gm U))
  have hm := congrArg Units.val (hz _ (fst Gm _) (snd Gm _ ≫ fst Gm U))
  change ((regularAction U ≫ fst Gm U).left.appTop z.val) = _ at hp
  change _ = (fst Gm (Gm ⊗ U)).left.appTop z.val * (snd Gm _ ≫ fst Gm U).left.appTop z.val at hm
  rw [appTop_comp] at hp
  rw [appTop_comp] at hm
  exact hp.trans hm

private theorem lift_splitAction {T U : Over base} (P : Torsor Gm T) (u : U ⟶ P.total)
    {Z : Over base} (a : Z ⟶ Gm ⊗ U) :
    a ≫ (Gm ◁ u) ≫ P.action.smul = (a ≫ fst Gm U) • (a ≫ snd Gm U ≫ u) := by
  change _ = lift _ _ ≫ _
  rw [← Category.assoc]
  congr 1
  ext <;> simp

private theorem regularAction_natural {T U : Over base} (P : Torsor Gm T) (u : U ⟶ P.total) :
    regularAction U ≫ (Gm ◁ u) ≫ P.action.smul =
      (Gm ◁ ((Gm ◁ u) ≫ P.action.smul)) ≫ P.action.smul := by
  let g : Gm ⊗ (Gm ⊗ U) ⟶ Gm := fst Gm (Gm ⊗ U)
  let k : Gm ⊗ (Gm ⊗ U) ⟶ Gm ⊗ U := snd Gm (Gm ⊗ U)
  have e : Gm ◁ ((Gm ◁ u) ≫ P.action.smul) = lift g (k ≫ (Gm ◁ u) ≫ P.action.smul) := by
    ext <;> simp [g, k]
  rw [lift_splitAction P, e, lift_splitAction P]
  change (regularAction U ≫ fst Gm U) • ((regularAction U ≫ snd Gm U) ≫ u) = g • _
  rw [regularAction_over, show regularAction U ≫ fst Gm U = g * (k ≫ fst Gm U) from lift_fst _ _,
    Category.assoc k (snd Gm U) u]
  exact (Hom.mulAction (M := Gm) (X := P.total) (Gm ⊗ (Gm ⊗ U))).mul_smul
    g (k ≫ fst Gm U) (k ≫ snd Gm U ≫ u)
end

/-! ## Pullback squares and flat base change of global sections -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels GroupTorsorGeometry

private theorem whiskerSquare {G U V : Over base} (u : U ⟶ V) : IsPullback
    (G ◁ u).left (snd G U).left (snd G V).left u.left := by
  apply IsPullback.of_right (h₁₂ := (fst G V).left) (v₁₃ := G.hom) (h₂₂ := V.hom)
  · rw [← Over.comp_left, whiskerLeft_fst, Over.w]
    exact IsPullback.of_hasPullback G.hom U.hom
  · exact congrArg Over.Hom.left (whiskerLeft_snd G u)
  · exact IsPullback.of_hasPullback G.hom V.hom

private theorem relationSquare {T : Over base} (P : Torsor Gm T) :
    IsPullback P.action.smul.left (snd Gm P.total).left P.projection.left P.projection.left := by
  apply IsPullback.flip
  apply IsPullback.of_iso_pullback ⟨(congrArg Over.Hom.left P.invariant).symm⟩
    (asIso (relation Gm P.action.smul P.projection P.invariant))
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

private abbrev splitMap {T U : Over base} (P : Torsor Gm T) (u : U ⟶ P.total) :=
  (Gm ◁ u) ≫ P.action.smul

private theorem splitSquare {T U : Over base} (P : Torsor Gm T) (u : U ⟶ P.total) :
    IsPullback (splitMap P u).left (snd Gm U).left P.projection.left (u ≫ P.projection).left :=
  (whiskerSquare u).paste_horiz (relationSquare P)

private theorem groupAffine : IsAffineHom Gm.hom := by
  have _ : IsAffine Gm.left := inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial ℂ))))
  have _ : IsAffine base := inferInstanceAs (IsAffine (Spec (.of ℂ)))
  exact isAffineHom_of_isAffine Gm.hom

private theorem split_qcqs {T U : Over base} [IsAffine U.left] (P : Torsor Gm T)
    (u : U ⟶ P.total) [Surjective (u ≫ P.projection).left] [Flat (u ≫ P.projection).left]
    [QuasiCompact (u ≫ P.projection).left] [IsAffine T.left] :
    CompactSpace P.total.left ∧ QuasiSeparatedSpace P.total.left := by
  have s := splitSquare P u
  have gmAff : IsAffineHom Gm.hom := groupAffine
  have sndAff : IsAffineHom (pullback.snd Gm.hom U.hom) :=
    MorphismProperty.pullback_snd _ _ gmAff
  have hsep : IsSeparated P.projection.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsSeparated) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) s.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    (IsSeparated.of_isAffineHom (pullback.snd Gm.hom U.hom))
  have hsurj : Surjective (splitMap P u).left := MorphismProperty.of_isPullback
    (P := @Surjective) s.flip (inferInstanceAs (Surjective (u ≫ P.projection).left))
  let _ : CompactSpace (Gm ⊗ U).left := QuasiCompact.compactSpace_of_compactSpace
    (pullback.snd Gm.hom U.hom)
  exact ⟨hsurj.1.compactSpace (splitMap P u).left.continuous,
    quasiSeparatedSpace_of_quasiSeparated P.projection.left⟩

private theorem sections_pushout {X Y S T : Scheme.{0}} {f : T ⟶ S} {g : Y ⟶ X}
    {iX : X ⟶ S} {iY : Y ⟶ T} (H : IsPullback g iY iX f) [IsAffine S] [IsAffine T]
    [Flat f] [CompactSpace X] [QuasiSeparatedSpace X] :
    IsPushout iX.appTop f.appTop g.appTop iY.appTop := by
  have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
    (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) (by simp) (by simp) (by simp)
    (isAffineOpen_top S) (isAffineOpen_top T) isCompact_univ isQuasiSeparated_univ
  have ht {A B : Scheme.{0}} (k : A ⟶ B) (hh : (⊤ : A.Opens) ≤ k ⁻¹ᵁ ⊤) :
      k.appLE ⊤ ⊤ hh = k.appTop := k.appLE_eq_app
  simpa only [ht] using (isIso_pushoutSection_iff ..).mp h
end

/-! ## Weight submodules and their scalar maps -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels GroupTorsorGeometry
open scoped TensorProduct Pointwise

private def pullLinear {T U V : Scheme.{0}} (u : U ⟶ T) (v : V ⟶ T) (h : V ⟶ U)
    (w : h ≫ u = v) : letI := u.appTop.hom.toAlgebra; letI := v.appTop.hom.toAlgebra
    Γ(U, ⊤) →ₗ[Γ(T, ⊤)] Γ(V, ⊤) := by
  letI := u.appTop.hom.toAlgebra
  letI := v.appTop.hom.toAlgebra
  exact {
    toFun := h.appTop.hom
    map_add' := map_add _
    map_smul' := fun r x => by
      change h.appTop.hom (u.appTop r * x) = v.appTop r * _
      rw [map_mul, ← w, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] }

private theorem tensor_chart {R A B Y : CommRingCat.{0}} (p : R ⟶ A) (q : R ⟶ B)
    (i : A ⟶ Y) (j : B ⟶ Y) (h : IsPushout p q i j) :
    letI := p.hom.toAlgebra; letI := q.hom.toAlgebra; letI := j.hom.toAlgebra
    ∃ e : B ⊗[R] A ≃ₗ[B] Y, ∀ a, e (1 ⊗ₜ[R] a) = i a := by
  algebraize [q.hom, p.hom, j.hom, i.hom, j.hom.comp q.hom]
  have hi : IsScalarTower R A Y := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w.symm)
  have hpo : Algebra.IsPushout R B A Y := CommRingCat.isPushout_iff_isPushout.mp h.flip
  refine ⟨hpo.out.equiv, fun a => ?_⟩
  exact (hpo.out.equiv_tmul (1 : B) a).trans (_root_.one_smul B _)

private abbrev scalarBase {U V : Over base} (r : U ⟶ V) := r.left.appTop.hom.toAlgebra

private def weight {T : Over base} (P : Torsor Gm T) (z : Γ(Gm.left, ⊤)ˣ) :
    letI := scalarBase P.projection; Submodule Γ(T.left, ⊤) Γ(P.total.left, ⊤) := by
  let p := P.projection
  let b := snd Gm P.total ≫ p
  letI := scalarBase p
  letI := scalarBase b
  let l := pullLinear p.left b.left P.action.smul.left (congrArg Over.Hom.left P.invariant)
  let r := pullLinear p.left b.left (snd Gm P.total).left rfl
  exact LinearMap.eqLocus l (((fst Gm P.total).left.appTop (z : Γ(Gm.left, ⊤))) • r)

private theorem mem_weight {T : Over base} (P : Torsor Gm T) (z : Γ(Gm.left, ⊤)ˣ)
    (a : Γ(P.total.left, ⊤)) : a ∈ weight P z ↔ P.action.smul.left.appTop a =
      (fst Gm P.total).left.appTop (z : Γ(Gm.left, ⊤)) * (snd Gm P.total).left.appTop a := Iff.rfl
end

/-! ## Flat base change for the weight equalizer -/

section
open TensorProduct
open scoped TensorProduct

private theorem flat_equalizer_generators {R B A D Y Z : Type} [CommRing R] [CommRing B]
    [Algebra R B] [Module.Flat R B] [AddCommGroup A] [Module R A] [AddCommGroup D] [Module R D]
    [AddCommGroup Y] [Module B Y] [AddCommGroup Z] [Module B Z]
    (f g : A →ₗ[R] D) (F G : Y →ₗ[B] Z) (e : B ⊗[R] A ≃ₗ[B] Y) (d : B ⊗[R] D ≃ₗ[B] Z)
    (hf : ∀ a, F (e (1 ⊗ₜ[R] a)) = d (1 ⊗ₜ[R] f a))
    (hg : ∀ a, G (e (1 ⊗ₜ[R] a)) = d (1 ⊗ₜ[R] g a))
    (v : Y →ₗ[B] B) (y : Y) (h : F y = G y) (hy : v y = 1) :
    Ideal.span ((fun a => v (e (1 ⊗ₜ[R] a))) '' (LinearMap.eqLocus f g : Set A)) = ⊤ := by
  let E := LinearMap.eqLocus f g
  let I := Ideal.span ((fun a => v (e (1 ⊗ₜ[R] a))) '' (E : Set A))
  have comm (f : A →ₗ[R] D) (F : Y →ₗ[B] Z) (hh : ∀ a, F (e (1 ⊗ₜ[R] a)) = d (1 ⊗ₜ[R] f a))
      (x : B ⊗[R] A) : d (AlgebraTensorModule.lTensor B B f x) = F (e x) := by
    induction x using TensorProduct.inductionOn with
    | add x z hx hz => simp only [map_add, hx, hz]
    | tmul b a =>
      have hx := congrArg (b • ·) (hh a).symm
      simpa only [← map_smul, AlgebraTensorModule.lTensor_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hx
  have hm : e.symm y ∈ LinearMap.eqLocus (AlgebraTensorModule.lTensor B B f)
      (AlgebraTensorModule.lTensor B B g) := by
    apply d.injective
    rw [comm f F hf, comm g G hg, e.apply_symm_apply, h]
  rw [Module.Flat.eqLocus_lTensor_eq] at hm
  obtain ⟨w, hw⟩ := hm
  have mem (z : B ⊗[R] E) : v (e (AlgebraTensorModule.lTensor B B E.subtype z)) ∈ I := by
    induction z using TensorProduct.inductionOn with
    | add x z hx hz => simpa only [map_add] using I.add_mem hx hz
    | tmul b a =>
      have h1 : v (e (1 ⊗ₜ[R] a.val)) ∈ I := Ideal.subset_span ⟨a.val, a.property, rfl⟩
      rw [AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply,
        show (b ⊗ₜ[R] a.val) = b • ((1 : B) ⊗ₜ[R] a.val) by rw [smul_tmul', smul_eq_mul, mul_one],
        e.map_smul, v.map_smul]
      exact I.smul_mem b h1
  apply (Ideal.eq_top_iff_one _).mpr
  change (1 : B) ∈ I
  have hmem := mem w
  rw [show (AlgebraTensorModule.lTensor B B E.subtype) w = e.symm y from hw,
    e.apply_symm_apply, hy] at hmem
  exact hmem
end

/-! ## Descent of the product ideal -/

section
open TensorProduct
open scoped Pointwise TensorProduct

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

private theorem mul_eq_one_of_cover {A : Type} [CommRing A] [Algebra R A]
    [Module.FaithfullyFlat R B] (v : A →ₐ[R] B) (I J : Submodule R A)
    (hIJ : I * J ≤ 1) (hI : Ideal.span (v '' (I : Set A)) = ⊤)
    (hJ : Ideal.span (v '' (J : Set A)) = ⊤) : I * J = 1 := by
  classical
  let K : Ideal R := (I * J).comap (Algebra.linearMap R A)
  have hprod (x : I) (y : J) : v x.val * v y.val ∈ K.map (algebraMap R B) := by
    have hxy : x.val * y.val ∈ I * J := Submodule.mul_mem_mul x.property y.property
    obtain ⟨r, hr⟩ := (Submodule.one_eq_range (R := R) (A := A) ▸ hIJ hxy :
      x.val * y.val ∈ LinearMap.range (Algebra.linearMap R A))
    have hr' : algebraMap R A r = x.val * y.val := hr
    have hrK : r ∈ K := by change algebraMap R A r ∈ I * J; rw [hr']; exact hxy
    rw [← map_mul, ← hr', AlgHom.commutes]
    exact Ideal.mem_map_of_mem _ hrK
  have hK : K.map (algebraMap R B) = ⊤ := by
    apply top_unique
    calc
      ⊤ = Ideal.span (v '' (I : Set A)) * Ideal.span (v '' (J : Set A)) := by
        rw [hI, hJ, Ideal.top_mul]
      _ ≤ _ := by
        rw [Ideal.span_mul_span, Ideal.span_le]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact hprod ⟨x, hx⟩ ⟨y, hy⟩
  have htop : K = ⊤ := by rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) K, hK]; rfl
  apply le_antisymm hIJ
  apply Submodule.one_le.mpr
  have h1 : (1 : R) ∈ K := htop.symm ▸ Submodule.mem_top
  change algebraMap R A 1 ∈ I * J at h1
  simpa only [map_one] using h1
end

/-! ## Base change from a perfect multiplication pairing -/

section
open scoped TensorProduct Pointwise

private theorem base_change_from_pairing {R S A B : Type} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra S B] [Algebra R S]
    (I J : Submodule R A) (I' J' : Submodule S B) [Module R I'] [IsScalarTower R S I']
    [Module.Invertible R I] [Module.Invertible S I'] (f : A →+* B) (hIJ : I * J = 1)
    (hIJ' : I' * J' ≤ 1) (hj : ∀ y ∈ J, f y ∈ J') (l : I →ₗ[R] I') (hl : ∀ x : I, (l x).val = f x) :
    IsBaseChange S l := by
  let L := l.liftBaseChange S
  have hs : Function.Surjective L := by
    intro z
    have mem : (1 : A) ∈ I * J := hIJ.symm ▸ Submodule.one_le.mp le_rfl
    have ex (a : A) (ha : a ∈ I * J) : ∃ w : S ⊗[R] I, (L w).val = f a * z.val := by
      refine Submodule.mul_induction_on
        (C := fun t => ∃ w : S ⊗[R] I, (L w).val = f t * z.val) ha ?_ ?_
      · intro x hx y hy
        have hz : z.val * f y ∈ I' * J' := Submodule.mul_mem_mul z.property (hj y hy)
        obtain ⟨r, hr⟩ := (Submodule.one_eq_range (R := S) (A := B) ▸ hIJ' hz :
          z.val * f y ∈ (Algebra.linearMap S B).range)
        refine ⟨r ⊗ₜ[R] (⟨x, hx⟩ : I), ?_⟩
        change (r • l ⟨x, hx⟩ : I').val = _
        rw [Submodule.coe_smul, Algebra.smul_def]
        change algebraMap S B r = _ at hr
        rw [hr, hl, map_mul]
        ring
      · rintro x y ⟨w, hw⟩ ⟨v, hv⟩
        refine ⟨w + v, ?_⟩
        simp only [map_add, Submodule.coe_add, hw, hv, add_mul]
    obtain ⟨w, hw⟩ := ex 1 mem
    exact ⟨w, Subtype.ext (by simpa only [map_one, one_mul] using hw)⟩
  have hb := Module.Invertible.bijective_of_surjective hs
  apply IsBaseChange.of_equiv (LinearEquiv.ofBijective L hb)
  intro x
  exact one_smul S (l x)
end

/-! ## Generators on a splitting cover -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels GroupTorsorGeometry
open scoped TensorProduct Pointwise

private theorem split_generators {T U : Over base} [IsAffine U.left] [IsAffine T.left]
    (P : Torsor Gm T) (u : U ⟶ P.total) [Flat (u ≫ P.projection).left]
    [Surjective (u ≫ P.projection).left] (z : Γ(Gm.left, ⊤)ˣ) (hz : GroupLikeUnit z) :
    Ideal.span (u.left.appTop '' (weight P z : Set Γ(P.total.left, ⊤))) = ⊤ := by
  let Y := Gm ⊗ U
  let Z := Gm ⊗ Y
  let D := Gm ⊗ P.total
  let p := P.projection
  let q := u ≫ p
  let a := splitMap P u
  let b := Gm ◁ a
  let py := snd Gm U
  let pd := snd Gm P.total ≫ p
  let pz := snd Gm Y ≫ py
  let sc : U ⟶ Y := lift (1 : U ⟶ Gm) (𝟙 U)
  have hsc : sc ≫ py = 𝟙 U := lift_snd _ _
  have hsa : sc ≫ a = u := by
    rw [show sc ≫ a = (sc ≫ fst Gm U) • (sc ≫ py ≫ u) from lift_splitAction P u sc,
      show sc ≫ fst Gm U = (1 : U ⟶ Gm) from lift_fst _ _, ← Category.assoc, hsc,
      Category.id_comp, _root_.one_smul]
  let R := Γ(T.left, ⊤)
  let B := Γ(U.left, ⊤)
  let _ := scalarBase p
  let _ := scalarBase q
  let _ := scalarBase py
  let _ := scalarBase pd
  let _ := scalarBase pz
  have hab : Module.Flat R B := q.left.flat_appTop
  obtain ⟨hqc, hqs⟩ := split_qcqs P u
  have gmAff : IsAffineHom Gm.hom := groupAffine
  have sndAff : IsAffineHom (pullback.snd Gm.hom P.total.hom) :=
    MorphismProperty.pullback_snd _ _ gmAff
  have _ : CompactSpace D.left := QuasiCompact.compactSpace_of_compactSpace
    (pullback.snd Gm.hom P.total.hom)
  have _ : QuasiSeparatedSpace D.left := quasiSeparatedSpace_of_quasiSeparated
    (pullback.snd Gm.hom P.total.hom)
  have H := splitSquare P u
  have H' : IsPullback b.left pz.left pd.left q.left := (whiskerSquare a).paste_vert H
  obtain ⟨e, he⟩ := tensor_chart _ _ _ _ (sections_pushout H)
  obtain ⟨d, hd⟩ := tensor_chart _ _ _ _ (sections_pushout H')
  let f := pullLinear p.left pd.left P.action.smul.left (congrArg Over.Hom.left P.invariant)
  let g := (fst Gm P.total).left.appTop z.val • pullLinear p.left pd.left (snd Gm P.total).left rfl
  let F := pullLinear py.left pz.left (regularAction U).left
    (congrArg Over.Hom.left (regularAction_over U))
  let G := (fst Gm Y).left.appTop z.val • pullLinear py.left pz.left (snd Gm Y).left rfl
  have hf (x : Γ(P.total.left, ⊤)) : F (e (1 ⊗ₜ[R] x)) = d (1 ⊗ₜ[R] f x) := by
    rw [he, hd]
    exact (appTop_comp _ _ x).symm.trans ((congrArg (fun k => k.left.appTop x)
      (regularAction_natural P u)).trans (appTop_comp _ _ x))
  have hg (x : Γ(P.total.left, ⊤)) : G (e (1 ⊗ₜ[R] x)) = d (1 ⊗ₜ[R] g x) := by
    rw [he, hd]
    change _ * (snd Gm Y).left.appTop (a.left.appTop x) =
      b.left.appTop.hom ((fst Gm P.total).left.appTop z.val * (snd Gm P.total).left.appTop x)
    rw [map_mul]
    apply congrArg₂ (· * ·)
    · exact ((appTop_comp b _ z.val).symm.trans
        (congrArg (fun k => k.left.appTop z.val) (whiskerLeft_fst Gm a))).symm
    · exact ((appTop_comp b _ x).symm.trans
        ((congrArg (fun k => k.left.appTop x) (whiskerLeft_snd Gm a)).trans
          (appTop_comp _ _ x))).symm
  let v : Γ(Y.left, ⊤) →ₗ[B] B := {
    toFun := sc.left.appTop.hom
    map_add' := map_add _
    map_smul' := fun r x => by
      change sc.left.appTop.hom (py.left.appTop r * x) = r * _
      rw [map_mul]
      congr 1
      rw [← appTop_comp, hsc]; simp }
  let y := (fst Gm U).left.appTop z.val
  have Hs := flat_equalizer_generators (R := R) (B := B) f g F G e d hf hg v y
    (regularAction_eigen U z hz) (by
      change sc.left.appTop ((fst Gm U).left.appTop z.val) = 1
      rw [← appTop_comp, show sc ≫ fst Gm U = (1 : U ⟶ Gm) from lift_fst _ _]
      exact congrArg Units.val (unitValue_one hz U))
  have hv : (fun x => v (e (1 ⊗ₜ[R] x))) = (u.left.appTop : Γ(P.total.left, ⊤) → B) := by
    funext x
    rw [he]
    exact (appTop_comp sc a x).symm.trans (congrArg (fun k => k.left.appTop x) hsa)
  rw [hv] at Hs
  exact Hs
end

/-! ## The two weights are inverse modules -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels GroupTorsorGeometry
open EquivariantCharacterLineModels AlgebraicEquivariantChowModels StackAffineModules
open scoped TensorProduct Pointwise

private theorem torsor_faithful {T : Over base} (P : Torsor Gm T) :
    letI := scalarBase P.projection; FaithfulSMul Γ(T.left, ⊤) Γ(P.total.left, ⊤) := by
  let _ := scalarBase P.projection
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  intro x y h
  let f := P.projection.left
  have h' : f.appTop x = f.appTop y := h
  have compat {Z : Scheme} (p q : Z ⟶ P.total.left) (hp : p ≫ f = q ≫ f) :
      p.appTop (f.appTop x) = q.appTop (f.appTop x) := by
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
      congrArg (fun a => a.appTop x) hp
  obtain ⟨r, _, hu⟩ := scalar_desc f (f.appTop x) compat
  exact (hu x rfl).trans (hu y h'.symm).symm

private theorem pair_le_one {T : Over base} (P : Torsor Gm T) (z : Γ(Gm.left, ⊤)ˣ) :
    letI := scalarBase P.projection; weight P z * weight P z⁻¹ ≤ 1 := by
  let _ := scalarBase P.projection
  apply Submodule.mul_le.mpr
  intro a ha b hb
  obtain ⟨r, hr, _⟩ := descend_invariant P (a * b) (by
    rw [map_mul, map_mul, (mem_weight P z a).mp ha, (mem_weight P z⁻¹ b).mp hb]
    let h := (fst Gm P.total).left.appTop.hom
    have hi : h z.val * h z.inv = 1 := by rw [← map_mul, z.val_inv, map_one]
    linear_combination ((snd Gm P.total).left.appTop a * (snd Gm P.total).left.appTop b) * hi)
  exact Submodule.mem_one.mpr ⟨r, hr⟩

private theorem weight_pair {T : Over base} [IsAffine T.left] (P : Torsor Gm T)
    (z : Γ(Gm.left, ⊤)ˣ) (hz : GroupLikeUnit z) :
    letI := scalarBase P.projection; weight P z * weight P z⁻¹ = 1 := by
  let _ := scalarBase P.projection
  obtain ⟨U, v, ha, hs, hf⟩ := affine_split_cover P
  let A : Over base := Over.mk (v ≫ P.total.hom)
  let u : A ⟶ P.total := Over.homMk v rfl
  have _ : IsAffine A.left := ha
  have _ : Flat (u ≫ P.projection).left := hf
  have _ : Surjective (u ≫ P.projection).left := hs
  let _ : Algebra Γ(T.left, ⊤) Γ(U, ⊤) := scalarBase (u ≫ P.projection)
  have hff : Module.FaithfullyFlat Γ(T.left, ⊤) Γ(U, ⊤) :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (v ≫ P.projection.left)).mp ⟨hf, hs⟩
  let ev : Γ(P.total.left, ⊤) →ₐ[Γ(T.left, ⊤)] Γ(U, ⊤) :=
    { v.appTop.hom with commutes' := fun r => (appTop_comp u P.projection r).symm }
  exact mul_eq_one_of_cover ev _ _ (pair_le_one P z) (split_generators P u z hz)
    (split_generators P u z⁻¹ (groupLike_inv hz))

private abbrev charUnit (chi : Character Gm) := Units.map chi.map.left.appTop.hom.toMonoidHom gmUnit

private theorem char_groupLike (chi : Character Gm) : GroupLikeUnit (charUnit chi) := by
  intro Z g h
  have eqv (g : Z ⟶ Gm) : unitValue g (charUnit chi) = value chi g := by
    apply Units.ext
    exact (appTop_comp _ _ _).symm
  exact (eqv (g * h)).trans ((value_mul chi g h).trans
    (congrArg₂ (· * ·) (eqv g).symm (eqv h).symm))

private theorem sections_eq_weight {T : Over base} (P : Torsor Gm T) (chi : Character Gm) :
    characterSections chi P = weight P (charUnit chi) := by
  let _ := scalarBase P.projection
  exact Submodule.ext fun _ => Iff.rfl

private theorem section_invertible {T : Over base} [IsAffine T.left] (P : Torsor Gm T)
    (chi : Character Gm) :
    letI := scalarBase P.projection; Module.Invertible Γ(T.left, ⊤) (characterSections chi P) := by
  let _ := scalarBase P.projection
  have _ : FaithfulSMul Γ(T.left, ⊤) Γ(P.total.left, ⊤) := torsor_faithful P
  let z := charUnit chi
  have h : weight P z * weight P z⁻¹ = 1 := weight_pair P z (char_groupLike chi)
  let w : (Submodule Γ(T.left, ⊤) Γ(P.total.left, ⊤))ˣ :=
    ⟨weight P z, weight P z⁻¹, h, (mul_comm ..).trans h⟩
  rw [sections_eq_weight]
  exact Module.Invertible.left (Submodule.tensorInvEquiv w)

private theorem weight_pull {T V : Over base} {P : Torsor Gm T} {D : Torsor Gm V}
    (u : D.total ⟶ P.total) [IsModHom Gm u] (z : Γ(Gm.left, ⊤)ˣ) (s : Γ(P.total.left, ⊤))
    (hs : s ∈ weight P z) : u.left.appTop s ∈ weight D z := by
  rw [mem_weight] at hs ⊢
  rw [← appTop_comp, IsModHom.smul_hom, appTop_comp, hs, map_mul]
  apply congrArg₂ (· * ·)
  · exact (appTop_comp _ _ _).symm.trans
      (congrArg (fun f => f.left.appTop z.val) (whiskerLeft_fst Gm u))
  · exact (appTop_comp _ _ s).symm.trans ((congrArg (fun f => f.left.appTop s)
        (whiskerLeft_snd Gm u)).trans (appTop_comp _ _ s))
end

/-! ## Construction of the Cartesian module -/

section
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels GroupTorsorGeometry
open EquivariantCharacterLineModels AlgebraicEquivariantChowModels StackAffineModules
open scoped Pointwise

set_option maxHeartbeats 800000 in
-- Compare scalar restriction in the presheaf with scalar extension in the tensor product.
private theorem cartesian_sections {X : Over base} [ModObj Gm X] (Q : EquivariantSource X)
    (chi : Character Gm) : IsCartesian (sectionsPresheaf Q chi) := by
  intro a b f N
  let P := pointTorsor Q a.unop
  let D := pointTorsor Q b.unop
  let R := Γ(a.unop.obj.base.left, ⊤)
  let S := Γ(b.unop.obj.base.left, ⊤)
  let _ : IsAffine a.unop.obj.base.left := a.unop.property
  let _ : IsAffine b.unop.obj.base.left := b.unop.property
  let _ := scalarBase P.projection
  let _ := scalarBase D.projection
  let ρ : R →+* S := f.unop.hom.base.left.appTop.hom
  let _ := ρ.toAlgebra
  let I := characterSections chi P
  let I' := characterSections chi D
  let u := torsorMap Q f.unop
  let z := charUnit chi
  let _ : Module R I' := Module.compHom I' ρ
  have _ : IsScalarTower R S I' := ⟨fun r s x => mul_smul (ρ r) s x⟩
  let _ := torsorMap_equivariant Q f.unop
  have _ : Module.Invertible R I := section_invertible P chi
  have _ : Module.Invertible S I' := section_invertible D chi
  let l : I →ₗ[R] I' := (restrictionHom Q chi f).hom
  have hb : IsBaseChange S l := base_change_from_pairing I (weight P z⁻¹) I' (weight D z⁻¹)
    u.left.appTop.hom
    (by simpa only [I, sections_eq_weight] using weight_pair P z (char_groupLike chi))
    (by simpa only [I', sections_eq_weight] using pair_le_one D z)
    (weight_pull (P := P) (D := D) u z⁻¹) l (fun _ => rfl)
  constructor
  · intro g h eq
    exact hb.algHom_ext g h (fun x => LinearMap.congr_fun eq x)
  · intro k
    let _ : Module R N := Module.compHom N ρ
    have _ : IsScalarTower R S N := ⟨fun r s x => mul_smul (ρ r) s x⟩
    let m : I →ₗ[R] N := { toFun := k, map_add' := k.map_add, map_smul' := k.map_smulₛₗ }
    exact ⟨hb.lift m, LinearMap.ext fun x => hb.lift_eq m x⟩

/-- Construct the native cartesian module of these original equivariant functions. -/
public noncomputable def actual_character_module {X : Over base} [ModObj Gm X]
    (Q : EquivariantSource X) (chi : Character Gm) : CharacterModule Q chi where
  module := {
    presheaf := sectionsPresheaf Q chi
    cartesian := cartesian_sections Q chi
    finitePresentation := fun a => by
      let _ : IsAffine a.unop.obj.base.left := a.unop.property
      let P := pointTorsor Q a.unop
      let _ := scalarBase P.projection
      have _ : Module.Invertible Γ(a.unop.obj.base.left, ⊤) (characterSections chi P) :=
        section_invertible P chi
      exact Module.finitePresentation_of_projective Γ(a.unop.obj.base.left, ⊤)
        (characterSections chi P) }
  rank := by
    intro a q
    let _ : IsAffine a.unop.obj.base.left := a.unop.property
    let P := pointTorsor Q a.unop
    let _ := scalarBase P.projection
    have _ : Module.Invertible Γ(a.unop.obj.base.left, ⊤) (characterSections chi P) :=
      section_invertible P chi
    exact rank_one_chart Γ(a.unop.obj.base.left, ⊤) (characterSections chi P) q
  identification := fun _ => LinearEquiv.refl _ _
  arrows := fun _ _ => rfl

end

end WantedExt.AlgebraicGeometry.EquivariantCharacterSources
