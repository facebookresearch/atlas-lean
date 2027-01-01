/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidEtaleNeighborhoods
import MathlibExt.AlgebraicGeometry.PerfectoidFibreProducts
import MathlibExt.AlgebraicGeometry.PerfectoidFiniteEtale
import MathlibExt.AlgebraicGeometry.PerfectoidRationalSubsets
import MathlibExt.AlgebraicGeometry.PerfectoidPointSections
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Finite

/-!
# Fibre products of étale maps

The fibre product of two étale maps to an affine perfectoid is étale, so that étale
neighbourhoods have common refinements.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory
open AffinePerfectoidVSite PerfectoidSiteComparison MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

namespace EtaleFibreProduct

open CategoryTheory.Limits

variable {A B P U X : Affine p} {f : A ⟶ P} {g : B ⟶ P}

-- A composite of finite étale maps is finite étale.
private lemma finite_comp {b : B ⟶ A} (hf : IsFiniteEtale f) (hb : IsFiniteEtale b) :
    IsFiniteEtale (show B ⟶ P from b ≫ f) := by
  have hi : f.hom.Finite := hf.1
  have hj : b.hom.Finite := hb.1
  refine ⟨hj.comp hi, ?_, fun x ↦ ?_⟩
  · change (b.hom.comp f.hom).Etale
    exact RingHom.Etale.stableUnderComposition f.hom b.hom hf.2.1 hb.2.1
  · let i := (f.hom.comp P.plus.subtype).codRestrict A.plus (fun x ↦ f.plus _ x.property)
    let : Algebra P.plus A.plus := i.toAlgebra
    let : Algebra P.plus A.ring := (f.hom.comp P.plus.subtype).toAlgebra
    let : Algebra A.plus B.ring := (b.hom.comp A.plus.subtype).toAlgebra
    let : Algebra P.plus B.ring := ((b.hom.comp f.hom).comp P.plus.subtype).toAlgebra
    have : IsScalarTower P.plus A.plus A.ring := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    have : IsScalarTower P.plus A.plus B.ring := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    have : Algebra.IsIntegral P.plus A.plus := ⟨fun y ↦
      (isIntegral_algebraMap_iff (B := A.ring)).mp ((hf.2.2 y.val).mp y.property)⟩
    rw [hb.2.2]
    change IsIntegral A.plus x ↔ IsIntegral P.plus x
    exact ⟨isIntegral_trans x, fun h ↦ h.tower_top⟩

private abbrev arrow (f : A ⟶ P) : P.ring ⟶ A.ring := CommRingCat.ofHom f.hom

-- A pushout of rings gives the pullback of pairs when lifts along the second projection
-- automatically preserve the plus rings and are continuous.
private lemma pullback_of_pushout {u : U ⟶ A} {v : U ⟶ B} (hv : IsFiniteEtale v)
    (H : IsPushout (arrow f) (arrow g) (arrow u) (arrow v)) : IsPullback u v f g := by
  refine IsPullback.mk' (RingMap.ext _ _ (congrArg CommRingCat.Hom.hom H.w)) ?_ ?_
  · intro T a b h₁ h₂
    have he : arrow a = arrow b := H.hom_ext (congrArg arrow h₁) (congrArg arrow h₂)
    exact RingMap.ext _ _ (congrArg CommRingCat.Hom.hom he)
  · intro T a b h
    have he : arrow f ≫ arrow a = arrow g ≫ arrow b := congrArg arrow h
    let φ := H.desc (arrow a) (arrow b) he
    have h₁ : arrow u ≫ φ = arrow a := H.inl_desc _ _ _
    have h₂ : arrow v ≫ φ = arrow b := H.inr_desc _ _ _
    obtain ⟨d, hd⟩ := EtaleNbhd.lift_finite (f := v) hv b φ.hom
      (congrArg CommRingCat.Hom.hom h₂)
    refine ⟨d, RingMap.ext _ _ ?_, RingMap.ext _ _ ?_⟩
    · change d.hom.comp u.hom = a.hom
      rw [hd]
      exact congrArg CommRingCat.Hom.hom h₁
    · change d.hom.comp v.hom = b.hom
      rw [hd]
      exact congrArg CommRingCat.Hom.hom h₂

-- The cone to `A` and `B` guarantees that the ring pushout is not the zero ring.
private lemma finite_base_change (hf : IsFiniteEtale f) (g : B ⟶ P)
    (a : X ⟶ A) (b : X ⟶ B) (h : a ≫ f = b ≫ g) :
    ∃ (C : Affine p) (u : C ⟶ A) (v : C ⟶ B), IsPullback u v f g ∧ IsFiniteEtale v := by
  let R := pushout (arrow f) (arrow g)
  let i : A.ring ⟶ R := pushout.inl _ _
  let j : B.ring ⟶ R := pushout.inr _ _
  have H : IsPushout (arrow f) (arrow g) i j := IsPushout.of_hasPushout _ _
  let φ : R ⟶ X.ring := H.desc (arrow a) (arrow b) (congrArg arrow h)
  have : Nontrivial X.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have : Nontrivial R := φ.hom.domain_nontrivial
  let : Algebra B.ring R := j.hom.toAlgebra
  have : Module.Finite B.ring R := by
    have : (RingHom.toMorphismProperty @RingHom.Finite).IsStableUnderCobaseChange :=
      RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
        RingHom.finite_isStableUnderBaseChange
    exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout H.flip
      (show (RingHom.toMorphismProperty @RingHom.Finite) (arrow f) from hf.1)
  have : Algebra.Etale B.ring R := by
    have : (RingHom.toMorphismProperty @RingHom.Etale).IsStableUnderCobaseChange :=
      RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
        RingHom.Etale.isStableUnderBaseChange
    exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout H.flip
      (show (RingHom.toMorphismProperty @RingHom.Etale) (arrow f) from hf.2.1)
  obtain ⟨C, v, e, hv, he⟩ := exists_finiteEtale B R
  let ε : C.ring ≅ R := e.toCommRingCatIso
  have hj : arrow v ≫ ε.hom = j := CommRingCat.hom_ext he
  have hj' : j ≫ ε.inv = arrow v := by rw [← hj, Category.assoc, ε.hom_inv_id, Category.comp_id]
  have hi : arrow f ≫ i ≫ ε.inv = arrow g ≫ arrow v := by
    rw [← Category.assoc, H.w, Category.assoc, hj']
  obtain ⟨u, hu⟩ := EtaleNbhd.lift_finite (f := f) hf (v ≫ g) (i ≫ ε.inv).hom
    (congrArg CommRingCat.Hom.hom hi)
  refine ⟨C, u, v, pullback_of_pushout hv ?_, hv⟩
  refine H.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) ε.symm (by simp) (by simp) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    exact CommRingCat.hom_ext hu.symm
  · rw [Iso.refl_hom, Category.id_comp]
    exact hj'

-- Intersect the inverse images of the two rational domains. Their universal properties
-- identify this intersection with the pullback of the restricted maps.
private lemma restrict_pullback {u : U ⟶ A} {v : U ⟶ B} (h : IsPullback u v f g)
    (D : RationalModel p A) (E : RationalModel p B) (x : Space p U)
    (hx : spaceMap p u x ∈ Set.range D.map.spa) (hy : spaceMap p v x ∈ Set.range E.map.spa) :
    ∃ (N : RationalModel p U) (a : N.affine ⟶ D.affine) (b : N.affine ⟶ E.affine),
      x ∈ Set.range N.map.spa ∧ a ≫ D.map = (N.map : N.affine ⟶ U) ≫ u ∧
      b ≫ E.map = (N.map : N.affine ⟶ U) ≫ v ∧
      IsPullback a b ((D.map : D.affine ⟶ A) ≫ f) ((E.map : E.affine ⟶ B) ≫ g) := by
  obtain ⟨D', hD⟩ := D.preimage u ⟨x, hx⟩
  obtain ⟨E', hE⟩ := E.preimage v ⟨x, hy⟩
  obtain ⟨N, hN⟩ := D'.inter E' (by rw [hD, hE]; exact ⟨x, hx, hy⟩)
  rw [hD, hE] at hN
  have hm (y : Space p N.affine) : N.map.spa y ∈
      spaceMap p u ⁻¹' Set.range D.map.spa ∩ spaceMap p v ⁻¹' Set.range E.map.spa := by
    rw [← hN]
    exact Set.mem_range_self y
  obtain ⟨a, ha, _⟩ := existsUnique_rational_factor D ((N.map : N.affine ⟶ U) ≫ u)
    (fun y ↦ (hm y).1)
  obtain ⟨b, hb, _⟩ := existsUnique_rational_factor E ((N.map : N.affine ⟶ U) ≫ v)
    (fun y ↦ (hm y).2)
  refine ⟨N, a, b, by rw [hN]; exact ⟨hx, hy⟩, ha, hb, IsPullback.mk' ?_ ?_ ?_⟩
  · rw [← Category.assoc, ha, Category.assoc, h.w, ← Category.assoc b, hb, Category.assoc]
  · intro T k l h₁ h₂
    apply N.hom_ext
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, ← ha, ← Category.assoc, ← Category.assoc, h₁]
    · rw [Category.assoc, Category.assoc, ← hb, ← Category.assoc, ← Category.assoc, h₂]
  · intro T c d e
    have w : (c ≫ D.map) ≫ f = (d ≫ E.map) ≫ g := by rwa [Category.assoc, Category.assoc]
    let t := h.lift _ _ w
    have ht : t ≫ u = c ≫ D.map := h.lift_fst _ _ _
    have ht' : t ≫ v = d ≫ E.map := h.lift_snd _ _ _
    obtain ⟨k, hk, _⟩ := existsUnique_rational_factor N t (fun y ↦ by
      rw [hN]
      change spaceMap p (t ≫ u) y ∈ Set.range D.map.spa ∧
        spaceMap p (t ≫ v) y ∈ Set.range E.map.spa
      rw [ht, ht']
      exact ⟨⟨spaceMap p c y, rfl⟩, ⟨spaceMap p d y, rfl⟩⟩)
    refine ⟨k, D.hom_ext ?_, E.hom_ext ?_⟩
    · rw [Category.assoc, ha, ← Category.assoc, hk, ht]
    · rw [Category.assoc, hb, ← Category.assoc, hk, ht']

-- Intersect the targets of two finite étale charts. Pulling back one cover and then
-- the other gives a finite étale map over the intersection. Pasting the squares shows
-- that it represents the fibre product over the original base as well.
private lemma finite_over_domains (D E : RationalModel p P) {f : A ⟶ D.affine}
    {g : B ⟶ E.affine} (hf : IsFiniteEtale f) (hg : IsFiniteEtale g)
    (a : X ⟶ A) (b : X ⟶ B) (h : a ≫ f ≫ D.map = b ≫ g ≫ E.map) (x : Space p X) :
    ∃ (Z : RationalModel p P) (C : Affine p) (c : C ⟶ Z.affine) (u : C ⟶ A) (v : C ⟶ B),
      IsFiniteEtale c ∧ IsPullback u v (f ≫ D.map) (g ≫ E.map) ∧ u ≫ f ≫ D.map = c ≫ Z.map := by
  let y := spaceMap p (a ≫ f ≫ D.map) x
  have hy : y ∈ Set.range E.map.spa := by
    dsimp only [y]
    rw [h]
    exact ⟨spaceMap p (b ≫ g) x, rfl⟩
  have h₀ : IsPullback (𝟙 P) (𝟙 P) (𝟙 P) (𝟙 P) := IsPullback.of_id_fst
  obtain ⟨Z, i, j, _, hi, _, hZ⟩ :=
    restrict_pullback h₀ D E y ⟨spaceMap p (a ≫ f) x, rfl⟩ hy
  simp only [Category.comp_id] at hi hZ
  have hw : (a ≫ f) ≫ D.map = (b ≫ g) ≫ E.map := by rwa [Category.assoc, Category.assoc]
  let t := hZ.lift _ _ hw
  have hw₁ : a ≫ f = t ≫ i := (hZ.lift_fst _ _ hw).symm
  have hw₂ : b ≫ g = t ≫ j := (hZ.lift_snd _ _ hw).symm
  obtain ⟨V, l, q, hV, hq⟩ := finite_base_change (f := f) hf i a t hw₁
  let k := hV.lift _ _ hw₁
  have hk : k ≫ q = t := hV.lift_snd _ _ hw₁
  obtain ⟨C, r, c, hC, hc⟩ := finite_base_change (f := g) hg (q ≫ j) b k
    (by rwa [← Category.assoc, hk])
  refine ⟨Z, C, c ≫ q, c ≫ l, r, finite_comp (f := q) (b := c) hq hc,
    (hC.paste_vert (hV.paste_vert hZ).flip).flip, ?_⟩
  rw [Category.assoc, ← Category.assoc l, hV.w, Category.assoc q, hi, Category.assoc]

-- The pullback of the openings is a rational domain in the pullback of the covers.
-- The given pullback of these same openings is therefore isomorphic to this domain.
private lemma identify_opening {u : U ⟶ A} {v : U ⟶ B} (h : IsPullback u v f g)
    (D : RationalModel p A) (E : RationalModel p B) {a : X ⟶ D.affine} {b : X ⟶ E.affine}
    (hX : IsPullback a b ((D.map : D.affine ⟶ A) ≫ f) ((E.map : E.affine ⟶ B) ≫ g))
    (x : Space p X) : ∃ (O : RationalModel p U) (i : X ≅ O.affine),
      i.hom ≫ O.map ≫ u = a ≫ D.map := by
  have e : (a ≫ D.map) ≫ f = (b ≫ E.map) ≫ g := by
    rw [Category.assoc, Category.assoc, hX.w]
  let k := h.lift _ _ e
  have hx : spaceMap p u (spaceMap p k x) ∈ Set.range D.map.spa := by
    change spaceMap p (k ≫ u) x ∈ _
    rw [show k ≫ u = a ≫ D.map from h.lift_fst _ _ e]
    exact ⟨spaceMap p a x, rfl⟩
  have hy : spaceMap p v (spaceMap p k x) ∈ Set.range E.map.spa := by
    change spaceMap p (k ≫ v) x ∈ _
    rw [show k ≫ v = b ≫ E.map from h.lift_snd _ _ e]
    exact ⟨spaceMap p b x, rfl⟩
  obtain ⟨O, l, r, _, hl, _, hO⟩ := restrict_pullback h D E _ hx hy
  refine ⟨O, hX.isoIsPullback _ _ hO, ?_⟩
  rw [← hl, ← Category.assoc, hX.isoIsPullback_hom_fst _ _ hO]

end EtaleFibreProduct

open EtaleFibreProduct in
-- The fibre product of two étale maps is étale over the base.
private theorem IsEtale.of_isPullback {A B P U : Affine p} {f : A ⟶ P} {g : B ⟶ P} {u : U ⟶ A}
    {v : U ⟶ B} (h : IsPullback u v f g) (hf : IsEtale p f) (hg : IsEtale p g) :
    IsEtale p (u ≫ f) := by
  intro x
  obtain ⟨D⟩ := hf (spaceMap p u x)
  obtain ⟨E⟩ := hg (spaceMap p v x)
  obtain ⟨N, a, b, hx, ha, _, hN⟩ := restrict_pullback h D.source E.source x D.point E.point
  let d : D.cover ⟶ D.target.affine := D.coverMap
  let e : E.cover ⟶ E.target.affine := E.coverMap
  let F : D.cover ⟶ P := d ≫ D.target.map
  let G : E.cover ⟶ P := e ≫ E.target.map
  let a' := a ≫ D.identification.hom
  let b' := b ≫ E.identification.hom
  have hd : (D.source.map : D.source.affine ⟶ A) ≫ f =
      D.identification.hom ≫ D.opening.map ≫ F := RingMap.ext _ _ D.square
  have he : (E.source.map : E.source.affine ⟶ B) ≫ g =
      E.identification.hom ≫ E.opening.map ≫ G := RingMap.ext _ _ E.square
  have hN' : IsPullback a' b' ((D.opening.map : D.opening.affine ⟶ D.cover) ≫ F)
      ((E.opening.map : E.opening.affine ⟶ E.cover) ≫ G) :=
    hN.of_iso (Iso.refl _) D.identification E.identification (Iso.refl _)
      (by simp [a']) (by simp [b']) (by simpa using hd) (by simpa using he)
  let l := a' ≫ (D.opening.map : D.opening.affine ⟶ D.cover)
  let r := b' ≫ (E.opening.map : E.opening.affine ⟶ E.cover)
  have w : l ≫ F = r ≫ G := by simpa only [l, r, Category.assoc] using hN'.w
  obtain ⟨y, hy⟩ := hx
  obtain ⟨Z, C, c, s, t, hc, hC, hs⟩ := finite_over_domains D.target E.target (f := d)
    (g := e) D.finite_etale E.finite_etale l r w y
  obtain ⟨O, i, hi⟩ := identify_opening hC D.opening E.opening hN' y
  refine ⟨⟨N, ⟨y, hy⟩, Z, C, c, hc, O, i, ?_⟩⟩
  have eq : (N.map : N.affine ⟶ U) ≫ u ≫ f = i.hom ≫ O.map ≫ c ≫ Z.map := by
    calc
      _ = l ≫ F := by
        rw [← Category.assoc, ← ha, Category.assoc, hd]
        simp only [l, a', Category.assoc]
      _ = (i.hom ≫ O.map ≫ s) ≫ F := by rw [hi]
      _ = _ := by
        change s ≫ F = c ≫ Z.map at hs
        rw [Category.assoc, Category.assoc, hs]
  exact congrArg (fun j : N.affine ⟶ P ↦ j.hom) eq

variable {Q P : Affine p} {g : Q ⟶ P}

/-- Two étale neighbourhoods have a common refinement. -/
theorem EtaleNbhd.exists_common (V W : EtaleNbhd g) : ∃ U : EtaleNbhd g, Nonempty (U ⟶ V) ∧
    Nonempty (U ⟶ W) := by
  have e : V.point ≫ V.toBase = W.point ≫ W.toBase := by rw [V.fac, W.fac]
  obtain ⟨U, u, v, h⟩ := exists_isPullback V.toBase W.toBase V.point W.point e
  exact ⟨⟨U, u ≫ V.toBase, h.lift _ _ e, .of_isPullback h V.etale W.etale, by
    rw [← Category.assoc, h.lift_fst, V.fac]⟩, ⟨⟨u, rfl, h.lift_fst _ _ _⟩⟩,
    ⟨⟨v, h.w.symm, h.lift_snd _ _ _⟩⟩⟩

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
