/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidDiamondModels
public import MathlibExt.AlgebraicGeometry.PerfectoidGeometricPoints
import MathlibExt.AlgebraicGeometry.PerfectoidAffineSections
import MathlibExt.AlgebraicGeometry.PerfectoidPointwiseDescent
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions
import MathlibExt.RingTheory.UniformTatePair
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Sections over valued field pairs

A map to an affine perfectoid factors through a rational subset that contains the image of every
point, and for a valued field pair the closed point suffices. Lifts along pro-étale maps descend
along extensions of an algebraically closed valued field pair that preserve the closed points.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory CategoryTheory.Limits
open AffinePerfectoidVSite PerfectoidLocalModels PerfectoidDiamondModels
open MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime] {M L A T : Affine p} {m : Space p M} {l : Space p L}

private lemma factor_of_fractions (D : RationalModel p T) (g : M ⟶ T)
    (hf : FractionCondition p D.numerators D.denominator M.toHuberPair g) :
    ∃! k : M ⟶ D.affine, k ≫ D.map = g := by
  obtain ⟨k, hk, hu⟩ := D.universal _ g hf
  refine ⟨k, RingMap.ext _ _ hk, fun y hy ↦ hu y ?_⟩
  exact congrArg (fun r : M ⟶ T ↦ r.hom) hy

/-- A map whose image on points lies in a rational subset factors uniquely through its model. -/
public theorem existsUnique_rational_factor (D : RationalModel p T) (g : M ⟶ T)
    (h : ∀ v : Space p M, spaceMap p g v ∈ Set.range D.map.spa) :
    ∃! k : M ⟶ D.affine, k ≫ D.map = g := by
  simp only [D.range] at h
  have hu : IsUnit (g.hom D.denominator) := by
    refine (M.toHuberPair.isUnit_iff _).mpr fun v ↦ ?_
    have he : ¬ v.1.relation.vle (g.hom D.denominator) (g.hom 0) := (h v).1
    rwa [map_zero] at he
  obtain ⟨u, hu⟩ := hu
  refine factor_of_fractions D g ⟨u, hu, fun a ha ↦ ?_⟩
  refine (M.toHuberPair.mem_plus_iff _).mpr fun v ↦ ?_
  have he : v.1.relation.vle (g.hom a) (g.hom D.denominator) := (h v).2 a ha
  rw [← hu] at he
  simpa only [Units.mul_inv] using v.1.relation.mul_vle_mul_left he (↑u⁻¹ : M.ring)

/-- A map from a field pair factors through a rational subset containing its closed point. -/
public lemma factor_at_closed (hm : IsClosedPoint M m) (D : RationalModel p T) (g : M ⟶ T)
    (h : spaceMap p g m ∈ Set.range D.map.spa) :
    ∃! k : M ⟶ D.affine, k ≫ D.map = g := by
  let _ := hm.1.toField
  rw [D.range] at h
  have hu : ¬ m.1.relation.vle (g.hom D.denominator) (g.hom 0) := h.1
  rw [map_zero, hm.2.1] at hu
  obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr hu
  refine factor_of_fractions D g ⟨u, hu, fun a ha ↦ ?_⟩
  apply (hm.2.2 _).mp
  have he : m.1.relation.vle (g.hom a) (g.hom D.denominator) := h.2 a ha
  rw [← hu] at he
  simpa only [Units.mul_inv] using m.1.relation.mul_vle_mul_left he (↑u⁻¹ : M.ring)

private def Descends (u : M ⟶ L) (g : M ⟶ A) : Prop := ∃ y : L ⟶ A, u ≫ y = g

private lemma Descends.comp {u : M ⟶ L} {g : M ⟶ A} (hg : Descends u g) (f : A ⟶ T) :
    Descends u (g ≫ f) := by
  obtain ⟨y, rfl⟩ := hg
  exact ⟨y ≫ f, (Category.assoc _ _ _).symm⟩

variable (hm : IsClosedPoint M m) (hl : IsClosedPoint L l)
  (hL : ∀ q : Polynomial L.ring, q.Monic → q.natDegree ≠ 0 → ∃ a, q.eval a = 0)
  {u : M ⟶ L} (h : spaceMap p u m = l)

include hl h in
private lemma descends_rational (D : RationalModel p T) (g : M ⟶ D.affine)
    (hg : Descends u (g ≫ D.map)) : Descends u g := by
  obtain ⟨a, ha⟩ := hg
  have he : spaceMap p a l ∈ Set.range D.map.spa := by
    rw [← h]
    change spaceMap p (u ≫ a) m ∈ _
    rw [ha]
    exact ⟨spaceMap p g m, rfl⟩
  obtain ⟨y, hy, _⟩ := factor_at_closed hl D a he
  refine ⟨y, (existsUnique_rational_factor D (g ≫ D.map) fun v ↦
    ⟨spaceMap p g v, rfl⟩).unique ?_ rfl⟩
  rw [Category.assoc, hy, ha]

include hl h in
private lemma reflect_plus {x : L.ring} (hx : u.hom x ∈ M.plus) : x ∈ L.plus := by
  rw [← hl.2.2, ← h]
  change m.1.relation.vle (u.hom x) (u.hom 1)
  rw [map_one]
  exact m.2.2 _ hx

include hl h in
private lemma descends_of_range (g : M ⟶ A) (hg : ∀ x, g.hom x ∈ u.hom.range) :
    Descends u g := by
  let _ := hl.1.toField
  have : Nontrivial M.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun u.hom.injective)
  let f := e.symm.toRingHom.comp (g.hom.codRestrict u.hom.range hg)
  have he (x : A.ring) : u.hom (f x) = g.hom x :=
    congrArg Subtype.val (e.apply_symm_apply (g.hom.codRestrict u.hom.range hg x))
  have hp : ∀ x ∈ A.plus, f x ∈ L.plus := fun x hx ↦
    reflect_plus hl h (by rw [he]; exact g.plus _ hx)
  have hc : Continuous f := continuous_of_tendsto_nhds_zero f <|
    (L.hasBasis_nhds_zero L.parameter_nilpotent).tendsto_right_iff.2 fun n _ ↦ by
      filter_upwards [(M.plus_open.preimage (continuous_const.mul g.continuous)).mem_nhds
        (by simp)] with z hz
      exact reflect_plus hl h (by rw [map_mul, he]; exact hz)
  exact ⟨⟨f, hc, hp⟩, RingMap.ext _ _ (RingHom.ext he)⟩

include hm hl hL h in
private lemma descends_finite {f : A ⟶ T} (hf : IsFiniteEtale f) (g : M ⟶ A)
    (hg : Descends u (g ≫ f)) : Descends u g := by
  obtain ⟨a, ha⟩ := hg
  refine descends_of_range hl h g fun x ↦ ?_
  let _ := hl.1.toField
  let _ := hm.1.toField
  have : IsAlgClosed L.ring := .of_exists_root _ fun q hq hirr ↦ hL q hq hirr.natDegree_pos.ne'
  let : Algebra L.ring M.ring := u.hom.toAlgebra
  let : Algebra T.ring A.ring := f.hom.toAlgebra
  have : Module.Finite T.ring A.ring := hf.1
  have hx : IsIntegral L.ring (g.hom x) := IsIntegral.map_of_comp_eq a.hom g.hom
    (congrArg (fun r : M ⟶ T ↦ r.hom) ha) (Algebra.IsIntegral.isIntegral x)
  obtain ⟨b, hb⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L.ring)
    (K := integralClosure L.ring M.ring)).2 ⟨_, hx⟩
  exact ⟨b, congrArg Subtype.val hb⟩

include hm hl hL h in
private lemma descends_etale {f : A ⟶ T} (hf : IsEtale p f) (g : M ⟶ A)
    (hg : Descends u (g ≫ f)) : Descends u g := by
  obtain ⟨C⟩ := hf (spaceMap p g m)
  obtain ⟨b, hb, _⟩ := factor_at_closed hm C.source g C.point
  let a := b ≫ C.identification.hom
  let c : C.cover ⟶ C.target.affine := C.coverMap
  have sq : (C.source.map : C.source.affine ⟶ A) ≫ f =
      C.identification.hom ≫ C.opening.map ≫ c ≫ C.target.map := RingMap.ext _ _ C.square
  have ha : Descends u a := by
    apply descends_rational hl h C.opening
    apply descends_finite hm hl hL h (f := c) C.finite_etale
    apply descends_rational hl h C.target
    simp only [a, Category.assoc, ← sq]
    rwa [← Category.assoc, hb]
  have hb' := (ha.comp C.identification.inv).comp (show C.source.affine ⟶ A from C.source.map)
  simpa only [a, Category.assoc, Iso.hom_inv_id_assoc, hb] using hb'

include hm hl hL h in
private lemma descends_presentation {f : A ⟶ T} (E : ProEtalePresentation p f) (g : M ⟶ A)
    (hg : Descends u (g ≫ f)) : Descends u g := by
  let _ := E.category
  have hi (i : E.index) : ∃ y : L ⟶ E.diagram.obj i, u ≫ y = g ≫ E.projection.app i := by
    apply descends_etale hm hl hL h (E.etale i)
    rwa [Category.assoc, E.base_square]
  choose y hy using hi
  have compat {i j : E.index} (r : i ⟶ j) : g ≫ E.projection.app i ≫ E.diagram.map r =
      g ≫ E.projection.app j := by
    rw [← E.projection.naturality, Functor.const_obj_map]
    exact congrArg (fun a : A ⟶ E.diagram.obj j ↦ g ≫ a) (Category.id_comp (E.projection.app j))
  have cy {i j : E.index} (r : i ⟶ j) : y i ≫ E.diagram.map r = y j := by
    apply IsClosedPoint.cancel hl u
    rw [← Category.assoc, hy, hy, Category.assoc, compat]
  obtain ⟨k, hk, _⟩ := E.ring_universal L.toHuberPair y
    (fun {i j} r ↦ congrArg (fun a : L ⟶ E.diagram.obj j ↦ a.hom) (cy r))
  refine ⟨k, (E.ring_universal M.toHuberPair (fun i ↦ g ≫ E.projection.app i) ?_).unique ?_
    (fun _ ↦ rfl)⟩
  · intro i j r
    exact congrArg (fun a : M ⟶ E.diagram.obj j ↦ a.hom) (compat r)
  · intro i
    have he : (show L ⟶ A from k) ≫ E.projection.app i = y i := RingMap.ext _ _ (hk i)
    exact congrArg (fun a : M ⟶ E.diagram.obj i ↦ a.hom)
      ((Category.assoc u k (E.projection.app i)).trans (by rw [he, hy]))

include hm hl hL h in
private lemma descends_proetale {f : A ⟶ T} (hf : IsProEtale p f) (g : M ⟶ A)
    (hg : Descends u (g ≫ f)) : Descends u g := by
  obtain ⟨C⟩ := hf (spaceMap p g m)
  obtain ⟨b, hb, _⟩ := factor_at_closed hm C.source g C.point
  have sq : (C.source.map : C.source.affine ⟶ A) ≫ f =
      C.map ≫ C.target.map := RingMap.ext _ _ C.square
  have hd : Descends u b := by
    apply descends_presentation hm hl hL h C.presentation
    apply descends_rational hl h C.target
    rwa [Category.assoc, ← sq, ← Category.assoc, hb]
  rw [← hb]
  exact hd.comp C.source.map

private lemma affine_id (T : Affine p) : affineMap p (𝟙 T) = 𝟙 (affineSheaf p T) :=
  (PerfectoidSliceSites.affineFunctor p).map_id T

include hm in
private lemma lift_open_atlas {F : VSheaf p} (C : OpenAtlas p F) (k : affineSheaf p M ⟶ F) :
    ∃ (i : C.index) (g : M ⟶ C.affine i), affineMap p g ≫ C.chart i = k := by
  obtain ⟨S, hS, hs⟩ := jointlyEpi_local p C.covers k
  obtain ⟨N, a, n, ha, rfl⟩ := exists_point_lift hS m (𝟙 M)
  obtain ⟨i, z, hz⟩ := hs _ ha
  obtain ⟨D, g, hg, hD⟩ := exists_rational_lift (C.open_chart i) k _ n z hz
  obtain ⟨s, hs', _⟩ := factor_at_closed hm D (𝟙 M) hD
  refine ⟨i, s ≫ g, ?_⟩
  rw [affineMap_comp, Category.assoc, hg, ← Category.assoc, ← affineMap_comp, hs',
    affine_id, Category.id_comp]

include hm hl hL h in
-- A lift along a pro-étale morphism over an extension of an algebraically closed valued
-- field pair descends to the original pair when the extension preserves closed points.
/-- If `u` maps `m` to `l` and `L` is algebraically closed, pro-étale lifts descend along `u`. -/
public theorem exists_lift_of_proetale {X Y : PerfectoidSpace p} {f : X.sheaf ⟶ Y.sheaf}
    (hf : IsProEtaleMap p (X := X) (Y := Y) f) (z : affineSheaf p L ⟶ Y.sheaf)
    (w : affineSheaf p M ⟶ X.sheaf) (hw : w ≫ f = affineMap p u ≫ z) :
    ∃ y : affineSheaf p L ⟶ X.sheaf, affineMap p u ≫ y = w ∧ y ≫ f = z := by
  obtain ⟨C, a, ha, hp⟩ := hf L z
  let k := pullback.lift w (affineMap p u) hw
  obtain ⟨i, g, hg⟩ := lift_open_atlas hm C k
  have e : g ≫ a i = u := by
    apply affineMap_injective
    rw [affineMap_comp, ← ha, ← Category.assoc, hg]
    exact pullback.lift_snd _ _ _
  obtain ⟨s, hs⟩ := descends_proetale hm hl hL h (hp i) g
    (show Descends u (g ≫ a i) from ⟨𝟙 L, (Category.comp_id u).trans e.symm⟩)
  have hs' : s ≫ a i = 𝟙 L := by
    apply IsClosedPoint.cancel hl u
    rw [← Category.assoc, hs, e, Category.comp_id]
  refine ⟨affineMap p s ≫ C.chart i ≫ pullback.fst f z, ?_, ?_⟩
  · rw [← Category.assoc, ← affineMap_comp, hs, ← Category.assoc, hg]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (C.chart i),
      ha, ← Category.assoc, ← affineMap_comp, hs', affine_id, Category.id_comp]

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
