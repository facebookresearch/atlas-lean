/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GlobalPOTVirtualClass
public import MathlibExt.AlgebraicGeometry.POTVirtualPullback
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Closedness of the affine obstruction-theory cone atlas

This module proves
`WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted.cone_atlas_closed`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.AffineConeAtlas
open MathlibExt.AlgebraicGeometry.GeometricChowOperators
open MathlibExt.AlgebraicGeometry.POTVirtualPullback

section Helpers

variable {R : Type} [CommRing R]

private lemma homology_zero_iff (S : ShortComplex (ModuleCat R)) (c : S.cycles) :
    S.homologyπ c = 0 ↔ ∃ x : S.X₁, S.f x = S.iCycles c := by
  have hi : S.moduleCatLeftHomologyData.i (S.moduleCatCyclesIso.hom c) =
      S.iCycles c := congr($(S.moduleCatCyclesIso_hom_i) c)
  have hp : S.moduleCatHomologyIso.hom (S.homologyπ c) =
      S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom c) :=
    congr($(S.π_moduleCatCyclesIso_hom) c)
  rw [← (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.hom).mp inferInstance
    |>.eq_iff, map_zero, hp]
  change (LinearMap.range S.moduleCatToCycles).mkQ (S.moduleCatCyclesIso.hom c) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨x, hx⟩
    have he : S.f x = S.moduleCatLeftHomologyData.i (S.moduleCatCyclesIso.hom c) :=
      congr(Subtype.val $hx)
    exact ⟨x, he.trans hi⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact hx.trans hi.symm

private lemma homology_mono_lift {K L : CochainComplex (ModuleCat R) ℤ}
    (φ : K ⟶ L) (j : ℤ) [Mono (HomologicalComplex.homologyMap φ j)]
    (x : K.X j) (hx : K.d j ((ComplexShape.up ℤ).next j) x = 0)
    (y : L.X ((ComplexShape.up ℤ).prev j))
    (hy : φ.f j x = L.d ((ComplexShape.up ℤ).prev j) j y) :
    ∃ z : K.X ((ComplexShape.up ℤ).prev j),
      K.d ((ComplexShape.up ℤ).prev j) j z = x := by
  let c : K.cycles j := (K.sc j).moduleCatCyclesIso.inv ⟨x, hx⟩
  have hc : K.iCycles j c = x := by
    exact congr($((K.sc j).moduleCatCyclesIso_inv_iCycles) ⟨x, hx⟩)
  have hzero : L.homologyπ j (HomologicalComplex.cyclesMap φ j c) = 0 := by
    apply (homology_zero_iff (L.sc j) _).mpr
    refine ⟨y, ?_⟩
    change L.d ((ComplexShape.up ℤ).prev j) j y =
      L.iCycles j (HomologicalComplex.cyclesMap φ j c)
    have hi := congr($(HomologicalComplex.cyclesMap_i φ j) c)
    change L.iCycles j (HomologicalComplex.cyclesMap φ j c) = φ.f j (K.iCycles j c) at hi
    rw [hi, hc]
    exact hy.symm
  have hz : K.homologyπ j c = 0 := by
    apply (ModuleCat.mono_iff_injective (HomologicalComplex.homologyMap φ j)).mp
      inferInstance
    rw [map_zero]
    exact (congr($(HomologicalComplex.homologyπ_naturality φ j) c)).trans hzero
  obtain ⟨z, hz⟩ := (homology_zero_iff (K.sc j) c).mp hz
  exact ⟨z, hz.trans hc⟩

private lemma homology_epi_lift {K L : CochainComplex (ModuleCat R) ℤ}
    (φ : K ⟶ L) (j : ℤ) [Epi (HomologicalComplex.homologyMap φ j)]
    (y : L.X j) (hy : L.d j ((ComplexShape.up ℤ).next j) y = 0) :
    ∃ (x : K.X j) (z : L.X ((ComplexShape.up ℤ).prev j)),
      K.d j ((ComplexShape.up ℤ).next j) x = 0 ∧
      φ.f j x - y = L.d ((ComplexShape.up ℤ).prev j) j z := by
  let c : L.cycles j := (L.sc j).moduleCatCyclesIso.inv ⟨y, hy⟩
  have hc : L.iCycles j c = y :=
    congr($((L.sc j).moduleCatCyclesIso_inv_iCycles) ⟨y, hy⟩)
  obtain ⟨h, hh⟩ := (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap φ j)).mp inferInstance (L.homologyπ j c)
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).mp inferInstance h
  have hz : L.homologyπ j (HomologicalComplex.cyclesMap φ j a - c) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (congr($(HomologicalComplex.homologyπ_naturality φ j) a)).symm.trans
      ((congrArg (HomologicalComplex.homologyMap φ j) ha).trans hh)
  obtain ⟨z, hz⟩ := (homology_zero_iff (L.sc j) _).mp hz
  refine ⟨K.iCycles j a, z, ?_, ?_⟩
  · exact congr($(K.iCycles_d j ((ComplexShape.up ℤ).next j)) a)
  · change L.d ((ComplexShape.up ℤ).prev j) j z =
      L.iCycles j (HomologicalComplex.cyclesMap φ j a - c) at hz
    rw [map_sub] at hz
    have hi := congr($(HomologicalComplex.cyclesMap_i φ j) a)
    change L.iCycles j (HomologicalComplex.cyclesMap φ j a) = φ.f j (K.iCycles j a) at hi
    rw [hi, hc] at hz
    exact hz.symm

open _root_.CategoryTheory.Limits
open CochainComplex.mappingCone

private abbrev singleMap {M N : ModuleCat R} (f : M ⟶ N) :=
  (CochainComplex.singleFunctor (ModuleCat R) 0).map f

private def negativeIso {M N : ModuleCat R} (f : M ⟶ N) :
    (CochainComplex.mappingCone (singleMap f)).X (-1) ≅ M where
  hom := (fst (singleMap f)).1.v (-1) 0 rfl ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
  inv := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫
    (inl (singleMap f)).v 0 (-1) rfl
  hom_inv_id := by
    have hz : (snd (singleMap f)).v (-1) (-1) rfl = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N (-1)
        (by decide)).eq_of_tgt _ _
    simpa [Category.assoc, hz] using
      id_X (singleMap f) (-1) 0 rfl
  inv_hom_id := by simp [Category.assoc]

private def zeroIso {M N : ModuleCat R} (f : M ⟶ N) :
    (CochainComplex.mappingCone (singleMap f)).X 0 ≅ N where
  hom := (snd (singleMap f)).v 0 0 rfl ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom
  inv := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv ≫
    (inr (singleMap f)).f 0
  hom_inv_id := by
    have hz : (fst (singleMap f)).1.v 0 1 rfl = 0 :=
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M 1
        (by decide)).eq_of_tgt _ _
    simpa [Category.assoc, hz] using
      id_X (singleMap f) 0 1 rfl
  inv_hom_id := by simp [Category.assoc]

private lemma negativeIso_d {M N : ModuleCat R} (f : M ⟶ N) :
    (negativeIso f).inv ≫ (CochainComplex.mappingCone (singleMap f)).d (-1) 0 =
      f ≫ (zeroIso f).inv := by
  simp [negativeIso, zeroIso, Category.assoc, inl_v_d (singleMap f) 0 (-1) 1 rfl rfl,
    singleMap, CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self]

private lemma cone_d_zero {M N : ModuleCat R} (f : M ⟶ N) :
    (CochainComplex.mappingCone (singleMap f)).d 0 1 = 0 := by
  apply IsZero.eq_of_tgt
  rw [isZero_X_iff]
  constructor <;> exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)

private lemma cone_d_before {M N : ModuleCat R} (f : M ⟶ N) :
    (CochainComplex.mappingCone (singleMap f)).d (-2) (-1) = 0 := by
  apply IsZero.eq_of_src
  rw [isZero_X_iff]
  constructor <;> exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)

private lemma negativeIso_map {M N M' N' : ModuleCat R}
    (f : M ⟶ N) (g : M' ⟶ N') (a : M ⟶ M') (b : N ⟶ N')
    (h : singleMap f ≫ singleMap b = singleMap a ≫ singleMap g) :
    (negativeIso f).inv ≫ (map (singleMap f) (singleMap g)
      (singleMap a) (singleMap b) h).f (-1) = a ≫ (negativeIso g).inv := by
  simp [negativeIso, map, Category.assoc, inl_v_desc_f,
    singleMap, CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self]

private lemma zeroIso_map {M N M' N' : ModuleCat R}
    (f : M ⟶ N) (g : M' ⟶ N') (a : M ⟶ M') (b : N ⟶ N')
    (h : singleMap f ≫ singleMap b = singleMap a ≫ singleMap g) :
    (zeroIso f).inv ≫ (map (singleMap f) (singleMap g)
      (singleMap a) (singleMap b) h).f 0 = b ≫ (zeroIso g).inv := by
  simp [zeroIso, map, Category.assoc, singleMap, CochainComplex.singleFunctor,
    HomologicalComplex.single_map_f_self]

private lemma d_negativeIso {M N : ModuleCat R} (f : M ⟶ N) :
    (CochainComplex.mappingCone (singleMap f)).d (-1) 0 ≫ (zeroIso f).hom =
      (negativeIso f).hom ≫ f := by
  rw [← cancel_epi (negativeIso f).inv]
  rw [← Category.assoc, negativeIso_d]
  simp

private lemma twoTerm_mono_lift {M N M' N' : ModuleCat R}
    (f : M ⟶ N) (g : M' ⟶ N') (a : M ⟶ M') (b : N ⟶ N')
    (h : singleMap f ≫ singleMap b = singleMap a ≫ singleMap g)
    [Mono (HomologicalComplex.homologyMap
      (map (singleMap f) (singleMap g) (singleMap a) (singleMap b) h) 0)]
    (x : N) (y : M') (hy : b x = g y) : ∃ z : M, f z = x := by
  let φ := map (singleMap f) (singleMap g) (singleMap a) (singleMap b) h
  have hx : (CochainComplex.mappingCone (singleMap f)).d 0 (0 + 1)
      ((zeroIso f).inv x) = 0 := by rw [show (0 : ℤ) + 1 = 1 by rfl, cone_d_zero]; rfl
  have he : φ.f 0 ((zeroIso f).inv x) =
      (CochainComplex.mappingCone (singleMap g)).d (0 - 1) 0
        ((negativeIso g).inv y) := by
    have h₁ := congr($(zeroIso_map f g a b h) x)
    have h₂ := congr($(negativeIso_d g) y)
    change φ.f 0 ((zeroIso f).inv x) = (zeroIso g).inv (b x) at h₁
    change (CochainComplex.mappingCone (singleMap g)).d (-1) 0
      ((negativeIso g).inv y) = (zeroIso g).inv (g y) at h₂
    rw [hy] at h₁
    exact h₁.trans h₂.symm
  have hl : ∀ (x : (CochainComplex.mappingCone (singleMap f)).X 0)
      (_ : (CochainComplex.mappingCone (singleMap f)).d 0
        ((ComplexShape.up ℤ).next 0) x = 0)
      (y : (CochainComplex.mappingCone (singleMap g)).X ((ComplexShape.up ℤ).prev 0)),
      φ.f 0 x = (CochainComplex.mappingCone (singleMap g)).d
        ((ComplexShape.up ℤ).prev 0) 0 y →
      ∃ z : (CochainComplex.mappingCone (singleMap f)).X ((ComplexShape.up ℤ).prev 0),
        (CochainComplex.mappingCone (singleMap f)).d ((ComplexShape.up ℤ).prev 0) 0 z = x :=
    homology_mono_lift φ 0
  rw [ComplexShape.next_eq' (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    ComplexShape.prev_eq' (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)] at hl
  obtain ⟨z, hz⟩ := hl _ hx _ he
  refine ⟨(negativeIso f).hom z, ?_⟩
  have hd := congr($(d_negativeIso f) z)
  simpa only [ModuleCat.comp_apply, hz, Iso.inv_hom_id_apply] using hd.symm

private lemma twoTerm_epi_lift {M N M' N' : ModuleCat R}
    (f : M ⟶ N) (g : M' ⟶ N') (a : M ⟶ M') (b : N ⟶ N')
    (h : singleMap f ≫ singleMap b = singleMap a ≫ singleMap g)
    [Epi (HomologicalComplex.homologyMap
      (map (singleMap f) (singleMap g) (singleMap a) (singleMap b) h) (-1))]
    (y : M') (hy : g y = 0) : ∃ z : M, f z = 0 ∧ a z = y := by
  let φ := map (singleMap f) (singleMap g) (singleMap a) (singleMap b) h
  have hx : (CochainComplex.mappingCone (singleMap g)).d (-1) (-1 + 1)
      ((negativeIso g).inv y) = 0 := by
    change (CochainComplex.mappingCone (singleMap g)).d (-1) 0 _ = 0
    have hd := congr($(negativeIso_d g) y)
    simpa only [ModuleCat.comp_apply, hy, map_zero] using hd
  have hl : ∀ (y : (CochainComplex.mappingCone (singleMap g)).X (-1)),
      (CochainComplex.mappingCone (singleMap g)).d (-1)
        ((ComplexShape.up ℤ).next (-1)) y = 0 →
      ∃ (x : (CochainComplex.mappingCone (singleMap f)).X (-1))
        (z : (CochainComplex.mappingCone (singleMap g)).X ((ComplexShape.up ℤ).prev (-1))),
        (CochainComplex.mappingCone (singleMap f)).d (-1)
          ((ComplexShape.up ℤ).next (-1)) x = 0 ∧
        φ.f (-1) x - y = (CochainComplex.mappingCone (singleMap g)).d
          ((ComplexShape.up ℤ).prev (-1)) (-1) z := homology_epi_lift φ (-1)
  rw [ComplexShape.next_eq' (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
    ComplexShape.prev_eq' (ComplexShape.up ℤ)
      (show (ComplexShape.up ℤ).Rel (-2) (-1) from rfl)] at hl
  obtain ⟨x, z, hx, hz⟩ := hl _ hx
  have he : φ.f (-1) x = (negativeIso g).inv y := by
    rw [cone_d_before] at hz
    change φ.f (-1) x - (negativeIso g).inv y = 0 at hz
    exact sub_eq_zero.mp hz
  refine ⟨(negativeIso f).hom x, ?_, ?_⟩
  · have hd := congr($(d_negativeIso f) x)
    simpa only [ModuleCat.comp_apply, hx, map_zero] using hd.symm
  · have hm : φ.f (-1) ≫ (negativeIso g).hom = (negativeIso f).hom ≫ a := by
      rw [← cancel_epi (negativeIso f).inv]
      change (negativeIso f).inv ≫
        (map (singleMap f) (singleMap g) (singleMap a) (singleMap b) h).f (-1) ≫
          (negativeIso g).hom = _
      rw [← Category.assoc, negativeIso_map]
      simp
    have hm' := congr($hm x)
    simpa only [ModuleCat.comp_apply, he, Iso.inv_hom_id_apply] using hm'.symm

variable {k B : Type} [CommRing k] [CommRing B] [Algebra k B]
  {P : Algebra.Extension.{0} k B} (F : ConePresentation P)

private lemma presentation_lift (hF : IsObstructionTheory F)
    (c : P.Cotangent) (y : LinearMap.ker F.zeroMap) :
    ∃ x, F.negativeMap x = c ∧ excessProjection F (F.differential x) = y := by
  let f := ModuleCat.ofHom F.differential
  let g := ModuleCat.ofHom P.cotangentComplex
  let a := ModuleCat.ofHom F.negativeMap
  let b := ModuleCat.ofHom F.zeroMap
  have h : singleMap f ≫ singleMap b = singleMap a ≫ singleMap g := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (ModuleCat.hom_ext F.comm.symm)
  let φ := map (singleMap f) (singleMap g) (singleMap a) (singleMap b) h
  have hm : IsIso (HomologicalComplex.homologyMap φ 0) := hF.1
  have hp : Epi (HomologicalComplex.homologyMap φ (-1)) := hF.2
  have := hm
  have := hp
  let v := F.splitting (P.cotangentComplex c) + y.val
  have hv : b v = g c := by
    change F.zeroMap (F.splitting (P.cotangentComplex c) + y.val) = P.cotangentComplex c
    rw [map_add, y.property, add_zero]
    exact LinearMap.congr_fun F.split _
  obtain ⟨x, hx⟩ := twoTerm_mono_lift f g a b h v c hv
  have hc : g (c - a x) = 0 := by
    rw [map_sub]
    change P.cotangentComplex c - P.cotangentComplex (F.negativeMap x) = 0
    rw [← LinearMap.comp_apply, F.comm, LinearMap.comp_apply]
    exact sub_eq_zero.mpr (hv.symm.trans (congrArg b hx).symm)
  obtain ⟨z, hz, ha⟩ := twoTerm_epi_lift f g a b h (c - a x) hc
  refine ⟨x + z, ?_, ?_⟩
  · change a (x + z) = c
    rw [map_add, ha, add_sub_cancel]
  · apply Subtype.ext
    change F.differential (x + z) -
      F.splitting (F.zeroMap (F.differential (x + z))) = y.val
    change f (x + z) - F.splitting (b (f (x + z))) = y.val
    rw [map_add, hz, add_zero, hx, hv]
    exact add_sub_cancel_left _ _

private lemma normalCotangent_mk (x : P.ker) :
    normalCotangent P (Algebra.Extension.Cotangent.mk x) = normalDegreeOne P x := by
  change Ideal.Cotangent.lift (normalDegreeOne P) (normalDegreeOne_mul P)
    (Ideal.toCotangent P.ker x) = _
  exact Ideal.Cotangent.lift_toCotangent _ _ _

private lemma normal_generated (S : Subalgebra B (normalAlgebra P))
    (hS : ∀ c : P.Cotangent, normalCotangent P c ∈ S) : S = ⊤ := by
  let j : reesAlgebra P.ker →ₐ[P.Ring] normalAlgebra P := Algebra.TensorProduct.includeRight
  let T : Subalgebra P.Ring (reesAlgebra P.ker) := (S.restrictScalars P.Ring).comap j
  have ht : reesAlgebra P.ker ≤ T.map (reesAlgebra P.ker).val := by
    conv_lhs => rw [← adjoin_monomial_eq_reesAlgebra]
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨degreeOne P ⟨x, hx⟩, ?_, rfl⟩
    change normalDegreeOne P ⟨x, hx⟩ ∈ S
    rw [← normalCotangent_mk]
    exact hS _
  have hT : ∀ x : reesAlgebra P.ker, x ∈ T := by
    intro x
    obtain ⟨y, hy, he⟩ := ht x.property
    exact (Subtype.ext he : y = x) ▸ hy
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := Algebra.TensorProduct.includeRight_surjective
    (reesAlgebra P.ker) P.algebraMap_surjective x
  exact hT y

private lemma atlas_generator (hF : IsObstructionTheory F)
    (c : P.Cotangent) (y : LinearMap.ker F.zeroMap) :
    (Algebra.TensorProduct.includeLeft : normalAlgebra P →ₐ[B] atlasAlgebra F)
      (normalCotangent P c) +
      (Algebra.TensorProduct.includeRight : SymmetricAlgebra B (LinearMap.ker F.zeroMap)
      →ₐ[B] atlasAlgebra F) (SymmetricAlgebra.ι B _ y) ∈ (atlasHom F).range := by
  obtain ⟨x, hx, hy⟩ := presentation_lift F hF c y
  refine ⟨SymmetricAlgebra.ι B _ x, ?_⟩
  simp [atlasHom, hx, hy]

private lemma atlas_surjective (hF : IsObstructionTheory F) :
    Function.Surjective (atlasHom F) := by
  let S := (atlasHom F).range
  have hc : ∀ c : P.Cotangent,
      (Algebra.TensorProduct.includeLeft : normalAlgebra P →ₐ[B] atlasAlgebra F)
      (normalCotangent P c) ∈ S := by
    intro c
    simpa only [map_zero, add_zero] using atlas_generator F hF c 0
  have hy : ∀ y : LinearMap.ker F.zeroMap,
      (Algebra.TensorProduct.includeRight : SymmetricAlgebra B (LinearMap.ker F.zeroMap)
      →ₐ[B] atlasAlgebra F) (SymmetricAlgebra.ι B _ y) ∈ S := by
    intro y
    simpa only [map_zero, zero_add] using atlas_generator F hF 0 y
  have hn : ∀ n : normalAlgebra P,
      (Algebra.TensorProduct.includeLeft : normalAlgebra P →ₐ[B] atlasAlgebra F) n ∈ S := by
    have ht : S.comap (Algebra.TensorProduct.includeLeft :
        normalAlgebra P →ₐ[B] atlasAlgebra F) = ⊤ := normal_generated _ hc
    intro n
    change n ∈ S.comap Algebra.TensorProduct.includeLeft
    rw [ht]
    trivial
  have hs : ∀ s : SymmetricAlgebra B (LinearMap.ker F.zeroMap),
      (Algebra.TensorProduct.includeRight : SymmetricAlgebra B (LinearMap.ker F.zeroMap)
        →ₐ[B] atlasAlgebra F) s ∈ S := by
    intro s
    induction s using SymmetricAlgebra.induction with
    | algebraMap b => simpa only [AlgHom.commutes] using S.algebraMap_mem b
    | ι y => exact hy y
    | add x y hx hy => simpa only [map_add] using S.add_mem hx hy
    | mul x y hx hy => simpa only [map_mul] using S.mul_mem hx hy
  intro t
  change t ∈ S
  induction t using TensorProduct.inductionOn with
  | tmul n s =>
    have hm := S.mul_mem (hn n) (hs s)
    simpa only [Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul] using hm
  | add x y hx hy => exact S.add_mem hx hy

end Helpers

variable {B : Type} [CommRing B] [Algebra ℂ B]
  (P : Algebra.Extension.{0} ℂ B) (F : ConePresentation P)

/-- **Surjectivity of the cone atlas homomorphism.** For any `ℂ`-algebra `B`, extension `P` of `B`,
and cone presentation `F` of `P` satisfying `IsObstructionTheory F`, the algebra homomorphism
`atlasHom F` onto the atlas algebra is surjective (neither `IsNoetherianRing B` nor a polynomial
presentation of `P.Ring` is required).

Source: derived here. -/
public theorem cone_atlas_closed_of_isObstructionTheory
    (hF : IsObstructionTheory F) : Function.Surjective (atlasHom F) :=
  atlas_surjective F hF

set_option linter.unusedVariables false in
/-- The actual POT atlas embeds as a closed cone in the obstruction bundle. -/
-- Retain `[IsNoetherianRing B]` and `_polynomial` to preserve the exact retired `WantedExt`
-- target signature; see `cone_atlas_closed_of_isObstructionTheory` for the general statement.
@[nolint unusedArguments]
public theorem cone_atlas_closed [IsNoetherianRing B]
    (_polynomial : ∃ n : ℕ, Nonempty (P.Ring ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ))
    (_pot : IsObstructionTheory F) : Function.Surjective (atlasHom F)
    :=
  cone_atlas_closed_of_isObstructionTheory P F _pot

end WantedExt.AlgebraicGeometry.AffinePOTVirtualClassWanted
