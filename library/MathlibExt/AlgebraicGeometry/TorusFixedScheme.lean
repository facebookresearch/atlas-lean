/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent.Roots
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The fixed subscheme of a complex multiplicative group action

The stabilizer in `Gₘ × X` is an immersion, not assumed closed. First impose the equations of
its scheme-theoretic image on each constant slice of the product. These equations hold on the
whole product with the resulting subscheme: testing Laurent polynomials at complex units detects
every coefficient, even over nonreduced complex algebras. Finally, the open part of the
immersion contains the whole product because a stabilizer containing a neighbourhood of the
identity contains every complex point of the irreducible group.
-/

set_option autoImplicit false
noncomputable section

namespace WantedExt.AlgebraicGeometry.VirtualLocalizationSources

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonObj
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry IntegralChowChernModels AlgebraicWeightBundleModels
open TorusFixedSchemeModels
open scoped TensorProduct

private abbrev A := LaurentPolynomial ℂ

private lemma laurent_ext {p : A} (h : ∀ φ : A →ₐ[ℂ] ℂ, φ p = 0) : p = 0 := by
  have : Infinite ℂˣ := Infinite.of_injective
    (fun n : ℕ ↦ Units.mk0 (n + 1 : ℂ) (by exact_mod_cast Nat.succ_ne_zero n)) (by
      intro m n e
      have hmn : (m : ℂ) + 1 = n + 1 := congrArg Units.val e
      exact_mod_cast add_right_cancel hmn)
  apply LaurentPolynomial.eq_zero_of_infinite_smeval_eq_zero (S := ℂ)
  refine Set.infinite_univ.mono fun z _ ↦ ?_
  change p.smeval z = 0
  rw [← LaurentPolynomial.eval₂_eq_smeval]
  exact h { toRingHom := LaurentPolynomial.eval₂ (algebraMap ℂ ℂ) z
            commutes' := fun r ↦ LaurentPolynomial.eval₂_C _ _ r }

section Affine

variable {R : Type} [CommRing R] [Algebra ℂ R]

private def specialize (q : A →ₐ[ℂ] R) : A ⊗[ℂ] R →ₐ[ℂ] R :=
  Algebra.TensorProduct.lift q (AlgHom.id ℂ R) (fun _ _ ↦ Commute.all _ _)

-- Take coordinates in a complex basis of R, without requiring R to be reduced.
private lemma tensor_ext {p : A ⊗[ℂ] R}
    (h : ∀ φ : A →ₐ[ℂ] ℂ, specialize ((Algebra.ofId ℂ R).comp φ) p = 0) : p = 0 := by
  let b := Module.Free.chooseBasis ℂ R
  apply (b.baseChange A).repr.injective
  ext i : 1
  rw [map_zero, Finsupp.zero_apply]
  apply laurent_ext
  intro φ
  have he (z : A ⊗[ℂ] R) : φ ((b.baseChange A).repr z i) =
      b.repr (specialize ((Algebra.ofId ℂ R).comp φ) z) i := by
    induction z with
    | tmul a r => simp [specialize, ← Algebra.smul_def, mul_comm (b.repr r i)]
    | add a c ha hc => simp [ha, hc]
  rw [he, h, map_zero, Finsupp.zero_apply]

omit [Algebra ℂ R] in
private lemma test_ideal {B : Type} [CommRing B] {ι' : Type} (ev : ι' → B →+* R)
    (he : ∀ z, (∀ i, ev i z = 0) → z = 0) (J : (Spec (.of B)).IdealSheafData)
    (hJ : ∀ i, J ≤ (Spec.map (CommRingCat.ofHom (ev i))).ker) : J = ⊥ := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.ideal_bot]
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of B)).inv).2 z
  suffices x = 0 by simp [this]
  apply he
  intro i
  let f := CommRingCat.ofHom (ev i)
  have hx := (Spec.map f).ideal_ker_le ⟨⊤, isAffineOpen_top _⟩ (hJ i _ hz)
  change (Spec.map f).appTop ((Scheme.ΓSpecIso (.of B)).inv x) = 0 at hx
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).1
  rw [map_zero]
  change (f ≫ (Scheme.ΓSpecIso (.of R)).inv) x = 0
  rw [Scheme.ΓSpecIso_inv_naturality]
  exact hx

private abbrev affine (B : Type) [CommRing B] [Algebra ℂ B] : Over base :=
  (Spec (.of B)).asOver (Spec (.of ℂ))

private def specMap {B : Type} [CommRing B] [Algebra ℂ B] (q : B →ₐ[ℂ] R) :
    affine R ⟶ affine B :=
  Over.homMk (Spec.map (CommRingCat.ofHom q.toRingHom)) (Spec.homEquivAlgHom.symm q).property

private lemma specMap_comp {B C : Type} [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    (q : B →ₐ[ℂ] R) (s : C →ₐ[ℂ] B) : specMap q ≫ specMap s = specMap (q.comp s) := by
  ext1
  exact (Spec.map_comp (CommRingCat.ofHom s.toRingHom) (CommRingCat.ofHom q.toRingHom)).symm

private abbrev Pt := 𝟙_ (Over base)

private def slice (Y : Over base) (g : Pt ⟶ Gm) : Y ⟶ Gm ⊗ Y :=
  lift (toUnit Y ≫ g) (𝟙 Y)

private def productMap {Y : Over base} (y : affine R ⟶ Y) : affine (A ⊗[ℂ] R) ⟶ Gm ⊗ Y :=
  lift (specMap Algebra.TensorProduct.includeLeft) (specMap Algebra.TensorProduct.includeRight ≫ y)

private lemma specialize_productMap {Y : Over base} (y : affine R ⟶ Y) (s : A →ₐ[ℂ] R) :
    specMap (specialize s) ≫ productMap y = lift (specMap s) y := by
  have hr : specMap (specialize s) ≫ specMap Algebra.TensorProduct.includeRight = 𝟙 _ := by
    rw [specMap_comp]
    have he : (specialize s).comp Algebra.TensorProduct.includeRight = AlgHom.id ℂ R :=
      Algebra.TensorProduct.lift_comp_includeRight s (AlgHom.id ℂ R) (fun _ _ ↦ Commute.all _ _)
    rw [he]
    ext1
    exact Spec.map_id (.of R)
  rw [productMap, comp_lift, specMap_comp, ← Category.assoc, hr, Category.id_comp]
  rw [specialize, Algebra.TensorProduct.lift_comp_includeLeft]

private def unitToAffine : Pt ⟶ affine ℂ :=
  Over.homMk (𝟙 base) ((Category.id_comp (Spec.map (𝟙 (.of ℂ)))).trans (Spec.map_id (.of ℂ)))

private lemma specMap_ofId : specMap (Algebra.ofId ℂ R) = toUnit (affine R) ≫ unitToAffine := by
  ext1
  rw [Over.comp_left, Over.toUnit_left]
  exact (Category.comp_id (affine R).hom).symm

private lemma constant_slice {Y : Over base} (y : affine R ⟶ Y) (φ : A →ₐ[ℂ] ℂ) :
    ∃ g : Pt ⟶ Gm, lift (specMap ((Algebra.ofId ℂ R).comp φ)) y = y ≫ slice Y g := by
  refine ⟨unitToAffine ≫ specMap φ, ?_⟩
  rw [← specMap_comp, specMap_ofId, slice, comp_lift, Category.comp_id, Category.assoc,
    ← Category.assoc y, toUnit_unique (y ≫ toUnit Y) (toUnit (affine R))]

private lemma test_affine_slice {Y : Over base} (J : (Gm ⊗ Y).left.IdealSheafData)
    (h : ∀ g : Pt ⟶ Gm, J ≤ (slice Y g).left.ker) (y : affine R ⟶ Y) (q : A →ₐ[ℂ] R) :
    J ≤ (lift (specMap q : affine R ⟶ Gm) y).left.ker := by
  have H : J.comap (productMap y).left = ⊥ := by
    refine test_ideal (fun φ : A →ₐ[ℂ] ℂ ↦ (specialize ((Algebra.ofId ℂ R).comp φ)).toRingHom)
      (fun _ ↦ tensor_ext) _ fun φ ↦ ?_
    change J.comap (productMap y).left ≤ (specMap (specialize ((Algebra.ofId ℂ R).comp φ))).left.ker
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_ker,
      ← Over.comp_left]
    obtain ⟨g, he⟩ := constant_slice y φ
    rw [specialize_productMap, he, Over.comp_left]
    exact (h g).trans (y.left.le_ker_comp _)
  rw [← specialize_productMap, Over.comp_left, Scheme.Hom.ker_comp,
    Scheme.IdealSheafData.le_map_iff_comap_le, H]
  exact bot_le

end Affine

private lemma test_spec {Y : Over base} (J : (Gm ⊗ Y).left.IdealSheafData)
    (h : ∀ g : Pt ⟶ Gm, J ≤ (slice Y g).left.ker) {R : CommRingCat}
    (z : Spec R ⟶ (Gm ⊗ Y).left) : J ≤ z.ker := by
  let : Algebra ℂ R := (Spec.preimage (z ≫ (Gm ⊗ Y).hom)).hom.toAlgebra
  let t : affine R ⟶ Gm ⊗ Y := Over.homMk z (Spec.map_preimage _).symm
  let q : A →ₐ[ℂ] R := Spec.homEquivAlgHom ⟨(t ≫ fst _ _).left, Over.w _⟩
  have he : specMap q = t ≫ fst _ _ := by
    ext1
    exact Spec.map_preimage _
  have ht := test_affine_slice J h (t ≫ snd _ _) q
  rw [he, ← comp_lift, lift_fst_snd, Category.comp_id] at ht
  exact ht

private lemma test_slices {Y : Over base} (J : (Gm ⊗ Y).left.IdealSheafData)
    (h : ∀ g : Pt ⟶ Gm, J ≤ (slice Y g).left.ker) : J = ⊥ := by
  apply eq_bot_iff.mpr
  let Z := (Gm ⊗ Y).left
  rw [← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 Z),
    ← Scheme.Hom.iInf_ker_openCover_map_comp (𝟙 Z) Z.affineCover]
  exact le_iInf fun i ↦ test_spec J h (Z.affineCover.f i ≫ 𝟙 Z)

private abbrev pt : Pt.left := IsLocalRing.closedPoint ℂ

private lemma rational_of_closed {Z : Over base} [LocallyOfFiniteType Z.hom]
    (z : Z.left) (hz : IsClosed {z}) : ∃ t : Pt ⟶ Z, t.left pt = z :=
  ⟨Over.homMk (pointOfClosedPoint Z.hom z hz) (pointOfClosedPoint_comp Z.hom z hz),
    pointOfClosedPoint_apply Z.hom z hz _⟩

private lemma open_of_rational {Z : Over base} [LocallyOfFiniteType Z.hom]
    (U : Z.left.Opens) (h : ∀ t : Pt ⟶ Z, t.left pt ∈ U) (z : Z.left) : z ∈ U := by
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  by_contra hz
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints (Z := (U : Set Z.left)ᶜ)
    ⟨z, hz⟩ U.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨t, rfl⟩ := rational_of_closed (Z := Z) x hc
  exact hx (h t)

-- For each g one can find both h and gh in an open neighbourhood of the identity.
private lemma translates {G : Over base} [GrpObj G] [LocallyOfFiniteType G.hom]
    [IrreducibleSpace G.left] (U : G.left.Opens) (h : (1 : Pt ⟶ G).left pt ∈ U)
    (g : Pt ⟶ G) : ∃ t : Pt ⟶ G, t.left pt ∈ U ∧ (g * t).left pt ∈ U := by
  let m := (toUnit G ≫ g) * 𝟙 G
  have hm (t : Pt ⟶ G) : t ≫ m = g * t := by
    rw [MonObj.comp_mul, ← Category.assoc, toUnit_unique (t ≫ toUnit G) (𝟙 Pt),
      Category.id_comp, Category.comp_id]
  have hn : (m.left ⁻¹' (U : Set G.left)).Nonempty := by
    refine ⟨(g⁻¹).left pt, ?_⟩
    change m.left ((g⁻¹).left pt) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hm, mul_inv_cancel]
    exact h
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have ho := U.isOpen.preimage m.left.continuous
  obtain ⟨z, ⟨hz, hmz⟩, hc⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter U.isOpen ho ⟨_, h⟩ hn) (U.isOpen.inter ho).isLocallyClosed
  obtain ⟨t, rfl⟩ := rational_of_closed (Z := G) z hc
  exact ⟨t, hz, by rw [← hm]; exact hmz⟩

-- For an immersion, the ideal of the scheme-theoretic image and the open condition
-- of landing in its coborder together characterize factorization.
private lemma factors {S Z W : Scheme.{0}} (e : W ⟶ Z) [IsImmersion e] [QuasiCompact e]
    (f : S ⟶ Z) (h : e.ker ≤ f.ker) (ho : ∀ s, f s ∈ e.coborderRange) :
    ∃ l, l ≫ e = f := by
  have hc : e.imageι.ker ≤ f.ker := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
    exact h
  have hu : Set.range f ⊆ Set.range e.coborderRange.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨s, rfl⟩
    exact ho s
  let p := IsImmersion.isPullback_toImage_liftCoborder e
  let c := IsClosedImmersion.lift e.imageι f hc
  let u := IsOpenImmersion.lift e.coborderRange.ι f hu
  have w : c ≫ e.imageι = u ≫ e.coborderRange.ι := by simp [c, u]
  refine ⟨p.lift c u w, ?_⟩
  calc
    _ = p.lift c u w ≫ e.toImage ≫ e.imageι := by rw [Scheme.Hom.toImage_imageι]
    _ = f := by rw [← Category.assoc, p.lift_fst, IsClosedImmersion.lift_fac]

section Stabilizer

variable {G X Y : Over base} [GrpObj G] [ModObj G X]

private abbrev stabilizerMap (G X : Over base) [GrpObj G] [ModObj G X] :=
  equalizer.ι γ[G,X].left (snd G X).left

private lemma mem_stabilizer (g : Pt ⟶ G) (x : Pt ⟶ X) (h : g • x = x) :
    (lift g x).left pt ∈ (stabilizerMap G X).coborderRange := by
  have he : (lift g x).left ≫ γ[G,X].left = (lift g x).left ≫ (snd G X).left := by
    rw [← Over.comp_left, ← Over.comp_left, lift_snd, ← Hom.smul_def, h]
  apply subset_coborder
  exact ⟨(equalizer.lift _ he) pt, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩

variable [QuasiSeparatedSpace X.left]

private lemma smul_eq_of_mem (g : Pt ⟶ G) (x : Pt ⟶ X)
    (h : (stabilizerMap G X).ker ≤ (lift g x).left.ker)
    (ho : (lift g x).left pt ∈ (stabilizerMap G X).coborderRange) : g • x = x := by
  have : Subsingleton Pt.left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  obtain ⟨l, hl⟩ := factors (stabilizerMap G X) (lift g x).left h
    (fun s ↦ by rw [Subsingleton.elim s pt]; exact ho)
  rw [Hom.smul_def]
  ext1
  conv_rhs => rw [← lift_snd g x]
  rw [Over.comp_left, Over.comp_left, ← hl, Category.assoc, equalizer.condition, Category.assoc]

private lemma stabilizer_full [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]
    (x : Pt ⟶ X) (h : ∀ g : Pt ⟶ G, (stabilizerMap G X).ker ≤ (lift g x).left.ker)
    (g : Pt ⟶ G) : g • x = x := by
  let a := lift (𝟙 G) (toUnit G ≫ x)
  let U := a.left ⁻¹ᵁ (stabilizerMap G X).coborderRange
  have hu (t : Pt ⟶ G) : t.left pt ∈ U ↔
      (lift t x).left pt ∈ (stabilizerMap G X).coborderRange := by
    have ha : t ≫ a = lift t x := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, toUnit_unique (t ≫ toUnit G) (𝟙 Pt),
        Category.id_comp]
    change a.left (t.left pt) ∈ (stabilizerMap G X).coborderRange ↔ _
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ha]
  obtain ⟨t, ht, hgt⟩ := translates U ((hu 1).mpr (mem_stabilizer 1 x (one_smul _ _))) g
  have hgt' := smul_eq_of_mem (g * t) x (h _) ((hu _).mp hgt)
  rwa [mul_smul, smul_eq_of_mem t x (h t) ((hu t).mp ht)] at hgt'

private lemma fixed_of_ker [LocallyOfFiniteType G.hom] [IrreducibleSpace G.left]
    [LocallyOfFiniteType Y.hom] (j : Y ⟶ X)
    (h : (stabilizerMap G X).ker ≤ (G ◁ j).left.ker) : FixedPoint G X j := by
  have : LocallyOfFiniteType (G ⊗ Y).hom := by rw [Over.tensorObj_hom]; infer_instance
  have ho : ∀ s, (G ◁ j).left s ∈ (stabilizerMap G X).coborderRange := by
    refine open_of_rational (Z := G ⊗ Y) ((G ◁ j).left ⁻¹ᵁ (stabilizerMap G X).coborderRange) ?_
    intro t
    let y := t ≫ snd G Y
    have hx (g : Pt ⟶ G) : (stabilizerMap G X).ker ≤ (lift g (y ≫ j)).left.ker := by
      rw [← lift_whiskerLeft, Over.comp_left]
      exact h.trans (Scheme.Hom.le_ker_comp _ _)
    have ht : t ≫ (G ◁ j) = lift (t ≫ fst _ _) (y ≫ j) := by
      rw [← lift_whiskerLeft]
      dsimp only [y]
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    change (G ◁ j).left (t.left pt) ∈ (stabilizerMap G X).coborderRange
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ht]
    exact mem_stabilizer _ _ (stabilizer_full (y ≫ j) hx _)
  obtain ⟨l, hl⟩ := factors (stabilizerMap G X) (G ◁ j).left h ho
  unfold FixedPoint
  rw [← whiskerLeft_snd]
  ext1
  rw [Over.comp_left, Over.comp_left, ← hl, Category.assoc, equalizer.condition, Category.assoc]

end Stabilizer

section FixedIdeal

variable {X Y : Over base} [ModObj Gm X]

private def fixedIdeal (X : Over base) [ModObj Gm X] : X.left.IdealSheafData :=
  ⨆ g : Pt ⟶ Gm, (stabilizerMap Gm X).ker.comap (slice X g).left

private lemma fixedIdeal_le_iff (j : Y ⟶ X) : fixedIdeal X ≤ j.left.ker ↔
    (stabilizerMap Gm X).ker ≤ (Gm ◁ j).left.ker := by
  let J := (stabilizerMap Gm X).ker
  have he (g : Pt ⟶ Gm) : j ≫ slice X g = slice Y g ≫ (Gm ◁ j) := by
    rw [slice, slice, comp_lift, lift_whiskerLeft, Category.comp_id, Category.id_comp,
      ← Category.assoc, toUnit_unique (j ≫ toUnit X) (toUnit Y)]
  have hs (g : Pt ⟶ Gm) : J.comap (slice X g).left ≤ j.left.ker ↔
      J.comap (Gm ◁ j).left ≤ (slice Y g).left.ker := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.le_map_iff_comap_le,
      Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.map_ker, ← Over.comp_left,
      ← Over.comp_left, he]
  change (⨆ g : Pt ⟶ Gm, J.comap (slice X g).left) ≤ j.left.ker ↔ J ≤ (Gm ◁ j).left.ker
  rw [iSup_le_iff, ← Scheme.IdealSheafData.map_bot (Gm ◁ j).left,
    Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]
  constructor
  · exact fun h ↦ test_slices _ fun g ↦ (hs g).mp (h g)
  · exact fun h g ↦ (hs g).mpr (h.le.trans bot_le)

private lemma fixedIdeal_le (j : Y ⟶ X) (h : FixedPoint Gm X j) : fixedIdeal X ≤ j.left.ker := by
  apply (fixedIdeal_le_iff j).mpr
  have he : (Gm ◁ j).left ≫ γ[Gm,X].left = (Gm ◁ j).left ≫ (snd Gm X).left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd, h]
  exact (Scheme.Hom.le_ker_comp (equalizer.lift _ he) (stabilizerMap Gm X)).trans_eq
    (congrArg Scheme.Hom.ker (equalizer.lift_ι _ he))

private lemma fixed_of_fixedIdeal_le [QuasiSeparatedSpace X.left] [LocallyOfFiniteType Y.hom]
    (j : Y ⟶ X) (h : fixedIdeal X ≤ j.left.ker) : FixedPoint Gm X j := by
  have : IrreducibleSpace Gm.left := inferInstanceAs (IrreducibleSpace (Spec (.of A)))
  have : LocallyOfFiniteType Gm.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact fixed_of_ker j ((fixedIdeal_le_iff j).mp h)

end FixedIdeal

/-- For a finite-type noetherian complex scheme with a `Gₘ`-action, the closed subscheme
representing fixed maps from all complex schemes, including nonreduced test schemes. A map
is fixed when its action and projection agree over the whole product with `Gₘ`. -/
public def actual_fixed_scheme (X : SchemeData) [ModObj Gm X.scheme] :
    FixedSchemeModel Gm X.scheme := by
  let I := fixedIdeal X.scheme
  let Y := Over.mk (I.subschemeι ≫ X.scheme.hom)
  let j : Y ⟶ X.scheme := Over.homMk I.subschemeι rfl
  have hj : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hk : j.left.ker = fixedIdeal X.scheme := I.ker_subschemeι
  have : LocallyOfFiniteType Y.hom :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ X.scheme.hom))
  refine ⟨Y, j, fixed_of_fixedIdeal_le j hk.ge, ?_⟩
  intro T x hx
  have hl := hk.le.trans (fixedIdeal_le x hx)
  let l := IsClosedImmersion.lift j.left x.left hl
  have he : l ≫ j.left = x.left := IsClosedImmersion.lift_fac _ _ _
  have hw : l ≫ Y.hom = T.hom := by rw [← Over.w j, ← Category.assoc, he, Over.w]
  refine ⟨Over.homMk l hw, Over.OverMorphism.ext he, fun m hm ↦ ?_⟩
  ext1
  apply (cancel_mono j.left).mp
  exact (congrArg Over.Hom.left hm).trans he.symm

end WantedExt.AlgebraicGeometry.VirtualLocalizationSources
