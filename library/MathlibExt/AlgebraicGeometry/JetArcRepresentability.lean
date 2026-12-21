/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.JetArcFunctors
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Cover.Directed
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Affineness of jet truncation

On the inverse image of an affine open under evaluation at zero, the universal jet lands
in that open: the zero section of a thickening is surjective on points. The jet therefore
extends across affinization of the test scheme, since taking the product with a finite free
disc preserves isomorphisms on global sections. Representability makes this extension an
inverse to the affinization map. Thus evaluation is affine, and truncations commute with it.

The public statement retains the finite-type hypothesis of the representability problem.
The argument for affineness only needs the given models, not finite type of the target.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.JetArcFunctors
open scoped TensorProduct

universe u

namespace MathlibExt.AlgebraicGeometry.JetArcFunctors

variable {k : Type u} [Field k] {m n : ℕ} {ι : Type u} [Fintype ι]

private lemma pushout_expansion {A B C : CommRingCat.{u}}
    (f : CommRingCat.of k ⟶ A) [Algebra k B]
    (p : A ⟶ C) (q : B ⟶ C)
    (h : IsPushout f (CommRingCat.ofHom (algebraMap k B)) p q) (b : Module.Basis ι k B) :
    Function.Bijective (fun a : ι → A ↦ ∑ i, p (a i) * q (b i)) := by
  let := f.hom.toAlgebra
  let t := CommRingCat.isPushout_tensorProduct k A B
  let e := t.isoPushout ≪≫ h.isoPushout.symm
  have hl : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ e.hom = p := by
    rw [Iso.trans_hom, Iso.symm_hom, t.inl_isoPushout_hom_assoc]
    exact h.inl_isoPushout_inv
  have hr : CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ e.hom = q := by
    rw [Iso.trans_hom, Iso.symm_hom, t.inr_isoPushout_hom_assoc]
    exact h.inr_isoPushout_inv
  have he := (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
  convert he.comp (b.baseChange A).equivFun.symm.bijective using 1
  funext a
  rw [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hl, ← hr, CommRingCat.comp_apply, CommRingCat.comp_apply, ← map_mul,
    Module.Basis.baseChange_apply]
  congr 1
  change (a i ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b i) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

private lemma prodSquare (D T : OverBase k) :
    IsPullback (prod.fst : D ⨯ T ⟶ D).left (prod.snd : D ⨯ T ⟶ T).left D.hom T.hom :=
  Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd) (prodIsProd D T)

private lemma prodMapSquare (D : OverBase k) {T Y : OverBase k} (f : T ⟶ Y) :
    IsPullback (prod.map (𝟙 D) f).left (prod.snd : D ⨯ T ⟶ T).left
      (prod.snd : D ⨯ Y ⟶ Y).left f.left := by
  apply IsPullback.of_right _ _ (prodSquare D Y)
  · rw [← Over.comp_left, prod.map_fst, Category.comp_id, Over.w]
    exact prodSquare D T
  · rw [← Over.comp_left, prod.map_snd, Over.comp_left]

private def expandDisc (b : Module.Basis ι k (TruncatedRing k n)) (T : OverBase k)
    (a : ι → Γ(T.left, ⊤)) : Γ((disc k n ⨯ T).left, ⊤) :=
  ∑ i, (prod.snd : disc k n ⨯ T ⟶ T).left.appTop (a i) *
    (prod.fst : disc k n ⨯ T ⟶ disc k n).left.appTop
      ((Scheme.ΓSpecIso (.of (TruncatedRing k n))).inv (b i))

set_option backward.isDefEq.respectTransparency false in
private lemma expandDisc_affine (b : Module.Basis ι k (TruncatedRing k n))
    (T : OverBase k) [IsAffine T.left] : Function.Bijective (expandDisc b T) := by
  let D := disc k n
  have : IsAffine D.left := inferInstanceAs (IsAffine (Spec (.of (TruncatedRing k n))))
  have h := isPushout_appTop_of_isPullback (prodSquare D T).flip
  let i := Scheme.ΓSpecIso (.of k)
  let j := Scheme.ΓSpecIso (.of (TruncatedRing k n))
  refine pushout_expansion (i.inv ≫ T.hom.appTop) (prod.snd : D ⨯ T ⟶ T).left.appTop
    (j.inv ≫ (prod.fst : D ⨯ T ⟶ D).left.appTop) ?_ b
  refine h.of_iso i (.refl _) j (.refl _) (by simp) ?_ (by simp) (by simp)
  rw [← Iso.inv_comp_eq, ← Category.assoc]
  let g := CommRingCat.ofHom (algebraMap k (TruncatedRing k n))
  change (i.inv ≫ (Spec.map g).appTop) ≫ j.hom = g
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private lemma expandDisc_natural (b : Module.Basis ι k (TruncatedRing k n))
    {T Y : OverBase k} (f : T ⟶ Y) (a : ι → Γ(Y.left, ⊤)) :
    (prod.map (𝟙 (disc k n)) f).left.appTop (expandDisc b Y a) =
      expandDisc b T (fun i ↦ f.left.appTop (a i)) := by
  simp only [expandDisc, map_sum, map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Over.comp_left, prod.map_snd, prod.map_fst, Category.comp_id]

open AffineSpace in
private lemma section_ext {Y : Scheme.{u}} (𝒰 : Y.OpenCover) {a b : Γ(Y, ⊤)}
    (h : ∀ i, (𝒰.f i).appTop a = (𝒰.f i).appTop b) : a = b := by
  let e := toSpecMvPolyIntEquiv (X := Y) PUnit.{u + 1}
  have he : e.symm (fun _ ↦ a) = e.symm (fun _ ↦ b) := by
    apply 𝒰.hom_ext
    intro i
    apply (toSpecMvPolyIntEquiv _).injective
    funext j
    simp only [toSpecMvPolyIntEquiv_comp, e, Equiv.apply_symm_apply, h]
  exact congrFun (e.symm.injective he) PUnit.unit

-- On an arbitrary test scheme the unique affine expansions glue coefficient by coefficient.
open AffineSpace in
private lemma expandDisc_bijective (b : Module.Basis ι k (TruncatedRing k n))
    (Y : OverBase k) : Function.Bijective (expandDisc b Y) := by
  let 𝒰 := Y.left.directedAffineCover
  let T (i : 𝒰.I₀) : OverBase k := Over.mk (𝒰.f i ≫ Y.hom)
  let f (i : 𝒰.I₀) : T i ⟶ Y := Over.homMk (𝒰.f i) rfl
  let D := disc k n
  let g (i : 𝒰.I₀) := prod.map (𝟙 D) (f i)
  have hf (i : 𝒰.I₀) : Function.Bijective (expandDisc b (T i)) := by
    have : IsAffine (T i).left := (show Y.left.affineOpens from i).2
    exact expandDisc_affine b (T i)
  constructor
  · intro a a' h
    funext j
    apply section_ext 𝒰
    intro i
    have e := congrArg (fun x ↦ (g i).left.appTop x) h
    rw [show g i = prod.map (𝟙 (disc k n)) (f i) from rfl, expandDisc_natural,
      expandDisc_natural] at e
    exact congrFun ((hf i).injective e) j
  intro s
  choose a ha using fun i ↦ (hf i).surjective ((g i).left.appTop s)
  let u (i : 𝒰.I₀) := (toSpecMvPolyIntEquiv ι (X := 𝒰.X i)).symm (a i)
  have hu {i j : 𝒰.I₀} (r : i ⟶ j) : 𝒰.trans r ≫ u j = u i := by
    let t : T i ⟶ T j := Over.homMk (𝒰.trans r) (by
      change 𝒰.trans r ≫ 𝒰.f j ≫ Y.hom = 𝒰.f i ≫ Y.hom
      rw [← Category.assoc, 𝒰.trans_map])
    have ht : t ≫ f j = f i := Over.OverMorphism.ext (𝒰.trans_map r)
    have ht' : prod.map (𝟙 D) t ≫ g j = g i := by
      simp only [g, prod.map_map, Category.id_comp, ht]
    apply (toSpecMvPolyIntEquiv ι).injective
    have h : (fun l ↦ t.left.appTop (a j l)) = a i := by
      apply (hf i).injective
      rw [← expandDisc_natural, ha, ha, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        ← Over.comp_left, ht']
    funext l
    simp only [u, toSpecMvPolyIntEquiv_comp, Equiv.apply_symm_apply]
    exact congrFun h l
  let v := 𝒰.glueMorphismsOfLocallyDirected u hu
  let c := toSpecMvPolyIntEquiv ι v
  have hc (i : 𝒰.I₀) : (fun l ↦ (f i).left.appTop (c l)) = a i := by
    funext l
    change (𝒰.f i).appTop (toSpecMvPolyIntEquiv ι v l) = _
    rw [← toSpecMvPolyIntEquiv_comp, show 𝒰.f i ≫ v = u i from
      𝒰.map_glueMorphismsOfLocallyDirected u hu i]
    exact congrFun (Equiv.apply_symm_apply _ (a i)) l
  refine ⟨c, section_ext (𝒰.pullback₁ (prod.snd : D ⨯ Y ⟶ Y).left) ?_⟩
  intro (i : 𝒰.I₀)
  have h : (g i).left.appTop (expandDisc b Y c) = (g i).left.appTop s := by
    rw [expandDisc_natural b (f i), hc i]
    exact ha i
  let p := prodMapSquare D (f i)
  change (pullback.fst _ (f i).left).appTop _ = (pullback.fst _ (f i).left).appTop _
  rw [← p.isoPullback_inv_fst, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, h]

private lemma thickening_iso {T Y : OverBase k} (f : T ⟶ Y) [IsIso f.left.appTop] (n : ℕ) :
    IsIso (prod.map (𝟙 (disc k n)) f).left.appTop := by
  have : Module.Finite k (TruncatedRing k n) := by
    unfold TruncatedRing augmentationIdeal
    rw [Ideal.span_singleton_pow]
    exact (Polynomial.monic_X_pow _).finite_quotient
  let b := Module.Free.chooseBasis k (TruncatedRing k n)
  have hf := (ConcreteCategory.isIso_iff_bijective f.left.appTop).mp inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := (expandDisc_bijective b Y).surjective x
    obtain ⟨y, rfl⟩ := (expandDisc_bijective b Y).surjective y
    rw [expandDisc_natural, expandDisc_natural] at h
    exact congrArg _ (funext fun i ↦ hf.injective
      (congrFun ((expandDisc_bijective b T).injective h) i))
  · intro x
    obtain ⟨x, rfl⟩ := (expandDisc_bijective b T).surjective x
    choose y hy using fun i ↦ hf.surjective (x i)
    exact ⟨expandDisc b Y y, (expandDisc_natural b f y).trans (congrArg _ (funext hy))⟩

private def atZero (k : Type u) [Field k] (n : ℕ) : TruncatedRing k n →+* k :=
  Ideal.Quotient.lift _ Polynomial.constantCoeff (by
    intro a ha
    rw [← RingHom.mem_ker, Polynomial.ker_constantCoeff]
    exact Ideal.pow_le_self (Nat.succ_ne_zero n) ha)

private lemma zero_surjective (k : Type u) [Field k] (n : ℕ) :
    Surjective (Spec.map (CommRingCat.ofHom (atZero k n))) := by
  let q := Ideal.Quotient.mk (augmentationIdeal k ^ (n + 1))
  constructor
  change Function.Surjective (PrimeSpectrum.comap (atZero k n))
  intro x
  have h : PrimeSpectrum.comap q x ∈ Set.range (PrimeSpectrum.comap
      (Polynomial.constantCoeff : Polynomial k →+* k)) := by
    have hx : PrimeSpectrum.comap q x ∈ Set.range (PrimeSpectrum.comap q) := ⟨x, rfl⟩
    rw [range_comap_of_surjective _ _ Polynomial.constantCoeff_surjective,
      Polynomial.ker_constantCoeff]
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_pow _ (Nat.succ_ne_zero n)] at hx
    exact hx
  obtain ⟨y, hy⟩ := h
  refine ⟨y, PrimeSpectrum.comap_injective_of_surjective q Ideal.Quotient.mk_surjective ?_⟩
  change (PrimeSpectrum.comap q ∘ PrimeSpectrum.comap (atZero k n)) y = _
  rw [← PrimeSpectrum.comap_comp]
  exact hy

private def zeroMap (n : ℕ) (T : OverBase k) : T ⟶ disc k n :=
  Over.homMk (T.hom ≫ Spec.map (CommRingCat.ofHom (atZero k n))) (by
    change (_ ≫ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (TruncatedRing k n))) = _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h : (atZero k n).comp (algebraMap k (TruncatedRing k n)) = RingHom.id k := by
      ext a
      exact Polynomial.coeff_C_zero
    rw [h]
    simp)

private def zeroSection (n : ℕ) (T : OverBase k) : T ⟶ disc k n ⨯ T :=
  prod.lift (zeroMap n T) (𝟙 T)

set_option backward.isDefEq.respectTransparency false in
private lemma zeroSection_surjective (n : ℕ) (T : OverBase k) :
    Surjective (zeroSection n T).left := by
  let z : Spec (.of k) ⟶ (disc k n).left := Spec.map (CommRingCat.ofHom (atZero k n))
  have hz : z ≫ (disc k n).hom = 𝟙 _ := by
    have h := Over.w (zeroMap n (Over.mk (𝟙 (Spec (.of k)))))
    change (𝟙 _ ≫ z) ≫ (disc k n).hom = 𝟙 _ at h
    rwa [Category.id_comp] at h
  have sq : IsPullback (zeroSection n T).left T.hom
      (prod.fst : disc k n ⨯ T ⟶ disc k n).left z := by
    apply IsPullback.of_right _ _ (prodSquare (disc k n) T).flip
    · rw [← Over.comp_left, zeroSection, prod.lift_snd, Over.id_left, hz]
      exact IsPullback.id_horiz T.hom
    · rw [← Over.comp_left, zeroSection, prod.lift_fst]
      rfl
  exact MorphismProperty.of_isPullback (P := @Surjective) sq.flip (zero_surjective k n)

set_option backward.isDefEq.respectTransparency false in
private lemma zeroSection_natural {T Y : OverBase k} (f : T ⟶ Y) (n : ℕ) :
    zeroSection n T ≫ prod.map (𝟙 (disc k n)) f = f ≫ zeroSection n Y := by
  apply prod.hom_ext
  · simp only [zeroSection, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    apply Over.OverMorphism.ext
    simp only [zeroMap, Over.homMk_left, Over.comp_left, ← Category.assoc, Over.w]
  · simp [zeroSection]

set_option backward.isDefEq.respectTransparency false in
private lemma zeroSection_truncate (T : OverBase k) (h : m ≤ n) :
    zeroSection m T ≫ prod.map (discInclusion k h) (𝟙 T) = zeroSection n T := by
  apply prod.hom_ext
  · simp only [zeroSection, Category.assoc, prod.map_fst, prod.lift_fst_assoc, prod.lift_fst]
    apply Over.OverMorphism.ext
    have he : (atZero k m).comp (truncationRing k h).toRingHom = atZero k n := by
      apply RingHom.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    simp only [zeroMap, discInclusion, Over.homMk_left, Over.comp_left, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  · simp [zeroSection]

variable {X : OverBase k}

private def jet (N : JetModel k n X) (T : OverBase k) :
    (T ⟶ N.scheme) ≃ (disc k n ⨯ T ⟶ X) :=
  (N.representation.app (op T)).toEquiv

private lemma jet_natural (N : JetModel k n X) {T Y : OverBase k}
    (f : T ⟶ Y) (g : Y ⟶ N.scheme) :
    jet N T (f ≫ g) = prod.map (𝟙 (disc k n)) f ≫ jet N Y g :=
  N.representation.hom.naturality_apply f.op g

private def evaluate (N : JetModel k n X) : N.scheme ⟶ X :=
  zeroSection n N.scheme ≫ jet N N.scheme (𝟙 N.scheme)

private lemma evaluate_comp (N : JetModel k n X) {T : OverBase k} (f : T ⟶ N.scheme) :
    f ≫ evaluate N = zeroSection n T ≫ jet N T f := by
  rw [evaluate, ← Category.assoc, ← zeroSection_natural, Category.assoc, ← jet_natural,
    Category.comp_id]

private lemma truncate_evaluate (h : m ≤ n) (N : JetModel k n X) (M : JetModel k m X) :
    representedTruncation k h N M ≫ evaluate M = evaluate N := by
  have e : yoneda.map (representedTruncation k h N M) ≫ M.representation.hom =
      N.representation.hom ≫ truncate k h X := by
    rw [representedTruncation, Yoneda.fullyFaithful.map_preimage]
    simp
  have t := congrArg (fun φ : yoneda.obj N.scheme ⟶ jetFunctor k m X ↦
    φ.app (op N.scheme) (𝟙 N.scheme)) e
  change jet M N.scheme (𝟙 _ ≫ representedTruncation k h N M) =
    prod.map (discInclusion k h) (𝟙 N.scheme) ≫ jet N N.scheme (𝟙 _) at t
  rw [Category.id_comp] at t
  rw [evaluate_comp, t, ← Category.assoc, zeroSection_truncate, evaluate]

private lemma cancel_affine {T Y U : Scheme.{u}} (f : T ⟶ Y) [IsIso f.appTop]
    [IsAffine U] {g g' : Y ⟶ U} (h : f ≫ g = f ≫ g') : g = g' := by
  apply ext_of_isAffine
  rw [← cancel_mono f.appTop, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h]

private lemma extend_affine {T Y U : Scheme.{u}} (f : T ⟶ Y) [IsIso f.appTop]
    [IsAffine U] (g : T ⟶ U) : ∃ g' : Y ⟶ U, f ≫ g' = g := by
  refine ⟨Y.toSpecΓ ≫ Spec.map (g.appTop ≫ inv f.appTop) ≫ U.isoSpec.inv, ?_⟩
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp_assoc,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Category.assoc,
    ← Scheme.toSpecΓ_naturality, Category.assoc, ← Scheme.isoSpec_hom, Iso.hom_inv_id,
    Category.comp_id]

private lemma affine_of_split {Y : Scheme.{u}} (g : Spec Γ(Y, ⊤) ⟶ Y)
    (h : Y.toSpecΓ ≫ g = 𝟙 _) : IsAffine Y := by
  have : IsIso Y.toSpecΓ.appTop := by rw [Scheme.toSpecΓ_appTop]; infer_instance
  have h' : g ≫ Y.toSpecΓ = 𝟙 _ := by
    apply cancel_affine Y.toSpecΓ
    rw [← Category.assoc, h, Category.id_comp, Category.comp_id]
  exact ⟨⟨g, h, h'⟩⟩

-- Evaluate after any change of test scheme, retaining the actual open of the target.
private lemma mapsTo_iff (N : JetModel k n X) (U : X.left.Opens)
    {T : OverBase k} (f : T ⟶ N.scheme) :
    Set.range f.left ⊆ (↑((evaluate N).left ⁻¹ᵁ U) : Set N.scheme.left) ↔
      Set.range (jet N T f).left ⊆ (↑U : Set X.left) := by
  have e : f.left ≫ (evaluate N).left = (zeroSection n T).left ≫ (jet N T f).left :=
    congrArg Over.Hom.left (evaluate_comp N f)
  constructor
  · rintro h _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (zeroSection_surjective n T).surj x
    rw [← Scheme.Hom.comp_apply, ← e]
    exact h ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    change (evaluate N).left (f.left x) ∈ U
    rw [← Scheme.Hom.comp_apply, e]
    exact h ⟨_, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private lemma evaluate_affine (N : JetModel k n X) : IsAffineHom (evaluate N).left := by
  constructor
  intro U hU
  let V := (evaluate N).left ⁻¹ᵁ U
  let T : OverBase k := Over.mk (V.ι ≫ N.scheme.hom)
  let j : T ⟶ N.scheme := Over.homMk V.ι rfl
  have hu : Set.range (jet N T j).left ⊆ Set.range U.ι := by
    rw [U.range_ι, ← mapsTo_iff]
    exact V.range_ι.le
  let a := IsOpenImmersion.lift U.ι (jet N T j).left hu
  have : IsIso T.left.toSpecΓ.appTop := by rw [Scheme.toSpecΓ_appTop]; infer_instance
  obtain ⟨s, hs⟩ := extend_affine T.left.toSpecΓ T.hom
  let Y : OverBase k := Over.mk s
  let η : T ⟶ Y := Over.homMk T.left.toSpecΓ hs
  let d := prod.map (𝟙 (disc k n)) η
  have : IsIso η.left.appTop := ‹IsIso T.left.toSpecΓ.appTop›
  have : IsIso d.left.appTop := thickening_iso η n
  have : IsAffine U.toScheme := hU
  obtain ⟨b, hb⟩ := extend_affine d.left a
  have hd : d.left ≫ b ≫ U.ι = (jet N T j).left := by
    rw [← Category.assoc, hb, IsOpenImmersion.lift_fac]
  let w : disc k n ⨯ Y ⟶ X := Over.homMk (b ≫ U.ι) (by
    apply cancel_affine d.left
    rw [← Category.assoc, hd, Over.w, Over.w])
  let j' := (jet N Y).symm w
  have hj' : jet N Y j' = w := (jet N Y).apply_symm_apply w
  have hj : η ≫ j' = j := by
    apply (jet N T).injective
    rw [jet_natural, hj']
    exact Over.OverMorphism.ext hd
  have hv : Set.range j'.left ⊆ Set.range V.ι := by
    rw [V.range_ι, mapsTo_iff, hj']
    rintro _ ⟨x, rfl⟩
    exact (b x).property
  refine affine_of_split (Y := T.left) (IsOpenImmersion.lift V.ι j'.left hv) ?_
  rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
  exact congrArg Over.Hom.left hj

private lemma truncation_affine (h : m ≤ n) (N : JetModel k n X) (M : JetModel k m X) :
    IsAffineHom (representedTruncation k h N M).left := by
  have := evaluate_affine M
  rw [← IsAffineHom.comp_iff (g := (evaluate M).left), ← Over.comp_left, truncate_evaluate]
  exact evaluate_affine N

end MathlibExt.AlgebraicGeometry.JetArcFunctors

namespace WantedExt.AlgebraicGeometry.JetArcRepresentability

set_option linter.unusedVariables false in
/-- Affineness of the fixed, quotient-normalized truncation morphism. -/
public theorem jetTruncationAffine (k : Type u) [Field k]
    (X : OverBase k) (finite : IsFiniteTypeOverBase k X) (m n : ℕ) (h : m ≤ n)
    (N : JetModel k n X) (M : JetModel k m X) :
    IsAffineHom (representedTruncation k h N M).left :=
  truncation_affine h N M

end WantedExt.AlgebraicGeometry.JetArcRepresentability
