/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ModelLineMetrics
public import MathlibExt.AlgebraicGeometry.RelativePolynomialProjectivity
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Continuous model norms

This module proves `WantedExt.AlgebraicGeometry.IntegralModelMetrics.continuousModelNorm`.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.IntegralModelMetrics

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.ModelLineMetrics

section Helpers

set_option backward.isDefEq.respectTransparency false

open Opposite TopologicalSpace
open scoped TensorProduct

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))}
  {hK : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {L : X.left.Modules}

private lemma isOpen_regularDomain (U : X.left.Opens) :
    IsOpen {p : NonArchPoint K X | p.val.schemePoint ∈ U} := by
  let S : Set (Point K X) := {p | p.schemePoint ∈ U}
  have hS : IsOpen S := by
    apply TopologicalSpace.GenerateOpen.basic
    exact ⟨U, 0, Set.univ, isOpen_univ, Set.ext fun _ ↦ by simp [S]⟩
  exact hS.preimage (continuous_subtype_val : Continuous (Subtype.val : NonArchPoint K X → _))

private lemma continuous_regularEval {T : Type*} [TopologicalSpace T]
    (q : T → NonArchPoint K X) (hq : Continuous q)
    {U : X.left.Opens} (a : Γ(X.left, U)) (hU : ∀ t, (q t).val.schemePoint ∈ U) :
    Continuous (fun t ↦ (q t).val.eval K X a (hU t)) := by
  rw [continuous_def]
  intro W hW
  let S : Set (Point K X) := {p | ∃ hp : p.schemePoint ∈ U, p.eval K X a hp ∈ W}
  have hS : IsOpen S := TopologicalSpace.GenerateOpen.basic _ ⟨U, a, W, hW, rfl⟩
  have he : (fun t ↦ (q t).val.eval K X a (hU t)) ⁻¹' W = (Subtype.val ∘ q) ⁻¹' S := by
    ext t
    exact ⟨fun h ↦ ⟨hU t, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [he]
  exact hS.preimage (continuous_subtype_val.comp hq)

private lemma norm_completionUnit (p : Point K X) (a : X.left.residueField p.schemePoint) :
    ‖completionUnit K X p a‖ = p.absoluteValue a :=
  @UniformSpace.Completion.norm_coe (Residue K X p) _ (show Residue K X p from a)

private lemma isUnit_integerRing {k : Type} [NormedField k]
    {hk : ∀ a b : k, ‖a + b‖ ≤ max ‖a‖ ‖b‖} (a : integerRing k hk) :
    IsUnit a ↔ ‖a.val‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hm : ‖(u.val : k)‖ * ‖(↑(↑u⁻¹ : integerRing k hk) : k)‖ = 1 := by
      rw [← norm_mul]
      simpa only [Subring.coe_mul, Subring.coe_one, norm_one] using
        congrArg (fun t : integerRing k hk ↦ ‖t.val‖) u.mul_inv
    have h₁ : ‖(u.val : k)‖ ≤ 1 := u.val.property
    have h₂ : ‖(↑(↑u⁻¹ : integerRing k hk) : k)‖ ≤ 1 := (↑u⁻¹ : integerRing k hk).property
    have h := mul_le_mul_of_nonneg_left h₂ (norm_nonneg (u.val : k))
    rw [hm, mul_one] at h
    exact le_antisymm h₁ h
  · intro h
    have ha : (a : k) ≠ 0 := by
      intro hz
      simp [hz] at h
    let b : integerRing k hk := ⟨(a : k)⁻¹, by change ‖(a : k)⁻¹‖ ≤ 1; rw [norm_inv, h, inv_one]⟩
    exact IsUnit.of_mul_eq_one b (Subtype.ext (mul_inv_cancel₀ ha))

private lemma localIntegerRing {k : Type} [NormedField k]
    (hk : ∀ a b : k, ‖a + b‖ ≤ max ‖a‖ ‖b‖) : IsLocalRing (integerRing k hk) :=
  IsLocalRing.of_nonunits_add fun a b ha hb hab ↦ by
    have ha' : ‖a.val‖ < 1 := lt_of_le_of_ne a.property
      (fun h ↦ ha ((isUnit_integerRing a).2 h))
    have hb' : ‖b.val‖ < 1 := lt_of_le_of_ne b.property
      (fun h ↦ hb ((isUnit_integerRing b).2 h))
    exact ((isUnit_integerRing (a + b)).1 hab).not_lt
      ((hk a.val b.val).trans_lt (max_lt ha' hb'))

private lemma genericMap_isOpenImmersion (M : Model K X hK L) :
    IsOpenImmersion M.genericMap := by
  let R := integerRing K hK
  let : Algebra R K := R.subtype.toAlgebra
  have hloc (r : R) (hr : r.val ≠ 0)
      (h : ∀ z : K, ∃ n : ℕ, ‖z * r.val ^ n‖ ≤ 1) :
      IsOpenImmersion (Spec.map (CommRingCat.ofHom R.subtype)) := by
    let : IsLocalization.Away r K := (isLocalization_iff (.powers r) K).2
      ⟨by
        rintro ⟨_, n, rfl⟩
        exact (pow_ne_zero n hr).isUnit,
      fun z ↦ by
        obtain ⟨n, hn⟩ := h z
        exact ⟨⟨⟨_, hn⟩, ⟨r ^ n, n, rfl⟩⟩, rfl⟩,
      fun he ↦ ⟨1, by rw [Subtype.ext he]⟩⟩
    exact IsOpenImmersion.of_isLocalization r
  have hbase : IsOpenImmersion (Spec.map (CommRingCat.ofHom R.subtype)) := by
    by_cases hall : ∀ z : K, ‖z‖ ≤ 1
    · exact hloc 1 one_ne_zero (fun z ↦ ⟨0, by simpa using hall z⟩)
    · obtain ⟨a, ha'⟩ := not_forall.mp hall
      have ha := lt_of_not_ge ha'
      have ha₀ : a ≠ 0 := by
        intro h
        exact (not_lt_of_ge (show (0 : ℝ) ≤ 1 by norm_num)) (by simpa [h] using ha)
      have hπ : ‖a⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ ha
      refine hloc ⟨a⁻¹, hπ.le⟩ (inv_ne_zero ha₀) fun z ↦ ?_
      by_cases hz : z = 0
      · exact ⟨0, by simp [hz]⟩
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hz)) hπ
      refine ⟨n, ?_⟩
      rw [norm_mul, norm_pow]
      rw [mul_comm]
      exact ((lt_div_iff₀ (norm_pos_iff.mpr hz)).mp (by simpa [one_div] using hn)).le
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) M.genericSquare.flip hbase

private def centrePoint {M : Model K X hK L} {p : NonArchPoint K X} (C : Centre M p) :
    M.scheme :=
  letI : IsLocalRing (residueIntegers K X p) := localIntegerRing (completedUltrametric K X p)
  C.map (IsLocalRing.closedPoint (residueIntegers K X p))

private lemma centre_contains {M : Model K X hK L} {p : NonArchPoint K X} (C : Centre M p)
    {V : M.scheme.Opens} (h : centrePoint C ∈ V) :
    ∀ z : Spec (.of (residueIntegers K X p)), C.map z ∈ V := by
  let : IsLocalRing (residueIntegers K X p) := localIntegerRing (completedUltrametric K X p)
  exact fun z ↦ ((IsLocalRing.specializes_closedPoint z).map C.map.continuous).mem_open V.2 h

private lemma generic_mem {M : Model K X hK L} {p : NonArchPoint K X} (C : Centre M p)
    {V : M.scheme.Opens} (h : centrePoint C ∈ V) : M.genericMap p.val.schemePoint ∈ V := by
  let z : Spec (.of (CompletedResidue K X p.val)) :=
    IsLocalRing.closedPoint (CompletedResidue K X p.val)
  have hz := centre_contains C h (Spec.map (CommRingCat.ofHom (residueIntegers K X p).subtype) z)
  have he := congrArg (fun f : Spec (.of (CompletedResidue K X p.val)) ⟶ M.scheme ↦ f z) C.generic
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at he
  have hres := X.left.fromSpecResidueField_apply p.val.schemePoint
    (Spec.map (CommRingCat.ofHom (completionUnit K X p.val)) z)
  exact (he.trans (congrArg M.genericMap hres)) ▸ hz

private def specEval {R : CommRingCat.{0}} {Y : Scheme.{0}} (f : Spec R ⟶ Y)
    {V : Y.Opens} (h : ⊤ ≤ f ⁻¹ᵁ V) : Γ(Y, V) ⟶ R :=
  f.appLE V ⊤ h ≫ (Scheme.ΓSpecIso R).hom

private lemma specEval_comp {R : CommRingCat.{0}} {Y Z : Scheme.{0}} (f : Spec R ⟶ Y)
    (g : Y ⟶ Z) {V : Z.Opens} (h : ⊤ ≤ f ⁻¹ᵁ (g ⁻¹ᵁ V)) :
    specEval (f ≫ g) h = g.app V ≫ specEval f h := by
  unfold specEval
  erw [Scheme.Hom.comp_appLE, Category.assoc]

private lemma specEval_specMap {R S : CommRingCat.{0}} {Y : Scheme.{0}} (r : R ⟶ S)
    (f : Spec R ⟶ Y) {V : Y.Opens} (h : ⊤ ≤ f ⁻¹ᵁ V) :
    specEval (Spec.map r ≫ f) (fun z _ ↦ h (Set.mem_univ (Spec.map r z))) =
      specEval f h ≫ r := by
  have ht : (⊤ : (Spec S).Opens) ≤ Spec.map r ⁻¹ᵁ (⊤ : (Spec R).Opens) := by simp
  simp only [specEval, Category.assoc]
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map r) f V ⊤ ⊤ h ht, Category.assoc]
  have ht' : (Spec.map r).appLE ⊤ ⊤ ht = (Spec.map r).appTop := by simp [Scheme.Hom.appLE]
  rw [ht', Scheme.ΓSpecIso_naturality]

private lemma specEval_fromSpecStalk {Y : Scheme.{0}} {y : Y} {V : Y.Opens} (h : y ∈ V)
    (hV : ⊤ ≤ Y.fromSpecStalk y ⁻¹ᵁ V) :
    specEval (Y.fromSpecStalk y) hV = Y.presheaf.germ V y h := by
  simp only [specEval, Scheme.Hom.appLE, Scheme.fromSpecStalk_app h, Category.assoc,
    ← Functor.map_comp, ← op_comp]
  simp

private def centreScalar {M : Model K X hK L} {p : NonArchPoint K X} (C : Centre M p)
    {V : M.scheme.Opens} (h : centrePoint C ∈ V) :
    Γ(M.scheme, V) ⟶ .of (residueIntegers K X p) :=
  specEval C.map (fun z _ ↦ centre_contains C h z)

private lemma specEval_congr {R : CommRingCat.{0}} {Y : Scheme.{0}} {f g : Spec R ⟶ Y}
    (e : f = g) {V : Y.Opens} (hf : ⊤ ≤ f ⁻¹ᵁ V) (hg : ⊤ ≤ g ⁻¹ᵁ V) :
    specEval f hf = specEval g hg := by
  subst g
  rfl

private lemma centre_eval {M : Model K X hK L} {p : NonArchPoint K X} (C : Centre M p)
    {V : M.scheme.Opens} (h : centrePoint C ∈ V) (a : Γ(M.scheme, V)) :
    p.val.eval K X (M.genericMap.app V a) (generic_mem C h) = ‖(centreScalar C h a).val‖ := by
  have hV : (⊤ : (Spec (X.left.presheaf.stalk p.val.schemePoint)).Opens) ≤
      X.left.fromSpecStalk p.val.schemePoint ⁻¹ᵁ (M.genericMap ⁻¹ᵁ V) :=
    fun z _ ↦ ((IsLocalRing.specializes_closedPoint z).map
      (X.left.fromSpecStalk p.val.schemePoint).continuous).mem_open
        (M.genericMap ⁻¹ᵁ V).2 (by simpa using generic_mem C h)
  have he : Spec.map (CommRingCat.ofHom (residueIntegers K X p).subtype) ≫ C.map =
      Spec.map (CommRingCat.ofHom (localScalarMap K X p.val)) ≫
        X.left.fromSpecStalk p.val.schemePoint ≫ M.genericMap := by
    have hmap : CommRingCat.ofHom (localScalarMap K X p.val) =
        X.left.residue p.val.schemePoint ≫ CommRingCat.ofHom (completionUnit K X p.val) := rfl
    simpa only [Scheme.fromSpecResidueField, ← Category.assoc, ← Spec.map_comp, hmap]
      using C.generic
  have hE : centreScalar C h ≫ CommRingCat.ofHom (residueIntegers K X p).subtype =
      M.genericMap.app V ≫ X.left.presheaf.germ _ p.val.schemePoint (generic_mem C h) ≫
        CommRingCat.ofHom (localScalarMap K X p.val) := by
    refine (specEval_specMap _ _ (fun z _ ↦ centre_contains C h z)).symm.trans ?_
    refine (specEval_congr he _ (fun z _ ↦ hV (Set.mem_univ (Spec.map _ z)))).trans ?_
    have hcomp := specEval_comp (X.left.fromSpecStalk p.val.schemePoint) M.genericMap hV
    refine (specEval_specMap (CommRingCat.ofHom (localScalarMap K X p.val))
      (X.left.fromSpecStalk p.val.schemePoint ≫ M.genericMap) hV).trans ?_
    have hm : p.val.schemePoint ∈ M.genericMap ⁻¹ᵁ V := generic_mem C h
    erw [hcomp, specEval_fromSpecStalk hm hV, Category.assoc]
  unfold Point.eval
  rw [← norm_completionUnit]
  exact congrArg (fun b : CompletedResidue K X p.val ↦ ‖b‖)
    (congrArg (fun f : Γ(M.scheme, V) ⟶ .of (CompletedResidue K X p.val) ↦ f a) hE).symm

private lemma centre_eval_le_one {M : Model K X hK L} {p : NonArchPoint K X} (C : Centre M p)
    {V : M.scheme.Opens} (h : centrePoint C ∈ V) (a : Γ(M.scheme, V)) :
    p.val.eval K X (M.genericMap.app V a) (generic_mem C h) ≤ 1 := by
  rw [centre_eval C h]
  exact (centreScalar C h a).property

private lemma isUnit_specEval {R : CommRingCat.{0}} [IsLocalRing R] {Y : Scheme.{0}}
    (f : Spec R ⟶ Y) {V : Y.Opens} (h : ⊤ ≤ f ⁻¹ᵁ V) (a : Γ(Y, V)) :
    IsUnit (specEval f h a) ↔ f (IsLocalRing.closedPoint R) ∈ Y.basicOpen a := by
  let b := f.appLE V ⊤ h a
  have hb : (Spec R).basicOpen b = f ⁻¹ᵁ Y.basicOpen a := by
    simp only [b, Scheme.basicOpen_appLE, top_inf_eq]
  have hb' := basicOpen_eq_of_affine ((Scheme.ΓSpecIso R).hom b)
  simp only [Iso.hom_inv_id_apply] at hb'
  change IsUnit ((Scheme.ΓSpecIso R).hom b) ↔ (IsLocalRing.closedPoint R) ∈ f ⁻¹ᵁ Y.basicOpen a
  rw [← hb, hb']
  change IsUnit _ ↔ _ ∉ IsLocalRing.maximalIdeal R
  simp [IsLocalRing.mem_maximalIdeal]

private lemma centre_eval_eq_one {M : Model K X hK L} {p : NonArchPoint K X} (C : Centre M p)
    {V : M.scheme.Opens} (h : centrePoint C ∈ V) (a : Γ(M.scheme, V)) :
    p.val.eval K X (M.genericMap.app V a) (generic_mem C h) = 1 ↔
      centrePoint C ∈ M.scheme.basicOpen a := by
  let : IsLocalRing (residueIntegers K X p) := localIntegerRing (completedUltrametric K X p)
  exact (Iff.of_eq (congrArg (· = 1) (centre_eval C h a))).trans
    ((isUnit_integerRing (centreScalar C h a)).symm.trans
      (isUnit_specEval (R := .of (residueIntegers K X p)) C.map
        (fun z _ ↦ centre_contains C h z) a))

private def GeneratesOn {Y : Scheme.{0}} {N : Y.Modules} {V : Y.Opens}
    (e : N.val.obj (op V)) : Prop :=
  ∀ (W : Y.Opens) (h : W ≤ V) (s : N.val.obj (op W)),
    ∃ a : Γ(Y, W), s = a • (N.presheaf.map (homOfLE h).op e : Γ(N, W))

private lemma generator_of_restriction {Y Z : Scheme.{0}} (f : Z ⟶ Y) [IsOpenImmersion f]
    {N : Y.Modules}
    (e : MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.structureModule Z ≅ N.restrict f) :
    ∃ s : N.val.obj (op (f ''ᵁ (⊤ : Z.Opens))), GeneratesOn s := by
  let s : (N.restrict f).val.obj (op (⊤ : Z.Opens)) :=
    e.hom.app ⊤ (1 : Γ(Z, ⊤))
  refine ⟨s, ?_⟩
  intro W hW t
  have he : f ''ᵁ (f ⁻¹ᵁ W) = W := by
    rw [f.image_preimage_eq_opensRange_inf, inf_eq_right]
    simpa only [f.image_top_eq_opensRange] using hW
  generalize f ⁻¹ᵁ W = A at he
  subst W
  let a : Γ(Z, A) := e.inv.app A t
  have he' : e.hom.app A a = t := by
    exact congrArg (fun φ : N.restrict f ⟶ N.restrict f ↦ φ.app A t) e.inv_hom_id
  have hm : e.hom.app A (1 : Γ(Z, A)) =
      N.presheaf.map (homOfLE hW).op s := by
    let r := homOfLE (le_top : A ≤ ⊤)
    have hn := e.hom.mapPresheaf.naturality_apply r.op (1 : Γ(Z, ⊤))
    change e.hom.app A (Z.presheaf.map r.op (1 : Γ(Z, ⊤))) = _ at hn
    erw [map_one] at hn
    exact hn
  refine ⟨(f.appIso A).inv a, ?_⟩
  erw [← he', ← hm]
  let u : Γ(N, f ''ᵁ A) := e.hom.app A (1 : Γ(Z, A))
  have hs := e.hom.app_smul a (1 : Γ(Z, A))
  have hs' : (e.hom.app A (a * 1) : Γ(N, f ''ᵁ A)) = (f.appIso A).inv a • u := hs
  simpa only [mul_one, u] using hs'

private lemma exists_local_generator {Y : Scheme.{0}} {N : Y.Modules}
    (hN : MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.IsLineBundle N) (y : Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (e : N.val.obj (op V)), GeneratesOn e := by
  obtain ⟨V, hy, ⟨e⟩⟩ := hN y
  have he : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V := by simp
  obtain ⟨s, hs⟩ := generator_of_restriction V.ι
    (e.symm ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app N).symm)
  have transport (W : Y.Opens) (hW : W = V) (t : N.val.obj (op W)) (ht : GeneratesOn t) :
      ∃ t : N.val.obj (op V), GeneratesOn t := by
    subst W
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := transport _ he s hs
  exact ⟨V, hy, t, ht⟩

private lemma evaluate_restrict {U V : X.left.Opens} (h : V ≤ U)
    (s : L.val.obj (op U)) (p : Point K X) (hp : p.schemePoint ∈ V) :
    evaluateSection K X L (L.presheaf.map (homOfLE h).op s) p hp =
      evaluateSection K X L s p (h hp) := by
  unfold evaluateSection
  erw [TopCat.Presheaf.germ_res_apply]

private def genericLineIso (M : Model K X hK L) [IsOpenImmersion M.genericMap] :
    M.line.restrict M.genericMap ≅ L :=
  (Scheme.Modules.restrictFunctorIsoPullback M.genericMap).app M.line ≪≫ M.genericLine

private lemma genericLineIso_app (M : Model K X hK L) [IsOpenImmersion M.genericMap]
    {V : M.scheme.Opens} (s : M.line.val.obj (op V)) :
    pullbackModelSection M s = (genericLineIso M).hom.app (M.genericMap ⁻¹ᵁ V)
      (M.line.val.presheaf.map (homOfLE (M.genericMap.image_preimage_le V)).op s) := by
  let g := M.genericMap
  have h := (Scheme.Modules.restrictAdjunction g).unit_leftAdjointUniq_hom_app
    (Scheme.Modules.pullbackPushforwardAdjunction g) M.line
  have hh := congrArg (fun φ ↦ φ.app V s) h
  refine congrArg (M.genericLine.hom.app (g ⁻¹ᵁ V)) hh.symm

private lemma pullback_restrict (M : Model K X hK L)
    {U V : M.scheme.Opens} (h : V ≤ U) (s : M.line.val.obj (op U)) :
    pullbackModelSection M (M.line.presheaf.map (homOfLE h).op s) =
      L.presheaf.map (homOfLE (M.genericMap.preimage_mono h)).op
        (pullbackModelSection M s) := by
  let g := M.genericMap
  let φ := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M.line ≫
    (Scheme.Modules.pushforward g).map M.genericLine.hom
  exact φ.mapPresheaf.naturality_apply (homOfLE h).op s

private lemma pullback_smul (M : Model K X hK L) {V : M.scheme.Opens}
    (a : Γ(M.scheme, V)) (s : M.line.val.obj (op V)) :
    pullbackModelSection M (a • s) = M.genericMap.app V a • pullbackModelSection M s := by
  let g := M.genericMap
  let φ := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M.line ≫
    (Scheme.Modules.pushforward g).map M.genericLine.hom
  exact φ.app_smul a s

private lemma norm_generator {M : Model K X hK L}
    (F : Frames M) {V : M.scheme.Opens} (e : M.line.val.obj (op V)) (he : GeneratesOn e)
    (p : NonArchPoint K X) (hp : centrePoint (F.centre p) ∈ V) :
    (modelNorm M F p).norm
      (evaluateSection K X L (pullbackModelSection M e) p.val (generic_mem (F.centre p) hp)) =
      1 := by
  let C := F.centre p
  let B := F.frame p
  let W := V ⊓ B.openSet
  let x := centrePoint C
  have hx : x ∈ W := ⟨hp, B.centre_mem _⟩
  have hWB : W ≤ B.openSet := inf_le_right
  have hWV : W ≤ V := inf_le_left
  let t : M.line.val.obj (op W) := M.line.presheaf.map (homOfLE hWB).op B.localSection
  obtain ⟨a, ha⟩ := he W hWV t
  have hstalk : B.stalkBasis x hx.2 () =
      M.scheme.presheaf.germ W x hx a •
        TopCat.Presheaf.germ M.line.val.presheaf V x hp e := by
    rw [B.stalkGenerator]
    have h := congrArg (fun b : M.line.val.obj (op W) ↦
      TopCat.Presheaf.germ M.line.val.presheaf W x hx b) ha
    change TopCat.Presheaf.germ M.line.val.presheaf W x hx
      (M.line.val.presheaf.map (homOfLE hWB).op B.localSection) =
        TopCat.Presheaf.germ M.line.val.presheaf W x hx
          (a • (M.line.presheaf.map (homOfLE hWV).op e : Γ(M.line, W))) at h
    erw [TopCat.Presheaf.germ_res_apply,
      PresheafOfModules.germ_smul (R := M.scheme.presheaf),
      TopCat.Presheaf.germ_res_apply] at h
    exact h
  -- The coefficient of a basis vector in the stalk is a unit.
  have haunit : IsUnit (M.scheme.presheaf.germ W x hx a) := by
    have h := congrArg (fun b ↦ (B.stalkBasis x hx.2).repr b ()) hstalk
    refine IsUnit.of_mul_eq_one ((B.stalkBasis x hx.2).repr
      (TopCat.Presheaf.germ M.line.val.presheaf V x hp e) ()) ?_
    simpa [Finsupp.smul_apply, smul_eq_mul] using h.symm
  have haNorm := (centre_eval_eq_one C hx a).2
    ((M.scheme.mem_basicOpen a x hx).2 haunit)
  have hw := generic_mem C hx
  have hgen :
      evaluateSection K X L (pullbackModelSection M B.localSection) p.val B.point_mem =
        completionUnit K X p.val (X.left.evaluation _ p.val.schemePoint hw
          (M.genericMap.app W a)) •
          evaluateSection K X L (pullbackModelSection M e) p.val (generic_mem C hp) := by
    have h := congrArg (fun b : M.line.val.obj (op W) ↦
      evaluateSection K X L (pullbackModelSection M b) p.val hw) ha
    change evaluateSection K X L
      (pullbackModelSection M (M.line.presheaf.map (homOfLE hWB).op B.localSection)) p.val hw =
      evaluateSection K X L (pullbackModelSection M
        (a • (M.line.presheaf.map (homOfLE hWV).op e : Γ(M.line, W)))) p.val hw at h
    erw [pullback_restrict M hWB, evaluate_restrict, pullback_smul,
      evaluateSection_smul, pullback_restrict M hWV, evaluate_restrict] at h
    exact h
  have hn := congrArg (modelNorm M F p).norm hgen
  rw [(modelNorm M F p).homogeneous, norm_completionUnit] at hn
  rw [show (modelNorm M F p).norm _ = 1 from frameNorm_generator M B] at hn
  simpa only [show p.val.absoluteValue _ = 1 from haNorm, one_mul] using hn.symm

private lemma generic_coefficient {M : Model K X hK L} [IsOpenImmersion M.genericMap]
    {V : M.scheme.Opens} (e : M.line.val.obj (op V)) (he : GeneratesOn e)
    {W : X.left.Opens} (hW : W ≤ M.genericMap ⁻¹ᵁ V) (s : L.val.obj (op W)) :
    ∃ a : Γ(X.left, W), s =
      a • (L.presheaf.map (homOfLE hW).op (pullbackModelSection M e) : Γ(L, W)) := by
  let g := M.genericMap
  let φ := genericLineIso M
  let t : M.line.val.obj (op (g ''ᵁ W)) := φ.inv.app W s
  obtain ⟨b, hb⟩ := he (g ''ᵁ W) ((g.image_mono hW).trans (g.image_preimage_le V)) t
  refine ⟨(g.appIso W).hom b, ?_⟩
  have h := congrArg (φ.hom.app W) hb
  have ht : φ.hom.app W t = s := by
    exact congrArg (fun ψ : L ⟶ L ↦ ψ.app W s) φ.inv_hom_id
  have hn := φ.hom.mapPresheaf.naturality_apply (homOfLE hW).op
    (M.line.val.presheaf.map (homOfLE (g.image_preimage_le V)).op e)
  let r := homOfLE (g.image_mono hW)
  let r' := homOfLE (g.image_preimage_le V)
  have hres :
      M.line.presheaf.map r.op (M.line.presheaf.map r'.op e) =
        M.line.presheaf.map (homOfLE ((g.image_mono hW).trans (g.image_preimage_le V))).op e := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  change φ.hom.app W (M.line.presheaf.map r.op (M.line.presheaf.map r'.op e)) =
    L.presheaf.map (homOfLE hW).op (φ.hom.app _ _) at hn
  erw [hres] at hn
  erw [← genericLineIso_app M e] at hn
  have hbs : (g.appIso W).inv ((g.appIso W).hom b) = b :=
    (g.appIso W).hom_inv_id_apply b
  erw [ht] at h
  refine h.trans ?_
  have hsmul := φ.hom.app_smul ((g.appIso W).hom b)
    (M.line.val.presheaf.map (homOfLE ((g.image_mono hW).trans (g.image_preimage_le V))).op e)
  change φ.hom.app W ((g.appIso W).inv ((g.appIso W).hom b) •
    (_ : Γ(M.line, g ''ᵁ W))) =
    (g.appIso W).hom b • φ.hom.app W _ at hsmul
  erw [hbs] at hsmul
  exact hsmul.trans (congrArg (fun b' : Γ(L, W) ↦ (g.appIso W).hom b • b') hn)

private lemma continuousOn_frame {M : Model K X hK L} [IsOpenImmersion M.genericMap]
    (F : Frames M) {V : M.scheme.Opens} (e : M.line.val.obj (op V)) (he : GeneratesOn e)
    {U : X.left.Opens} (s : L.val.obj (op U)) :
    ContinuousOn (fun p : {p : NonArchPoint K X // p.val.schemePoint ∈ U} ↦
      (modelNorm M F p.val).norm (evaluateSection K X L s p.val.val p.property))
      {p | centrePoint (F.centre p.val) ∈ V} := by
  let A := {p : NonArchPoint K X // p.val.schemePoint ∈ U}
  let S : Set A := {p | centrePoint (F.centre p.val) ∈ V}
  let W := U ⊓ M.genericMap ⁻¹ᵁ V
  have hWU : W ≤ U := inf_le_left
  have hWV : W ≤ M.genericMap ⁻¹ᵁ V := inf_le_right
  let t : L.val.obj (op W) := L.presheaf.map (homOfLE hWU).op s
  obtain ⟨a, ha⟩ := generic_coefficient e he hWV t
  let q : S → NonArchPoint K X := fun p ↦ p.val.val
  have hW (p : S) : (q p).val.schemePoint ∈ W :=
    ⟨p.val.property, generic_mem (F.centre (q p)) p.property⟩
  have hc := continuous_regularEval q (continuous_subtype_val.comp continuous_subtype_val) a hW
  rw [continuousOn_iff_continuous_domRestrict]
  refine hc.congr ?_
  intro p
  change (q p).val.eval K X a (hW p) = (modelNorm M F (q p)).norm
    (evaluateSection K X L s (q p).val p.val.property)
  have h := congrArg (fun b : L.val.obj (op W) ↦ evaluateSection K X L b (q p).val (hW p)) ha
  rw [evaluateSection_smul] at h
  unfold t at h
  erw [evaluate_restrict hWU, evaluate_restrict hWV] at h
  erw [h, (modelNorm M F (q p)).homogeneous, norm_completionUnit,
    norm_generator F e he (q p) p.property, mul_one]
  rfl

section ProjectiveCharts

open HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R] {n : ℕ}

local notation "Grading" => MvPolynomial.homogeneousSubmodule (Fin n) R
local notation "Coord" => (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)
local notation "Chart" => Proj.basicOpen Grading

private lemma exists_coordinate (y : Proj Grading) : ∃ j, y ∈ Chart (Coord j) := by
  have ht : (⨆ j, Chart (Coord j)) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
    intro d hd f hf
    change f ∈ MvPolynomial.idealOfVars (Fin n) R
    rw [← pow_one (MvPolynomial.idealOfVars (Fin n) R), MvPolynomial.mem_pow_idealOfVars_iff]
    intro a ha
    have ha' := (MvPolynomial.mem_homogeneousSubmodule d f).mp hf
      (MvPolynomial.mem_support_iff.mp ha)
    rw [Finsupp.degree_eq_weight_one]
    change 1 ≤ Finsupp.weight (1 : Fin n → ℕ) a
    rw [ha']
    exact hd
  exact Opens.mem_iSup.mp (ht.symm ▸ (show y ∈ (⊤ : (Proj Grading).Opens) from trivial))

private def ratio {d : ℕ} {f : MvPolynomial (Fin n) R} (hf : f ∈ Grading d)
    (j : Fin n) : Γ(Proj Grading, Chart (Coord j)) :=
  Proj.awayToSection Grading (Coord j)
    (Away.mk Grading (MvPolynomial.isHomogeneous_X R j) d f (by simpa using hf))

private lemma ratio_germ_val {d : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ Grading d) (j : Fin n) (y : Proj Grading) (hy : y ∈ Chart (Coord j)) :
    ((Proj.stalkIso' Grading y)
      ((Proj Grading).presheaf.germ _ y hy (ratio hf j))).val =
      Localization.mk f ⟨Coord j ^ d,
        Submonoid.powers_le.mpr (hy : Coord j ∈ y.asHomogeneousIdeal.toIdeal.primeCompl)
          ⟨d, rfl⟩⟩ := by
  have h := ProjectiveSpectrum.Proj.awayToSection_germ Grading (Coord j) y hy
  have hh := congrArg (fun g ↦ g (Away.mk Grading (MvPolynomial.isHomogeneous_X R j)
    d f (by simpa using hf))) h
  change (Proj Grading).presheaf.germ _ y hy (ratio hf j) = _ at hh
  rw [hh]
  rw [CommRingCat.comp_apply]
  let hp : Submonoid.powers (Coord j) ≤ y.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr (hy : Coord j ∈ y.asHomogeneousIdeal.toIdeal.primeCompl)
  change ((Proj.stalkIso' Grading y) ((Proj.stalkIso' Grading y).symm
    (HomogeneousLocalization.mapId Grading hp
      (Away.mk Grading (MvPolynomial.isHomogeneous_X R j) d f _)))).val = _
  rw [RingEquiv.apply_symm_apply]
  rfl

private lemma ratio_basicOpen {d : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ Grading d) (j : Fin n) (y : Proj Grading) (hy : y ∈ Chart (Coord j)) :
    y ∈ (Proj Grading).basicOpen (ratio hf j) ↔ y ∈ Chart f := by
  rw [(Proj Grading).mem_basicOpen _ _ hy,
    ← isUnit_map_iff (Proj.stalkIso' Grading y),
    ← HomogeneousLocalization.isUnit_iff_isUnit_val]
  erw [ratio_germ_val hf j y hy, Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

private lemma ratio_transition {d : ℕ} {f : MvPolynomial (Fin n) R} (hf : f ∈ Grading d)
    (j l : Fin n) (y : Proj Grading) (hj : y ∈ Chart (Coord j)) (hl : y ∈ Chart (Coord l)) :
    (Proj Grading).presheaf.germ _ y hj (ratio hf j) =
      (Proj Grading).presheaf.germ _ y hl (ratio hf l) *
        ((Proj Grading).presheaf.germ _ y hj (ratio (MvPolynomial.isHomogeneous_X R l) j)) ^ d := by
  apply (Proj.stalkIso' Grading y).injective
  rw [HomogeneousLocalization.ext_iff_val]
  simp only [map_mul, map_pow, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_pow, ratio_germ_val, Localization.mk_pow, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists, Submonoid.coe_mul, SubmonoidClass.coe_pow]
  exact ⟨1, by simp; ring⟩

private lemma ratio_self (j : Fin n) (y : Proj Grading) (hy : y ∈ Chart (Coord j)) :
    (Proj Grading).presheaf.germ _ y hy (ratio (MvPolynomial.isHomogeneous_X R j) j) = 1 := by
  apply (Proj.stalkIso' Grading y).injective
  rw [HomogeneousLocalization.ext_iff_val, map_one, HomogeneousLocalization.val_one,
    ratio_germ_val]
  exact (show Localization.mk _ _ = _ from by
    simpa only [pow_one] using
      (Localization.mk_self_mk (Coord j) (hy : Coord j ∈ y.asHomogeneousIdeal.toIdeal.primeCompl)))

private lemma regularEval_stalk {Y : Scheme.{0}} (g : X.left ⟶ Y) (p : Point K X)
    {V : Y.Opens} (a : Γ(Y, V)) (hp : g p.schemePoint ∈ V) :
    p.eval K X (g.app V a) hp =
      p.absoluteValue (X.left.residue p.schemePoint
        (g.stalkMap p.schemePoint (Y.presheaf.germ V _ hp a))) := by
  unfold Point.eval Scheme.evaluation
  rw [CommRingCat.comp_apply, Scheme.Hom.germ_stalkMap_apply]

variable {M : Model K X hK L} (F : Frames M)
  (i : M.scheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) R))

private def ratioValue (p : NonArchPoint K X) {d : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ Grading d) (j : Fin n) (hj : i (M.genericMap p.val.schemePoint) ∈ Chart (Coord j)) :
    ℝ :=
  p.val.eval K X ((M.genericMap ≫ i).app _ (ratio hf j)) hj

private lemma ratioValue_nonneg (p : NonArchPoint K X) {d : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ Grading d) (j : Fin n) (hj : i (M.genericMap p.val.schemePoint) ∈ Chart (Coord j)) :
    0 ≤ ratioValue i p hf j hj :=
  p.val.absoluteValue.nonneg _

private lemma ratioValue_transition (p : NonArchPoint K X) {d : ℕ}
    {f : MvPolynomial (Fin n) R} (hf : f ∈ Grading d) (j l : Fin n)
    (hj : i (M.genericMap p.val.schemePoint) ∈ Chart (Coord j))
    (hl : i (M.genericMap p.val.schemePoint) ∈ Chart (Coord l)) :
    ratioValue i p hf j hj = ratioValue i p hf l hl *
      ratioValue i p (MvPolynomial.isHomogeneous_X R l) j hj ^ d := by
  simp only [ratioValue, regularEval_stalk]
  rw [ratio_transition hf j l ((M.genericMap ≫ i) p.val.schemePoint) hj hl]
  simp [map_mul, map_pow]

private lemma ratioValue_self (p : NonArchPoint K X) (j : Fin n)
    (hj : i (M.genericMap p.val.schemePoint) ∈ Chart (Coord j)) :
    ratioValue i p (MvPolynomial.isHomogeneous_X R j) j hj = 1 := by
  simp only [ratioValue, regularEval_stalk, ratio_self, map_one]

private lemma ratioValue_pos (p : NonArchPoint K X) (j l : Fin n)
    (hj : i (M.genericMap p.val.schemePoint) ∈ Chart (Coord j))
    (hl : i (M.genericMap p.val.schemePoint) ∈ Chart (Coord l)) :
    0 < ratioValue i p (MvPolynomial.isHomogeneous_X R l) j hj := by
  have h := ratioValue_transition i p (MvPolynomial.isHomogeneous_X R j) j l hj hl
  rw [ratioValue_self, pow_one] at h
  exact lt_of_le_of_ne (ratioValue_nonneg i p _ _ hj) (by
    intro hz
    rw [← hz, mul_zero] at h
    exact one_ne_zero h)

private lemma centre_chart_iff (p : NonArchPoint K X) {d : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ Grading d) (j : Fin n)
    (hj : i (M.genericMap p.val.schemePoint) ∈ Chart (Coord j)) :
    i (centrePoint (F.centre p)) ∈ Chart f ↔
      ∀ k, ratioValue i p (MvPolynomial.isHomogeneous_X R k) j hj ^ d ≤
        ratioValue i p hf j hj := by
  -- A chart through the centre gives a denominator with all coordinate ratios bounded by one.
  obtain ⟨l, hl⟩ := exists_coordinate (i (centrePoint (F.centre p)))
  have hl' := generic_mem (F.centre p) (V := i ⁻¹ᵁ Chart (Coord l)) hl
  have hu : ratioValue i p hf l hl' ≤ 1 := centre_eval_le_one (F.centre p) hl (i.app _ (ratio hf l))
  have he : ratioValue i p hf l hl' = 1 ↔ i (centrePoint (F.centre p)) ∈ Chart f := by
    rw [show ratioValue i p hf l hl' = p.val.eval K X
      (M.genericMap.app _ (i.app _ (ratio hf l))) hl' from rfl,
      centre_eval_eq_one (F.centre p) hl, ← Scheme.preimage_basicOpen]
    exact ratio_basicOpen hf l _ hl
  have hn := pow_pos (ratioValue_pos i p j l hj hl') d
  simp only [ratioValue_transition i p hf j l hj hl']
  constructor
  · intro h k
    have hk : ratioValue i p (MvPolynomial.isHomogeneous_X R k) l hl' ≤ 1 :=
      centre_eval_le_one (F.centre p) hl (i.app _ (ratio (MvPolynomial.isHomogeneous_X R k) l))
    rw [ratioValue_transition i p (MvPolynomial.isHomogeneous_X R k) j l hj hl',
      pow_one, mul_pow, he.mpr h, one_mul]
    exact mul_le_of_le_one_left hn.le
      (pow_le_one₀ (ratioValue_nonneg i p _ _ hl') hk)
  · intro h
    apply he.mp
    apply le_antisymm hu
    apply (le_mul_iff_one_le_left hn).mp
    exact h l

private lemma isClosed_centreChart {d : ℕ} {f : MvPolynomial (Fin n) R}
    (hf : f ∈ Grading d) :
    IsClosed {p : NonArchPoint K X | i (centrePoint (F.centre p)) ∈ Chart f} := by
  let S : Set (NonArchPoint K X) := {p | i (centrePoint (F.centre p)) ∈ Chart f}
  let U (j : Fin n) := {p : NonArchPoint K X | i (M.genericMap p.val.schemePoint) ∈ Chart (Coord j)}
  have hU (j) : IsOpen (U j) := isOpen_regularDomain ((M.genericMap ≫ i) ⁻¹ᵁ Chart (Coord j))
  have hc (j : Fin n) : IsClosed ((Subtype.val : U j → _) ⁻¹' S) := by
    have he : (Subtype.val : U j → _) ⁻¹' S = ⋂ k,
        {p : U j | ratioValue i p.val (MvPolynomial.isHomogeneous_X R k) j p.property ^ d ≤
          ratioValue i p.val hf j p.property} := by
      ext p
      rw [Set.mem_iInter]
      exact centre_chart_iff F i p.val hf j p.property
    rw [he]
    refine isClosed_iInter fun k ↦ isClosed_le (?_ : Continuous (fun p : U j ↦
      ratioValue i p.val (MvPolynomial.isHomogeneous_X R k) j p.property ^ d)) ?_
    · exact (continuous_regularEval Subtype.val continuous_subtype_val
        ((M.genericMap ≫ i).app _ (ratio (MvPolynomial.isHomogeneous_X R k) j))
          Subtype.property).pow d
    · exact continuous_regularEval Subtype.val continuous_subtype_val
        ((M.genericMap ≫ i).app _ (ratio hf j)) Subtype.property
  rw [← isOpen_compl_iff]
  change IsOpen Sᶜ
  have he : Sᶜ = ⋃ j, (Subtype.val : U j → _) '' (((Subtype.val : U j → _) ⁻¹' S)ᶜ) := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
    constructor
    · intro hp
      obtain ⟨j, hj⟩ := exists_coordinate (i (M.genericMap p.val.schemePoint))
      exact ⟨j, ⟨p, hj⟩, hp, rfl⟩
    · rintro ⟨j, q, hq, rfl⟩
      exact hq
  rw [he]
  exact isOpen_iUnion fun j ↦ (hU j).isOpenEmbedding_subtypeVal.isOpenMap _ (hc j).isOpen_compl

private lemma exists_homogeneous_chart [IsClosedImmersion i] (y : M.scheme)
    (V : M.scheme.Opens) (hy : y ∈ V) :
    ∃ (d : ℕ) (f : MvPolynomial (Fin n) R), f ∈ Grading d ∧
      i y ∈ Chart f ∧ i ⁻¹ᵁ Chart f ≤ V := by
  obtain ⟨O, hO, hV⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.2
  have hm : i y ∈ O := by
    change y ∈ i ⁻¹' O
    rw [hV]
    exact hy
  obtain ⟨_, ⟨W, ⟨f, rfl⟩, rfl⟩, hf, hle⟩ :=
    (Proj.isBasis_basicOpen Grading).exists_subset_of_mem_open hm hO
  have hh := Proj.basicOpen_eq_iSup_proj Grading f
  obtain ⟨d, hd⟩ := Opens.mem_iSup.mp (hh ▸ hf)
  refine ⟨d, GradedRing.proj Grading d f, SetLike.coe_mem _, hd, ?_⟩
  intro x hx
  change x ∈ V.carrier
  rw [← hV]
  exact hle (show i x ∈ Chart f from hh.symm ▸ Opens.mem_iSup.mpr ⟨d, hx⟩)

private lemma continuous_from_projective {M : Model K X hK L} [IsOpenImmersion M.genericMap]
    (F : Frames M) (i : M.scheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) R))
    [IsClosedImmersion i] : IsContinuousModelNorm M F := by
  classical
  intro U s
  choose V hv e he using exists_local_generator M.isLine
  choose d f hf hm hle using fun y ↦ exists_homogeneous_chart i y (V y) (hv y)
  let T (y : M.scheme) : M.scheme.Opens := i ⁻¹ᵁ Chart (f y)
  have : CompactSpace M.scheme := QuasiCompact.compactSpace_of_compactSpace M.structureMap
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun y ↦ (T y : Set M.scheme))
    (fun y ↦ (T y).2) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hm y⟩)
  let A := {p : NonArchPoint K X // p.val.schemePoint ∈ U}
  let D (j : J) : Set A := {p | centrePoint (F.centre p.val) ∈ T j.val}
  have hD : (⋃ j, D j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hJ (Set.mem_univ (centrePoint (F.centre p.val))))
    obtain ⟨hjJ, hjT⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨⟨j, hjJ⟩, hjT⟩
  rw [← continuousOn_univ, ← hD]
  apply (locallyFinite_of_finite D).continuousOn_iUnion
  · intro j
    exact (isClosed_centreChart F i (hf j.val)).preimage continuous_subtype_val
  · intro j
    exact (continuousOn_frame F (e j.val) (he j.val) s).mono (fun p hp ↦ hle j.val hp)

end ProjectiveCharts

end Helpers

/-- The computed integral-frame norm is continuous on every local section. -/
public theorem continuousModelNorm
    (K : Type) [NormedField K] [CompleteSpace K]
    (hK : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (X : Over (Spec (.of K))) (L : X.left.Modules)
    (M : Model K X hK L) [IsIntegral M.scheme]
    (projective : MathlibExt.AlgebraicGeometry.RelativePolynomialProjectivity.IsProjective
      M.structureMap) (F : Frames M) : IsContinuousModelNorm M F := by
  have : IsOpenImmersion M.genericMap := genericMap_isOpenImmersion M
  obtain ⟨n, i, hi, _⟩ := projective
  exact continuous_from_projective F i

end WantedExt.AlgebraicGeometry.IntegralModelMetrics
