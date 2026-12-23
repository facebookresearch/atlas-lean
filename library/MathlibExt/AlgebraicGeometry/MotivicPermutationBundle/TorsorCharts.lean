/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundleModels
public import MathlibExt.AlgebraicGeometry.ProperDescent
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Affine charts of a finite constant torsor

Over a field `k`, the spectrum of the product ring `H → k` is the constant group scheme for a
finite group `H`. The projection of a smooth free quotient `P` by this group is finite étale.
On each affine base open the tensor square of the torsor algebra is the product indexed by `H`,
independently of the permutation action `r : H →* Equiv.Perm (Fin n)`.
-/

set_option autoImplicit false
noncomputable section

namespace MotivicPermutationDescent
open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open MathlibExt.AlgebraicGeometry.GroupTorsorGeometry

variable {k H : Type} [Field k] [Group H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H))

/-- The product of the constant group with the original total scheme. -/
public abbrev productSpace := constantScheme (k := k) (H := H) ⊗ P.total.scheme
/-- The group projection from the product of the group and the total space. -/
public abbrev fstP := fst (constantScheme (k := k) (H := H)) P.total.scheme
/-- The total-space projection from the product with the group. -/
public abbrev sndP := snd (constantScheme (k := k) (H := H)) P.total.scheme
/-- The scheme action on the given total-space presentation. -/
@[expose] public def act : productSpace P ⟶ P.total.scheme :=
  ((constantScheme (k := k) (H := H)) ◁ P.totalIso.hom) ≫ P.torsor.action.smul ≫ P.totalIso.inv

private theorem kernelPair : IsPullback (sndP P).left (act P).left P.projection.left
    P.projection.left := by
  let D := P.torsor
  let K := constantScheme (k := k) (H := H)
  let t := asIso (relation K D.action.smul D.projection D.invariant)
  have sq : IsPullback (snd K D.total).left D.action.smul.left D.projection.left D.projection.left
    :=
    IsPullback.of_iso_pullback ⟨(congrArg Over.Hom.left D.invariant).symm⟩ t
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  let p := (Over.forget _).mapIso P.totalIso.symm
  let e := (Over.forget _).mapIso (asIso (K ◁ P.totalIso.inv))
  apply sq.of_iso e p p (Iso.refl _)
  · exact (congrArg Over.Hom.left (whiskerLeft_snd K P.totalIso.inv)).symm
  · change D.action.smul.left ≫ P.totalIso.inv.left = (K ◁ P.totalIso.inv).left ≫ (act P).left
    rw [← Over.comp_left, ← Over.comp_left, act, ← Category.assoc, ←
      MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · change D.projection.left ≫ 𝟙 _ = P.totalIso.inv.left ≫ P.projection.left
    rw [Category.comp_id, FreeQuotient.projection, ← Over.comp_left, Iso.inv_hom_id_assoc]
  · change D.projection.left ≫ 𝟙 _ = P.totalIso.inv.left ≫ P.projection.left
    rw [Category.comp_id, FreeQuotient.projection, ← Over.comp_left, Iso.inv_hom_id_assoc]

/-- The original quotient projection is finite étale. -/
public theorem etale_finite : Etale P.projection.left ∧ IsFinite P.projection.left := by
  let p := P.projection.left
  let q := (sndP P).left
  let K := constantScheme (k := k) (H := H)
  have hs : Surjective p := inferInstanceAs
    (Surjective (P.totalIso.hom.left ≫ P.torsor.projection.left))
  have hf : Flat p := inferInstanceAs (Flat (P.totalIso.hom.left ≫ P.torsor.projection.left))
  have cover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) p :=
    ⟨⟨hs, hf⟩, inferInstanceAs (QuasiCompact P.projection.left)⟩
  have he : Etale p := MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
    (kernelPair P) cover (inferInstanceAs (Etale (pullback.snd K.hom P.total.scheme.hom)))
  have hp : IsProper p := MorphismProperty.of_isPullback_of_descendsAlong (P := @IsProper)
    (kernelPair P) cover (inferInstanceAs (IsProper (pullback.snd K.hom P.total.scheme.hom)))
  have hq : IsFinite q := inferInstanceAs (IsFinite (pullback.snd K.hom P.total.scheme.hom))
  have hlq : LocallyQuasiFinite p := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro b
    obtain ⟨x, rfl⟩ := hs.surj b
    have im := Scheme.image_preimage_eq_of_isPullback (kernelPair P) {x}
    rw [Set.image_singleton] at im
    exact im ▸ (q.finite_preimage_singleton x).image (act P).left.base
  exact ⟨he, IsFinite.of_isProper_of_locallyQuasiFinite p⟩

/-- The inverse image of a base open in the total space. -/
public abbrev V (U : P.base.scheme.left.Opens) := P.projection.left ⁻¹ᵁ U
/-- The inverse image of a base open in the torsor relation. -/
public abbrev W (U : P.base.scheme.left.Opens) := (sndP P).left ⁻¹ᵁ V P U

/-- The action preserves the inverse image of every base open. -/
public theorem stable (U : P.base.scheme.left.Opens) : (act P).left ⁻¹ᵁ V P U = W P U :=
  congrArg (fun m : (productSpace P).left ⟶ P.base.scheme.left ↦ m ⁻¹ᵁ U) (kernelPair P).w.symm

private theorem pairSections [IsFinite P.projection.left] (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) :
    IsPushout (P.projection.left.app U) (P.projection.left.app U) ((sndP P).left.app (V P U))
      ((act P).left.appLE (V P U) (W P U) (stable P U).ge) := by
  have hW : W P U = (sndP P).left ⁻¹ᵁ V P U ⊓ (act P).left ⁻¹ᵁ V P U := by
    rw [stable, inf_idem]
  have hv : IsAffineOpen (V P U) := hU.preimage P.projection.left
  have e := isIso_pushoutSection_of_isAffineOpen (kernelPair P) (US := U) (UT := V P U)
    (UX := V P U) le_rfl le_rfl hW hU hv hv
  simpa only [Scheme.Hom.appLE_eq_app] using (isIso_pushoutSection_iff ..).mp e

private theorem groupSections (U : P.base.scheme.left.Opens) (hv : IsAffineOpen (V P U)) :
    IsPushout (P.total.scheme.hom.appLE ⊤ (V P U) le_top)
      (constantScheme (k := k) (H := H)).hom.appTop
      ((sndP P).left.app (V P U)) ((fstP P).left.appLE ⊤ (W P U) le_top) := by
  have sq : IsPullback (sndP P).left (fstP P).left P.total.scheme.hom
      (constantScheme (k := k) (H := H)).hom :=
    (IsPullback.of_hasPullback _ _).flip
  have hW : W P U = (sndP P).left ⁻¹ᵁ V P U ⊓ (fstP P).left ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top, inf_top_eq]
  have hG : IsAffineOpen (⊤ : (constantScheme (k := k) (H := H)).left.Opens) :=
    isAffineOpen_top (Spec (.of (constantRing k H)))
  have e := isIso_pushoutSection_of_isAffineOpen sq (US := ⊤) (UT := ⊤) (UX := V P U)
    le_top le_top hW (isAffineOpen_top _) hG hv
  have ht {X Y : Scheme.{0}} (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app
  simpa only [ht, Scheme.Hom.appLE_eq_app] using (isIso_pushoutSection_iff ..).mp e

open scoped TensorProduct in
private theorem productPushout (R S : CommRingCat.{0}) (f : R ⟶ S) (I : Type) [Finite I] :
    IsPushout f (CommRingCat.ofHom (RingHom.pi fun _ : I ↦ RingHom.id R))
      (CommRingCat.ofHom (RingHom.pi fun _ : I ↦ RingHom.id S))
      (CommRingCat.ofHom (RingHom.pi (fun i : I ↦ f.hom.comp (Pi.evalRingHom
        (fun _ : I ↦ R) i)))) := by
  classical
  let finiteIndex := Fintype.ofFinite I
  let scalar : Algebra R S := f.hom.toAlgebra
  let e := (Algebra.TensorProduct.piScalarRight R S S I).toRingEquiv.toCommRingCatIso
  apply (CommRingCat.isPushout_tensorProduct R S (I → R)).of_iso (Iso.refl R) (Iso.refl S)
    (Iso.refl _) e
  · rfl
  · rfl
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    funext i
    exact (Algebra.TensorProduct.piScalarRight_tmul_apply R S S x 1 i).trans (one_smul _ _)
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    funext i
    exact (Algebra.TensorProduct.piScalarRight_tmul_apply R S S 1 x i).trans (mul_one _)

/-- The graph of a fixed group element over the total space. -/
@[expose] public def component (h : H) : P.total.scheme ⟶ productSpace P :=
  lift (Over.homMk P.total.scheme.hom ≫ constantPoint h) (𝟙 _)

private theorem component_snd (h : H) : (component P h).left ≫ (sndP P).left = 𝟙 _ :=
  congrArg Over.Hom.left (lift_snd _ _)

private theorem component_fst (h : H) : (component P h).left ≫ (fstP P).left =
    P.total.scheme.hom ≫ (constantPoint (k := k) h).left :=
  congrArg Over.Hom.left (lift_fst _ _)

/-- The component graph lands in the relation over the same base open. -/
public theorem component_open (h : H) (U : P.base.scheme.left.Opens) :
    V P U ≤ (component P h).left ⁻¹ᵁ W P U := by
  change V P U ≤ ((component P h).left ≫ (sndP P).left) ⁻¹ᵁ V P U
  rw [component_snd]
  exact le_rfl

/-- Restriction of a function on the relation to a constant group component. -/
public abbrev componentMap (h : H) (U : P.base.scheme.left.Opens) :=
  (component P h).left.appLE (W P U) (V P U) (component_open P h U)

/-- Equal scheme maps give the same restriction to fixed source and target opens. -/
public lemma appLE_ext {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) {U : Y.Opens} {V : X.Opens}
    {hf : V ≤ f ⁻¹ᵁ U} {hg : V ≤ g ⁻¹ᵁ U} : f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

/-- A function pulled back from the total space is unchanged on every component. -/
public theorem component_base (h : H) (U : P.base.scheme.left.Opens) :
    (sndP P).left.app (V P U) ≫ componentMap P h U = 𝟙 _ := by
  rw [Scheme.Hom.app_eq_appLE]
  refine (Scheme.Hom.appLE_comp_appLE (component P h).left (sndP P).left _ _ _ le_rfl
    (component_open P h U)).trans ?_
  exact (appLE_ext (component_snd P h) (hg := le_rfl)).trans (Scheme.Hom.appLE_eq_app
    (𝟙 P.total.scheme.left))

/-- Restriction of a group function to a component evaluates it at that group element. -/
public theorem component_group (h : H) (U : P.base.scheme.left.Opens) :
    (fstP P).left.appLE ⊤ (W P U) le_top ≫ componentMap P h U =
      (constantPoint (k := k) h).left.appTop ≫ P.total.scheme.hom.appLE ⊤ (V P U) le_top := by
  refine (Scheme.Hom.appLE_comp_appLE (component P h).left (fstP P).left _ _ _ le_top
    (component_open P h U)).trans ?_
  rw [show (constantPoint (k := k) h).left.appTop =
    (constantPoint (k := k) h).left.appLE ⊤ ⊤ le_top from ((constantPoint
      (k := k) h).left.appLE_eq_app).symm]
  refine (appLE_ext (component_fst P h) (hg := le_top)).trans ?_
  exact (Scheme.Hom.appLE_comp_appLE P.total.scheme.hom (constantPoint (k := k) h).left
    ⊤ ⊤ (V P U) le_top le_top).symm

/-- The simultaneous evaluations on the components of the relation. -/
public abbrev chartComponents (U : P.base.scheme.left.Opens) :=
  CommRingCat.ofHom (RingHom.pi fun h : H ↦ (componentMap P h U).hom)

/-- The scalar map from the field spectrum to a chart on the total space. -/
public abbrev chartScalars (U : P.base.scheme.left.Opens) := P.total.scheme.hom.appLE ⊤
    (V P U) le_top

private abbrev fieldComponents (U : P.base.scheme.left.Opens) :=
  CommRingCat.ofHom (RingHom.pi fun h : H ↦ ((constantPoint (k := k) h).left.appTop ≫ chartScalars
    P U).hom)

/-- The diagonal morphism into the product of copies of a ring. -/
public abbrev diag (S : CommRingCat.{0}) (I : Type) :=
  CommRingCat.ofHom (RingHom.pi fun _ : I ↦ RingHom.id S)

private theorem scalarSquare [Finite H] (U : P.base.scheme.left.Opens) :
    IsPushout (chartScalars P U) (constantScheme (k := k) (H := H)).hom.appTop
      (diag Γ(P.total.scheme.left, V P U) H) (fieldComponents P U) := by
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ chartScalars P U
  refine (productPushout _ _ f H).of_iso (Scheme.ΓSpecIso (.of k)).symm (Iso.refl _)
    (Scheme.ΓSpecIso (.of (constantRing k H))).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · exact Category.comp_id _
  · exact Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (constantCoefficients (k := k)
    (H := H)))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    funext h
    change f (x h) = chartScalars P U ((constantPoint (k := k) h).left.appTop
      ((Scheme.ΓSpecIso (.of (constantRing k H))).inv x))
    apply congrArg (chartScalars P U)
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Pi.evalRingHom (fun _ : H ↦ k) h))) x

/-- On affine charts the group components split the section ring as a product. -/
public theorem sectionComponents_iso [Finite H] (U : P.base.scheme.left.Opens)
    (hv : IsAffineOpen (V P U)) : IsIso (chartComponents P U) := by
  let a := groupSections P U hv
  let b := scalarSquare P U
  let e := a.isoPushout ≪≫ b.isoPushout.symm
  suffices he : e.hom = chartComponents P U by rw [← he]; infer_instance
  apply a.hom_ext
  · have eqn : (sndP P).left.app (V P U) ≫ e.hom = diag Γ(P.total.scheme.left, V P U) H := by
      rw [Iso.trans_hom, ← Category.assoc, a.inl_isoPushout_hom, Iso.symm_hom, b.inl_isoPushout_inv]
    rw [eqn]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    funext h
    exact (ConcreteCategory.congr_hom (component_base P h U) x).symm
  · have eqn : (fstP P).left.appLE ⊤ (W P U) le_top ≫ e.hom = fieldComponents P U := by
      rw [Iso.trans_hom, ← Category.assoc, a.inr_isoPushout_hom, Iso.symm_hom, b.inr_isoPushout_inv]
    rw [eqn]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    funext h
    exact (ConcreteCategory.congr_hom (component_group P h U) x).symm

/-- The family of translates of a function on the inverse image of a base open. -/
public abbrev translatedTuple (U : P.base.scheme.left.Opens) :=
  (act P).left.appLE (V P U) (W P U) (stable P U).ge ≫ chartComponents P U

/-- The torsor square on affine coordinate rings, split into its original group components. -/
public theorem galoisSquare [Finite H] [IsFinite P.projection.left] (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) : IsPushout (P.projection.left.app U) (P.projection.left.app U)
      (diag Γ(P.total.scheme.left, V P U) H) (translatedTuple P U) := by
  have he := sectionComponents_iso P U (hU.preimage P.projection.left)
  apply (pairSections P U hU).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (chartComponents P U)) (by simp) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    funext h
    exact ConcreteCategory.congr_hom (component_base P h U) x
  · exact (Category.id_comp _).symm

open scoped TensorProduct in
private theorem tensorCoordinates {A B : CommRingCat.{0}} (f : A ⟶ B) (I : Type)
    (s : B ⟶ CommRingCat.of (I → B)) (hp : IsPushout f f (diag B I) s) :
    let _scalar : Algebra A B := f.hom.toAlgebra
    ∃ e : B ⊗[A] B ≃ₗ[B] (I → B), ∀ a b i, e (a ⊗ₜ[A] b) i = a * s b i := by
  let scalar : Algebra A B := f.hom.toAlgebra
  let t := CommRingCat.isPushout_tensorProduct A B B
  let e := t.isoPushout ≪≫ hp.isoPushout.symm
  have hl : CommRingCat.ofHom (S := B ⊗[A] B) Algebra.TensorProduct.includeLeftRingHom ≫ e.hom =
      diag B I := by
    rw [Iso.trans_hom, ← Category.assoc, t.inl_isoPushout_hom, Iso.symm_hom]
    exact hp.inl_isoPushout_inv
  have hr : CommRingCat.ofHom (S := B ⊗[A] B) Algebra.TensorProduct.includeRight.toRingHom ≫
      e.hom = s := by
    rw [Iso.trans_hom, ← Category.assoc, t.inr_isoPushout_hom, Iso.symm_hom]
    exact hp.inr_isoPushout_inv
  let a : B ⊗[A] B ≃ₐ[B] (I → B) := { e.commRingCatIsoToRingEquiv with
    commutes' := fun b ↦ ConcreteCategory.congr_hom hl b }
  refine ⟨a.toLinearEquiv, fun x y i ↦ ?_⟩
  change e.hom (x ⊗ₜ[A] y) i = _
  have eqn : x ⊗ₜ[A] y = (x ⊗ₜ[A] (1 : B)) * ((1 : B) ⊗ₜ[A] y) := by simp
  rw [eqn, map_mul]
  exact congrArg₂ (· * ·) (congrFun (ConcreteCategory.congr_hom hl x) i)
    (congrFun (ConcreteCategory.congr_hom hr y) i)

open scoped TensorProduct in
/-- The normalized tensor-square decomposition on an affine base open. -/
public theorem affineTorsorChart [Finite H] [IsFinite P.projection.left]
    (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U) :
    let A := Γ(P.base.scheme.left, U)
    let B := Γ(P.total.scheme.left, V P U)
    let _scalar : Algebra A B := (P.projection.left.app U).hom.toAlgebra
    ∃ e : B ⊗[A] B ≃ₗ[B] (H → B), ∀ a b h, e (a ⊗ₜ[A] b) h = a * translatedTuple P U b h :=
  tensorCoordinates _ _ _ (galoisSquare P U hU)

open scoped MonObj

private abbrev constAt (T : Over (Spec (.of k))) (h : H) : T ⟶ constantScheme (k := k) (H := H) :=
  Over.homMk T.hom ≫ constantPoint h

private def constHom (T : Over (Spec (.of k))) : H →* (T ⟶ constantScheme (k := k) (H := H)) :=
  MonoidHom.mk' (constAt T) fun a b ↦ by
    change Over.homMk T.hom ≫ constantPoint (a * b) = _
    rw [← C.multiplication]
    exact MonObj.comp_mul _ _ _

/-- Translation on the total space by a constant group element. -/
public abbrev tr (h : H) := component P h ≫ act P

/-- Every group translation is over the quotient. -/
public theorem tr_over (h : H) : (tr P h).left ≫ P.projection.left = P.projection.left := by
  calc
    _ = (component P h).left ≫ (act P).left ≫ P.projection.left := Category.assoc _ _ _
    _ = (component P h).left ≫ (sndP P).left ≫ P.projection.left :=
      (component P h).left ≫= (kernelPair P).w.symm
    _ = _ := by rw [← Category.assoc, component_snd, Category.id_comp]

private theorem tr_eq (h : H) : tr P h =
    (constHom (k := k) P.total.scheme h • P.totalIso.hom) ≫ P.totalIso.inv := by
  unfold tr component act
  simp only [← Category.assoc, lift_whiskerLeft, Category.id_comp]
  rfl

private theorem tr_comp (h t : H) : tr P t ≫ tr P h = tr P (h * t) := by
  have hc : tr P t ≫ constHom (k := k) P.total.scheme h = constHom P.total.scheme h := by
    change tr P t ≫ Over.homMk P.total.scheme.hom ≫ constantPoint h = _
    rw [← Category.assoc]
    apply congrArg (· ≫ constantPoint h)
    apply Over.OverMorphism.ext
    exact Over.w (tr P t)
  rw [tr_eq P h, ← Category.assoc, ModObj.comp_smul, hc, tr_eq P t, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← mul_smul, ← map_mul, ← tr_eq]

private theorem tr_one : tr P 1 = 𝟙 _ := by
  rw [tr_eq, map_one, one_smul, Iso.hom_inv_id]

/-- Constant translations preserve the preimage of a quotient open. -/
public lemma trOpen (h : H) (U : P.base.scheme.left.Opens) :
    V P U ≤ (tr P h).left ⁻¹ᵁ V P U :=
  (component_open P h U).trans ((TopologicalSpace.Opens.map (component P h).left.base).map
    (homOfLE (stable P U).ge)).le

/-- Pullback of functions on an invariant open along translation. -/
public abbrev trApp (U : P.base.scheme.left.Opens) (h : H) :=
  (tr P h).left.appLE (V P U) (V P U) (trOpen P h U)

/-- Each entry of the tensor-square chart is pullback by the specified translation. -/
public theorem trApp_apply (U : P.base.scheme.left.Opens) (h : H)
    (x : Γ(P.total.scheme.left, V P U)) : translatedTuple P U x h = trApp P U h x :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (component P h).left (act P).left
    (V P U) (W P U) (V P U) (stable P U).ge (component_open P h U)) x

/-- Pullback of functions composes in the opposite order to the left action. -/
public theorem trApp_mul (U : P.base.scheme.left.Opens) (h t : H) :
    trApp P U h ≫ trApp P U t = trApp P U (h * t) :=
  (Scheme.Hom.appLE_comp_appLE (tr P t).left (tr P h).left _ _ _ (trOpen P h U)
    (trOpen P t U)).trans
    (appLE_ext (congrArg Over.Hom.left (tr_comp P h t)))

/-- Translation by the identity fixes each local function. -/
public theorem trApp_one (U : P.base.scheme.left.Opens) : trApp P U 1 = 𝟙 _ :=
  (appLE_ext (congrArg Over.Hom.left (tr_one P)) (hg := le_rfl)).trans
    (Scheme.Hom.appLE_eq_app (𝟙 P.total.scheme.left))

/-- Translation on a torsor chart as a linear map over the base ring. -/
@[expose] public def trLinear [Finite H] [IsFinite P.projection.left]
    (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) (h : H) :
    let _scalar : Algebra Γ(P.base.scheme.left, U) Γ(P.total.scheme.left, V P U) :=
      (P.projection.left.app U).hom.toAlgebra
    Γ(P.total.scheme.left, V P U) →ₗ[Γ(P.base.scheme.left, U)] Γ(P.total.scheme.left, V P U) := by
  let scalar := (P.projection.left.app U).hom.toAlgebra
  exact {
    toFun := trApp P U h
    map_add' := map_add (trApp P U h).hom
    map_smul' := fun b x ↦ by
      change trApp P U h (P.projection.left.app U b * x) = P.projection.left.app U b * _
      rw [map_mul]
      apply congrArg (· * _)
      exact (trApp_apply P U h _).symm.trans
        (congrFun (ConcreteCategory.congr_hom (galoisSquare P U hU).w b) h).symm }

/-- The ring map on each affine chart of the torsor is faithfully flat. -/
public theorem chartFaithful [IsFinite P.projection.left] (U : P.base.scheme.left.Opens)
    (hU : IsAffineOpen U) : (P.projection.left.app U).hom.FaithfullyFlat := by
  let p := P.projection.left
  have hp : Flat p := inferInstanceAs (Flat (P.totalIso.hom.left ≫ P.torsor.projection.left))
  have hs : Surjective p := inferInstanceAs (Surjective (P.totalIso.hom.left ≫
    P.torsor.projection.left))
  have hv := hU.preimage p
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  constructor
  · exact p.appLE_eq_app (U := U) ▸ p.flat_appLE hU hv le_rfl
  · change Function.Surjective (Spec.map (p.app U)).base
    intro y
    obtain ⟨x, hx⟩ := hs.surj (hU.fromSpec y)
    have hmem : x ∈ p ⁻¹ᵁ U := by
      change p x ∈ U
      rw [hx]
      exact hU.range_fromSpec.le (Set.mem_range_self y)
    have hpre : x ∈ Set.range hv.fromSpec := hv.range_fromSpec.symm ▸ hmem
    obtain ⟨z, rfl⟩ := hpre
    refine ⟨z, hU.fromSpec.isOpenEmbedding.injective ?_⟩
    have eqn := hU.SpecMap_appLE_fromSpec p hv le_rfl
    rw [p.appLE_eq_app] at eqn
    exact (congrArg (fun m : _ ⟶ P.base.scheme.left ↦ m z) eqn).trans hx

end MotivicPermutationDescent
