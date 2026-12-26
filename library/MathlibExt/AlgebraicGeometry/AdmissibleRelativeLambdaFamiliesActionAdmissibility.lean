/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FramedZeroHiggsRealization
public import MathlibExt.AlgebraicGeometry.CoarseHodgeScaling

import MathlibExt.AlgebraicGeometry.GenericSectionMaps

/-!
# Action admissibility

`WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted.actionAdmissibility`
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted


open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeFramedLambdaFamilies RelativeLambdaPullbackSystems RelativeDeRhamDifferential
open AdmissibleRelativeLambdaFamilies FramedLambdaFamilyFunctor
open ProjectiveLineSystems PolarizedHiggsStability BettiCharacteristicClasses
open RationalChernZeroHiggsBundles LambdaZeroHiggsComparison
open GeneralLinearFrameSchemes HodgeModuliSchemes FixedParameterLambdaModuli CoarseHodgeScaling

open HodgeModuliSchemes AlgebraicLambdaConnections RelativeLambdaReindexing
open RelativeDifferentialForms AlgebraicLineBundleFamilies SheafTensorSections
open LineBundleTaskContracts
open Opposite LambdaConnectionScaling

open scoped AlgebraicGeometry

section Helpers

private abbrev onSections {Y : Scheme.{0}} {E G : Y.Modules} (f : E ⟶ G)
    (U : Y.Opens) := (f.val.app (op U)).hom

private lemma pullSection_hom_ext {Y Y' : Scheme.{0}} (f : Y' ⟶ Y)
    (E : Y.Modules) {G : Y'.Modules}
    {g h : (Scheme.Modules.pullback f).obj E ⟶ G}
    (eq : ∀ U s, onSections g (f ⁻¹ᵁ U) (pullSection f E U s) =
      onSections h (f ⁻¹ᵁ U) (pullSection f E U s)) : g = h := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv E G).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  exact eq U s

private lemma pullSection_naturality {Y Y' : Scheme.{0}} (f : Y' ⟶ Y)
    {E G : Y.Modules} (k : E ⟶ G) (U : Y.Opens) (s : Γ(E, U)) :
    onSections ((Scheme.Modules.pullback f).map k) (f ⁻¹ᵁ U) (pullSection f E U s) =
      pullSection f G U (onSections k U s) :=
  congrArg (fun l ↦ onSections l U s)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality k).symm

private lemma pullSection_smul {Y Y' : Scheme.{0}} (f : Y' ⟶ Y)
    (E : Y.Modules) (U : Y.Opens) (a : Γ(Y, U)) (s : Γ(E, U)) :
    pullSection f E U (a • s) = (f.app U).hom a • pullSection f E U s :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E).val.app (op U)
    |>.hom.map_smul a s

private lemma pulled_lambdaOnOpen {Y Y' S S' : Scheme.{0}} {p : Y ⟶ S} {p' : Y' ⟶ S'}
    (q : RelativeSquare p p') (a : Γ(S, ⊤)) (U : Y.Opens) :
    (q.total.app U).hom (lambdaOnOpen p a U) =
      lambdaOnOpen p' (q.parameter a) (q.total ⁻¹ᵁ U) := by
  let W := q.total ⁻¹ᵁ U
  have h := congrArg (fun f : Y' ⟶ S ↦ f.appLE (⊤ : S.Opens) W le_top) q.commutes
  rw [← Scheme.Hom.appLE_comp_appLE q.total p ⊤ U W le_top le_rfl,
    ← Scheme.Hom.appLE_comp_appLE p' q.base ⊤ ⊤ W le_top le_top] at h
  have ht : q.base.appLE ⊤ ⊤ le_top = q.base.appTop := by
    simp only [Scheme.Hom.appLE, TopologicalSpace.Opens.map_top, homOfLE_refl, op_id,
      CategoryTheory.Functor.map_id, Scheme.Hom.appTop]
    exact Category.comp_id _
  rw [ht, ← Scheme.Hom.app_eq_appLE] at h
  exact congrArg (fun k ↦ k.hom a) h

private lemma operator_eq_on_pullback {Y Y' : Scheme.{0}} (f : Y' ⟶ Y)
    (E : Y.Modules) (G : Y'.Modules)
    (A B : ∀ U : Y'.Opens, Γ((Scheme.Modules.pullback f).obj E, U) →+ Γ(G, U))
    (resA : ∀ U V (h : V ≤ U) s,
      A V ((((Scheme.Modules.pullback f).obj E).val.map (homOfLE h).op).hom s) =
        (G.val.map (homOfLE h).op).hom (A U s))
    (resB : ∀ U V (h : V ≤ U) s,
      B V ((((Scheme.Modules.pullback f).obj E).val.map (homOfLE h).op).hom s) =
        (G.val.map (homOfLE h).op).hom (B U s))
    (linear : ∀ U (a : Γ(Y', U)) s,
      A U (a • s) - B U (a • s) = a • (A U s - B U s))
    (generators : ∀ U s, A (f ⁻¹ᵁ U) (pullSection f E U s) =
      B (f ⁻¹ᵁ U) (pullSection f E U s)) :
    ∀ U s, A U s = B U s := by
  let diff : (Scheme.Modules.pullback f).obj E ⟶ G :=
    { val :=
        { app := fun U ↦ ModuleCat.ofHom
            { toFun := fun s ↦ A U.unop s - B U.unop s
              map_add' := fun s t ↦ by simp only [map_add]; abel
              map_smul' := linear U.unop }
          naturality := by
            intro U V k
            ext s
            let h := leOfHom k.unop
            let m := (((Scheme.Modules.pullback f).obj E).val.map (homOfLE h).op).hom
            let n := (G.val.map (homOfLE h).op).hom
            change A V.unop (m s) - B V.unop (m s) = n (A U.unop s - B U.unop s)
            rw [map_sub]
            exact congrArg₂ (· - ·) (resA U.unop V.unop h s) (resB U.unop V.unop h s) } }
  have eq : diff = 0 := pullSection_hom_ext f E fun U s ↦ by
    change A (f ⁻¹ᵁ U) (pullSection f E U s) - B (f ⁻¹ᵁ U) (pullSection f E U s) = 0
    exact sub_eq_zero.mpr (generators U s)
  intro U s
  exact sub_eq_zero.mp (congrArg (fun k ↦ onSections k U s) eq)

private lemma onSections_comp {Y : Scheme.{0}} {E F G : Y.Modules} (f : E ⟶ F)
    (g : F ⟶ G) (U : Y.Opens) (s : Γ(E, U)) :
    onSections (f ≫ g) U s = onSections g U (onSections f U s) := rfl

private lemma onSections_id {Y : Scheme.{0}} (E : Y.Modules) (U : Y.Opens)
    (s : E.val.obj (op U)) : onSections (𝟙 E) U s = s := rfl

private lemma onSections_restriction {Y : Scheme.{0}} {E F : Y.Modules} (f : E ⟶ F)
    {U V : Y.Opens} (h : V ≤ U) (s : Γ(E, U)) :
    onSections f V ((E.val.map (homOfLE h).op).hom s) =
      (F.val.map (homOfLE h).op).hom (onSections f U s) :=
  PresheafOfModules.naturality_apply f.val (homOfLE h).op s

private lemma transport_operator {Y Y' : Scheme.{0}} (f : Y' ⟶ Y) {E : Y.Modules}
    {L L' M M' : Y'.Modules}
    (l : (Scheme.Modules.pullback f).obj E ≅ L) (b : L ≅ L') (c : M ≅ M')
    (A : ∀ U : Y'.Opens, (L.val.obj (op U)) →+ (M.val.obj (op U)))
    (B : ∀ U : Y'.Opens, (L'.val.obj (op U)) →+ (M'.val.obj (op U)))
    (resA : ∀ U V (h : V ≤ U) s,
      A V ((L.val.map (homOfLE h).op).hom s) = (M.val.map (homOfLE h).op).hom (A U s))
    (resB : ∀ U V (h : V ≤ U) s,
      B V ((L'.val.map (homOfLE h).op).hom s) = (M'.val.map (homOfLE h).op).hom (B U s))
    (linear : ∀ U (a : Γ(Y', U)) s,
      onSections c.hom U (A U (a • s)) - B U (a • onSections b.hom U s) =
        a • (onSections c.hom U (A U s) - B U (onSections b.hom U s)))
    (generators : ∀ U s, onSections c.hom (f ⁻¹ᵁ U)
      (A (f ⁻¹ᵁ U) (onSections l.hom (f ⁻¹ᵁ U) (pullSection f E U s))) =
      B (f ⁻¹ᵁ U) (onSections b.hom (f ⁻¹ᵁ U)
        (onSections l.hom (f ⁻¹ᵁ U) (pullSection f E U s)))) :
    ∀ U s, onSections c.hom U (A U s) = B U (onSections b.hom U s) := by
  let A' := fun U ↦ ((onSections c.hom U).toAddMonoidHom.comp (A U)).comp
    (onSections l.hom U).toAddMonoidHom
  let B' := fun U ↦ ((B U).comp (onSections b.hom U).toAddMonoidHom).comp
    (onSections l.hom U).toAddMonoidHom
  have e := operator_eq_on_pullback f E M' A' B' (by
    intro U V h s
    change onSections c.hom V (A V (onSections l.hom V _)) = _
    rw [onSections_restriction, resA U V h, onSections_restriction]
    rfl)
    (by
      intro U V h s
      change B V (onSections b.hom V (onSections l.hom V _)) = _
      rw [onSections_restriction, onSections_restriction, resB U V h]
      rfl)
    (by
      intro U a s
      change onSections c.hom U (A U (onSections l.hom U (a • s))) -
        B U (onSections b.hom U (onSections l.hom U (a • s))) = _
      rw [(onSections l.hom U).map_smul, (onSections b.hom U).map_smul, linear]
      rfl) generators
  intro U s
  have hs : onSections l.hom U (onSections l.inv U s) = s := by
    rw [← onSections_comp, Iso.inv_hom_id]
    rfl
  specialize e U (onSections l.inv U s)
  change onSections c.hom U (A U (onSections l.hom U (onSections l.inv U s))) =
    B U (onSections b.hom U (onSections l.hom U (onSections l.inv U s))) at e
  rwa [hs] at e

@[reassoc] private lemma tensorMap_comp_right {Y : Scheme.{0}} {E F G K : Y.Modules}
    (f : E ⟶ F) (g : F ⟶ G) :
    tensorMap (f ≫ g) (𝟙 K) = tensorMap f (𝟙 K) ≫ tensorMap g (𝟙 K) := by
  rw [← tensorMap_comp, Category.id_comp]

private lemma tensorPull_naturality {Y Y' : Scheme.{0}} (f : Y' ⟶ Y)
    (C : TensorPullbackComparison f) {E G K : Y.Modules} (a : E ⟶ G) :
    (Scheme.Modules.pullback f).map (tensorMap a (𝟙 K)) ≫ (C.iso G K).hom =
      (C.iso E K).hom ≫ tensorMap ((Scheme.Modules.pullback f).map a) (𝟙 _) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply tensor_hom_ext
  intro U s t
  change onSections (C.iso G K).hom (f ⁻¹ᵁ U)
      (onSections ((Scheme.Modules.pullback f).map (tensorMap a (𝟙 K))) (f ⁻¹ᵁ U)
        (pullSection f (moduleTensor Y E K) U (tensorSection Y E K U s t))) =
    onSections (tensorMap ((Scheme.Modules.pullback f).map a) (𝟙 _)) (f ⁻¹ᵁ U)
      (onSections (C.iso E K).hom (f ⁻¹ᵁ U)
        (pullSection f (moduleTensor Y E K) U (tensorSection Y E K U s t)))
  rw [pullSection_naturality, tensorMap_tensorSection]
  simp only [C.pure, tensorMap_tensorSection, pullSection_naturality]
  rfl

private lemma pullTensor_intertwine {Y Y' : Scheme.{0}} (f : Y' ⟶ Y)
    (C : TensorPullbackComparison f) {E G K : Y.Modules} {E' G' K' : Y'.Modules}
    (a : E ≅ G) (b : (Scheme.Modules.pullback f).obj E ≅ E')
    (c : (Scheme.Modules.pullback f).obj G ≅ G')
    (k : (Scheme.Modules.pullback f).obj K ≅ K') :
    (Scheme.Modules.pullback f).map (tensorMap a.hom (𝟙 K)) ≫
        (C.iso G K).hom ≫ tensorMap c.hom k.hom =
      (C.iso E K).hom ≫ tensorMap b.hom k.hom ≫
        tensorMap (b.symm ≪≫ (Scheme.Modules.pullback f).mapIso a ≪≫ c).hom (𝟙 K') := by
  rw [← Category.assoc, tensorPull_naturality]
  simp only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.hom_inv_id_assoc]

@[reassoc] private lemma tensorAssociator_natural {Y : Scheme.{0}}
    {E E' F F' G G' : Y.Modules} (e : E ⟶ E') (f : F ⟶ F') (g : G ⟶ G') :
    tensorMap (tensorMap e f) g ≫ (NativeTensorComparisons.tensorAssociator Y E' F' G').hom =
      (NativeTensorComparisons.tensorAssociator Y E F G).hom ≫ tensorMap e (tensorMap f g) := by
  open NativeTensorComparisons in
  let k := (sheafifyModules Y).map
    (((forgetModules Y).map e ⊗ₘ (forgetModules Y).map f) ⊗ₘ (forgetModules Y).map g)
  open NativeTensorComparisons in
  have left : tripleLeft Y E F G ≫ tensorMap (tensorMap e f) g =
      k ≫ tripleLeft Y E' F' G' := by
    dsimp only [k, tripleLeft]
    simp only [tensorMap_eq, ← Functor.map_comp]
    congr 1
    simp only [← tensorHom_id]
    let eta := (moduleAdjunction Y).unit
    let m := (forgetModules Y).map e ⊗ₘ (forgetModules Y).map f
    let h := (forgetModules Y).map g
    let m' := (forgetModules Y).map ((sheafifyModules Y).map m)
    calc
      _ = (eta.app _ ≫ m') ⊗ₘ (𝟙 _ ≫ h) :=
        tensorHom_comp_tensorHom (eta.app _) (𝟙 _) m' h
      _ = (m ≫ eta.app _) ⊗ₘ (h ≫ 𝟙 _) := by
        rw [Category.id_comp, Category.comp_id]
        exact congrArg (fun t ↦ t ⊗ₘ h) (eta.naturality m).symm
      _ = _ := (tensorHom_comp_tensorHom m h (eta.app _) (𝟙 _)).symm
  open NativeTensorComparisons in
  have right : tripleRight Y E F G ≫ tensorMap e (tensorMap f g) =
      k ≫ tripleRight Y E' F' G' := by
    dsimp only [k, tripleRight]
    simp only [tensorMap_eq, ← Functor.map_comp, Category.assoc]
    congr 1
    rw [associator_naturality_assoc]
    simp only [← id_tensorHom]
    let eta := (moduleAdjunction Y).unit
    let m := (forgetModules Y).map f ⊗ₘ (forgetModules Y).map g
    let h := (forgetModules Y).map e
    let m' := (forgetModules Y).map ((sheafifyModules Y).map m)
    have h' : (𝟙 _ ⊗ₘ eta.app _) ≫ (h ⊗ₘ m') =
        (h ⊗ₘ m) ≫ (𝟙 _ ⊗ₘ eta.app _) := calc
      _ = (𝟙 _ ≫ h) ⊗ₘ (eta.app _ ≫ m') :=
        tensorHom_comp_tensorHom (𝟙 _) (eta.app _) h m'
      _ = (h ≫ 𝟙 _) ⊗ₘ (m ≫ eta.app _) := by
        rw [Category.id_comp, Category.comp_id]
        exact congrArg (fun t ↦ h ⊗ₘ t) (eta.naturality m).symm
      _ = _ := (tensorHom_comp_tensorHom h m (𝟙 _) (eta.app _)).symm
    exact congrArg (fun k ↦ _ ≫ k) h'
  open NativeTensorComparisons in
  apply (cancel_epi (tripleLeft Y E F G)).mp
  rw [← Category.assoc, left, Category.assoc, tripleLeft_comp_tensorAssociator_hom,
    ← Category.assoc, tripleLeft_comp_tensorAssociator_hom, right]

private lemma tensorCommutor_natural {Y : Scheme.{0}}
    {E E' F F' : Y.Modules} (e : E ⟶ E') (f : F ⟶ F') :
    tensorMap e f ≫ (tensorCommutor Y E' F').hom =
      (tensorCommutor Y E F).hom ≫ tensorMap f e := by
  simp only [tensorCommutor, Functor.mapIso_hom, tensorMap_eq, ← Functor.map_comp,
    BraidedCategory.braiding_naturality]

private lemma leftBundleWedge_natural {Y S : Scheme.{0}} (p : Y ⟶ S)
    {E F : Y.Modules} (b : E ⟶ F) :
    tensorMap (𝟙 (forms p 1)) (tensorMap b (𝟙 (forms p 1))) ≫ leftBundleWedge p F =
      leftBundleWedge p E ≫ tensorMap b (𝟙 (forms p 2)) := by
  open NativeTensorComparisons in
  have assocInv (E₁ E₂ E₃ F₁ F₂ F₃ : Y.Modules)
      (e : E₁ ⟶ F₁) (f : E₂ ⟶ F₂) (g : E₃ ⟶ F₃) :
      tensorMap e (tensorMap f g) ≫ (tensorAssociator Y F₁ F₂ F₃).inv =
        (tensorAssociator Y E₁ E₂ E₃).inv ≫ tensorMap (tensorMap e f) g := by
    apply (cancel_mono (tensorAssociator Y F₁ F₂ F₃).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, tensorAssociator_natural,
      Iso.inv_hom_id_assoc]
  simp only [leftBundleWedge, bundleWedge, ← Category.assoc, assocInv]
  simp only [Category.assoc]
  rw [← tensorMap_comp_right_assoc, tensorCommutor_natural, tensorMap_comp_right_assoc,
    tensorAssociator_natural_assoc]
  simp only [← tensorMap_comp, Category.id_comp, Category.comp_id, tensorMap_id]

private lemma scaled_pull_operator0 {Y Y' S S' : Scheme.{0}}
    {p : Y ⟶ S} {p' : Y' ⟶ S'} (q : RelativeSquare p p')
    (C : TensorPullbackComparison q.total) {D : Differential p} {D' : Differential p'}
    (F : FormBaseChange q C D D') {lambda mu : Γ(S, ⊤)}
    {N : LambdaConnection p lambda D} {M : LambdaConnection p mu D}
    (A : PulledConnection q C F N) (B : PulledConnection q C F M)
    (u : Γ(S, ⊤)) (parameter : mu = u * lambda) (a : N.object ≅ M.object)
    (op0 : ∀ U s, onSections (tensorMap a.hom (𝟙 (forms p 1))) U
      (lambdaOnOpen p u U • N.nabla0 U s) = M.nabla0 U (onSections a.hom U s)) :
    let b := A.bundleIso.symm ≪≫ (Scheme.Modules.pullback q.total).mapIso a ≪≫ B.bundleIso
    ∀ U s, onSections (tensorMap b.hom (𝟙 (forms p' 1))) U
      (lambdaOnOpen p' (q.parameter u) U • A.connection.nabla0 U s) =
        B.connection.nabla0 U (onSections b.hom U s) := by
  subst mu
  dsimp only
  let b := A.bundleIso.symm ≪≫ (Scheme.Modules.pullback q.total).mapIso a ≪≫ B.bundleIso
  let b₁ := NativeTensorComparisons.tensorIso b (Iso.refl (forms p' 1))
  let a₁ := connectionTensorComparison q C F N.object A.connection.object A.bundleIso 0
  let c₁ := connectionTensorComparison q C F M.object B.connection.object B.bundleIso 0
  let A' := scale (q.parameter u) A.connection
  have compat₀ : A.bundleIso.hom ≫ b.hom =
      (Scheme.Modules.pullback q.total).map a.hom ≫ B.bundleIso.hom := by simp [b]
  have compat₁ : a₁.hom ≫ b₁.hom =
      (Scheme.Modules.pullback q.total).map (tensorMap a.hom (𝟙 (forms p 1))) ≫ c₁.hom :=
    (pullTensor_intertwine q.total C a A.bundleIso B.bundleIso F.one).symm
  apply transport_operator q.total A.bundleIso b b₁ A'.nabla0 _
    A'.restriction0 B.connection.restriction0
  · intro U t s
    erw [A'.leibniz U t s, B.connection.leibniz U t (onSections b.hom U s)]
    simp only [map_add, map_smul]
    have hp : q.parameter (u * lambda) = q.parameter u * q.parameter lambda :=
      map_mul q.base.appTop.hom _ _
    have hp' := congrArg (fun z ↦ lambdaOnOpen p' z U) hp
    have ht : onSections b₁.hom U (tensorSection Y' A'.object (forms p' 1) U s ((d0 p').d t)) =
        tensorSection Y' B.connection.object (forms p' 1) U (onSections b.hom U s) ((d0 p').d t) :=
      (tensorMap_tensorSection Y' _ _ U b.hom (𝟙 (forms p' 1)) s ((d0 p').d t)).trans
        (congrArg (tensorSection Y' B.connection.object (forms p' 1) U (onSections b.hom U s))
          (onSections_id _ _ _))
    rw [hp', ht, smul_sub, add_sub_add_left_eq_sub]
    rfl
  · intro U s
    have source : onSections c₁.hom (q.total ⁻¹ᵁ U)
        (pullSection q.total (moduleTensor Y M.object (forms p 1)) U
          (M.nabla0 U (onSections a.hom U s))) =
        B.connection.nabla0 (q.total ⁻¹ᵁ U)
          (onSections B.bundleIso.hom (q.total ⁻¹ᵁ U)
            (pullSection q.total M.object U (onSections a.hom U s))) :=
      (B.operator0 U (onSections a.hom U s)).symm
    change onSections b₁.hom (q.total ⁻¹ᵁ U)
      (lambdaOnOpen p' (q.parameter u) (q.total ⁻¹ᵁ U) • A.connection.nabla0 (q.total ⁻¹ᵁ U)
        (onSections A.bundleIso.hom (q.total ⁻¹ᵁ U) (pullSection q.total N.object U s))) = _
    erw [A.operator0]
    rw [← (onSections a₁.hom (q.total ⁻¹ᵁ U)).map_smul,
      ← pulled_lambdaOnOpen, ← pullSection_smul,
      ← onSections_comp A.bundleIso.hom b.hom]
    erw [← onSections_comp a₁.hom b₁.hom, compat₀, compat₁]
    simp only [onSections_comp]
    erw [pullSection_naturality q.total (tensorMap a.hom (𝟙 (forms p 1))) U
      (lambdaOnOpen p u U • N.nabla0 U s), pullSection_naturality q.total a.hom U s, op0 U s]
    exact source

set_option maxHeartbeats 800000 in
-- The transport of the curvature operator elaborates several nested tensor comparisons.
private lemma scaled_pull_operator1 {Y Y' S S' : Scheme.{0}}
    {p : Y ⟶ S} {p' : Y' ⟶ S'} (q : RelativeSquare p p')
    (C : TensorPullbackComparison q.total) {D : Differential p} {D' : Differential p'}
    (F : FormBaseChange q C D D') {lambda mu : Γ(S, ⊤)}
    {N : LambdaConnection p lambda D} {M : LambdaConnection p mu D}
    (A : PulledConnection q C F N) (B : PulledConnection q C F M)
    (u : Γ(S, ⊤)) (parameter : mu = u * lambda) (a : N.object ≅ M.object)
    (op1 : ∀ U s, onSections (tensorMap a.hom (𝟙 (forms p 2))) U
      (lambdaOnOpen p u U • N.nabla1 U s) =
        M.nabla1 U (onSections (tensorMap a.hom (𝟙 (forms p 1))) U s)) :
    let b := A.bundleIso.symm ≪≫ (Scheme.Modules.pullback q.total).mapIso a ≪≫ B.bundleIso
    ∀ U s, onSections (tensorMap b.hom (𝟙 (forms p' 2))) U
      (lambdaOnOpen p' (q.parameter u) U • A.connection.nabla1 U s) =
        B.connection.nabla1 U (onSections (tensorMap b.hom (𝟙 (forms p' 1))) U s) := by
  subst mu
  dsimp only
  let b := A.bundleIso.symm ≪≫ (Scheme.Modules.pullback q.total).mapIso a ≪≫ B.bundleIso
  let b₁ := NativeTensorComparisons.tensorIso b (Iso.refl (forms p' 1))
  let b₂ := NativeTensorComparisons.tensorIso b (Iso.refl (forms p' 2))
  let a₁ := connectionTensorComparison q C F N.object A.connection.object A.bundleIso 0
  let a₂ := connectionTensorComparison q C F N.object A.connection.object A.bundleIso 1
  let c₁ := connectionTensorComparison q C F M.object B.connection.object B.bundleIso 0
  let c₂ := connectionTensorComparison q C F M.object B.connection.object B.bundleIso 1
  let A' := scale (q.parameter u) A.connection
  have compat₁ : a₁.hom ≫ b₁.hom =
      (Scheme.Modules.pullback q.total).map (tensorMap a.hom (𝟙 (forms p 1))) ≫ c₁.hom :=
    (pullTensor_intertwine q.total C a A.bundleIso B.bundleIso F.one).symm
  have compat₂ : a₂.hom ≫ b₂.hom =
      (Scheme.Modules.pullback q.total).map (tensorMap a.hom (𝟙 (forms p 2))) ≫ c₂.hom :=
    (pullTensor_intertwine q.total C a A.bundleIso B.bundleIso F.two).symm
  apply transport_operator q.total a₁ b₁ b₂ A'.nabla1 _
    A'.restriction1 B.connection.restriction1
  · intro U t s
    erw [A'.leibniz1 U t s, B.connection.leibniz1 U t (onSections b₁.hom U s)]
    simp only [map_add, map_smul]
    have hp : q.parameter (u * lambda) = q.parameter u * q.parameter lambda :=
      map_mul q.base.appTop.hom _ _
    have wedgeNat : leftBundleWedge p' A.connection.object ≫ b₂.hom =
        tensorMap (𝟙 (forms p' 1)) b₁.hom ≫ leftBundleWedge p' B.connection.object :=
      (leftBundleWedge_natural p' b.hom).symm
    have hp' := congrArg (fun z ↦ lambdaOnOpen p' z U) hp
    let s₁ := tensorSection Y' (forms p' 1) (moduleTensor Y' A.connection.object (forms p' 1))
      U ((d0 p').d t) s
    let s₂ := tensorSection Y' (forms p' 1) (moduleTensor Y' B.connection.object (forms p' 1))
      U ((d0 p').d t) (onSections b₁.hom U s)
    have ht : onSections (tensorMap (𝟙 (forms p' 1)) b₁.hom) U s₁ = s₂ :=
      (tensorMap_tensorSection Y' _ _ U (𝟙 (forms p' 1)) b₁.hom ((d0 p').d t) s).trans
        (congrArg (fun z ↦ tensorSection Y' (forms p' 1)
          (moduleTensor Y' B.connection.object (forms p' 1)) U z (onSections b₁.hom U s))
          (onSections_id _ _ _))
    have ht' : onSections b₂.hom U (onSections (leftBundleWedge p' A.connection.object) U s₁) =
        onSections (leftBundleWedge p' B.connection.object) U s₂ := by
      rw [← onSections_comp, wedgeNat, onSections_comp, ht]
    erw [hp', ht', smul_sub, add_sub_add_left_eq_sub]
    rfl
  · intro U s
    have source := (B.operator1 U (onSections (tensorMap a.hom (𝟙 (forms p 1))) U s)).symm
    change onSections b₂.hom (q.total ⁻¹ᵁ U)
      (lambdaOnOpen p' (q.parameter u) (q.total ⁻¹ᵁ U) • A.connection.nabla1 (q.total ⁻¹ᵁ U)
        (onSections a₁.hom (q.total ⁻¹ᵁ U) (pullSection q.total _ U s))) = _
    erw [A.operator1]
    erw [← (onSections a₂.hom (q.total ⁻¹ᵁ U)).map_smul,
      ← pulled_lambdaOnOpen, ← pullSection_smul,
      ← onSections_comp a₁.hom b₁.hom, ← onSections_comp a₂.hom b₂.hom, compat₁, compat₂]
    simp only [onSections_comp]
    erw [pullSection_naturality q.total (tensorMap a.hom (𝟙 (forms p 2))) U
      (lambdaOnOpen p u U • N.nabla1 U s),
      pullSection_naturality q.total (tensorMap a.hom (𝟙 (forms p 1))) U s, op1 U s]
    exact source

private def familyIsoTrans {X S : ComplexScheme} {x : scalarBase ⟶ X} {n : ℕ}
    {D : Differential (projection X S)} {E G K : Family X x S D n}
    (b : Family.Iso E G) (c : Family.Iso G K) : Family.Iso E K where
  parameter_eq := b.parameter_eq.trans c.parameter_eq
  bundle := b.bundle ≪≫ c.bundle
  operator0 U s := by
    simp only [Iso.trans_hom, tensorMap_comp_right, onSections_comp]
    rw [b.operator0, c.operator0]
  operator1 U s := by
    simp only [Iso.trans_hom, tensorMap_comp_right, onSections_comp]
    rw [b.operator1, c.operator1]
  frame_eq := by
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc, c.frame_eq, b.frame_eq]

private lemma onSections_iso_hom_inv {Y : Scheme.{0}} {A B : Y.Modules} (b : A ≅ B)
    (U : Y.Opens) (s : A.val.obj (op U)) :
    onSections b.inv U (onSections b.hom U s) = s := by
  rw [← onSections_comp, b.hom_inv_id, onSections_id]

private lemma onSections_iso_inv_hom {Y : Scheme.{0}} {A B : Y.Modules} (b : A ≅ B)
    (U : Y.Opens) (s : B.val.obj (op U)) :
    onSections b.hom U (onSections b.inv U s) = s :=
  onSections_iso_hom_inv b.symm U s

private def familyIsoSymm {X S : ComplexScheme} {x : scalarBase ⟶ X} {n : ℕ}
    {D : Differential (projection X S)} {E G : Family X x S D n}
    (b : Family.Iso E G) : Family.Iso G E where
  parameter_eq := b.parameter_eq.symm
  bundle := b.bundle.symm
  operator0 U s := by
    let t := NativeTensorComparisons.tensorIso b.bundle (Iso.refl (forms (projection X S) 1))
    have h := b.operator0 U (onSections b.bundle.inv U s)
    change onSections t.hom U _ = G.connection.nabla0 U
      (onSections b.bundle.hom U (onSections b.bundle.inv U s)) at h
    rw [onSections_iso_inv_hom] at h
    change onSections t.inv U (G.connection.nabla0 U s) = _
    rw [← h, onSections_iso_hom_inv]
    rfl
  operator1 U s := by
    let t₁ := NativeTensorComparisons.tensorIso b.bundle (Iso.refl (forms (projection X S) 1))
    let t₂ := NativeTensorComparisons.tensorIso b.bundle (Iso.refl (forms (projection X S) 2))
    have h := b.operator1 U (onSections t₁.inv U s)
    change onSections t₂.hom U _ = G.connection.nabla1 U
      (onSections t₁.hom U (onSections t₁.inv U s)) at h
    rw [onSections_iso_inv_hom] at h
    change onSections t₂.inv U (G.connection.nabla1 U s) = _
    rw [← h, onSections_iso_hom_inv]
    rfl
  frame_eq := by
    change (Scheme.Modules.pullback (framingSection X S x).left).map b.bundle.inv ≫
      E.frame.hom = G.frame.hom
    rw [← b.frame_eq, ← Functor.map_comp_assoc, b.bundle.inv_hom_id]
    rw [(Scheme.Modules.pullback (framingSection X S x).left).map_id, Category.id_comp]

private def familyIsoScale {X S : ComplexScheme} {x : scalarBase ⟶ X} {n : ℕ}
    {D : Differential (projection X S)} {E G : Family X x S D n}
    (b : Family.Iso E G) (u : Γ(S.left, ⊤)) : Family.Iso (E.scale u) (G.scale u) where
  parameter_eq := congrArg (u * ·) b.parameter_eq
  bundle := b.bundle
  operator0 U s := by
    change onSections (tensorMap b.bundle.hom (𝟙 _)) U
      (lambdaOnOpen _ u U • E.connection.nabla0 U s) =
        lambdaOnOpen _ u U • G.connection.nabla0 U (onSections b.bundle.hom U s)
    rw [map_smul, b.operator0]
  operator1 U s := by
    change onSections (tensorMap b.bundle.hom (𝟙 _)) U
      (lambdaOnOpen _ u U • E.connection.nabla1 U s) =
        lambdaOnOpen _ u U • G.connection.nabla1 U
          (onSections (tensorMap b.bundle.hom (𝟙 _)) U s)
    rw [map_smul, b.operator1]
  frame_eq := b.frame_eq

private def familyIsoChangeFrame {X S : ComplexScheme} {x : scalarBase ⟶ X} {n : ℕ}
    {D : Differential (projection X S)} {E G : Family X x S D n}
    (b : Family.Iso E G) (g : Aut (CurveVectorBundles.trivialBundle S.left n)) :
    Family.Iso (E.changeFrame g) (G.changeFrame g) where
  parameter_eq := b.parameter_eq
  bundle := b.bundle
  operator0 := b.operator0
  operator1 := b.operator1
  frame_eq := by
    change _ ≫ G.frame.hom ≫ g.asIso.hom = E.frame.hom ≫ g.asIso.hom
    rw [← Category.assoc, b.frame_eq]

private lemma coker_torsionFree {Y : Scheme.{0}} {E F G : Y.Modules}
    (i : E ⟶ F) (b : F ≅ G)
    (h : NumericalCompactifiedJacobians.IsTorsionFree (cokernel (i ≫ b.hom))) :
    NumericalCompactifiedJacobians.IsTorsionFree (cokernel i) := by
  let e : cokernel i ≅ cokernel (i ≫ b.hom) :=
    cokernel.mapIso i (i ≫ b.hom) (Iso.refl E) b (by simp)
  intro U hU a ha s hs
  have hz : onSections e.hom U s = 0 :=
    h U hU a ha _ (by
      calc
        a • onSections e.hom U s = onSections e.hom U (a • s) :=
          ((onSections e.hom U).map_smul a s).symm
        _ = 0 := by rw [hs]; exact (onSections e.hom U).map_zero)
  have hh := congrArg (onSections e.inv U) hz
  rwa [map_zero, ← onSections_comp, Iso.hom_inv_id] at hh

private lemma hilbertPolynomial_iso {Y : ComplexScheme} {d : ℕ} {H : LineBundle Y.left}
    (P : HilbertNumerics Y H d) {E G : Y.left.Modules} (b : E ≅ G)
    (hE : NumericalCompactifiedJacobians.IsFiniteTypeQuasicoherent E)
    (hG : NumericalCompactifiedJacobians.IsFiniteTypeQuasicoherent G) :
    P.polynomial E hE = P.polynomial G hG := by
  obtain ⟨nE, hnE⟩ := P.normalization E hE
  obtain ⟨nG, hnG⟩ := P.normalization G hG
  apply Polynomial.eq_of_infinite_eval_eq
  let f : ℕ → ℚ := fun n ↦ ((max nE nG + n : ℕ) : ℚ)
  have hf : Function.Injective f := fun m n h ↦ by
    dsimp [f] at h
    exact Nat.add_left_cancel (Nat.cast_injective h)
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨n, rfl⟩
  change (P.polynomial E hE).eval (f n) = _
  rw [hnE _ (by omega), hnG _ (by omega)]
  congr 1
  unfold DivisorDynamics.truncatedEuler
  apply Finset.sum_congr rfl
  intro i _
  let e := NativeTensorComparisons.tensorIso b
    (Iso.refl (power H.val (max nE nG + n)))
  let eH := ((CoherentCurveLinearSeries.sectionsFunctor Y.hom).rightDerived i.val).mapIso e
  exact congrArg (fun k : ℕ ↦ (-1 : ℤ) ^ i.val * k)
    (LinearEquiv.finrank_eq eH.toLinearEquiv)

private lemma semistable_of_iso {Y : ComplexScheme} {S : Scheme.{0}} {p : Y.left ⟶ S}
    {lambda₁ lambda₂ : Γ(S, ⊤)} {D : Differential p} {d : ℕ} {H : LineBundle Y.left}
    (P : HilbertNumerics Y H d)
    (E : LambdaConnectionStability.CoherentConnection p lambda₁ D)
    (G : LambdaConnectionStability.CoherentConnection p lambda₂ D)
    (rank : E.connection.rank = G.connection.rank)
    (b : E.connection.object ≅ G.connection.object)
    (inv : ∀ (F : Y.left.Modules) (i : F ⟶ G.connection.object),
      LambdaConnectionStability.IsInvariant G.connection F i →
      LambdaConnectionStability.IsInvariant E.connection F (i ≫ b.inv))
    (h : LambdaConnectionStability.IsSemistable P E) :
    LambdaConnectionStability.IsSemistable P G := by
  refine ⟨rank ▸ h.1, h.2.imp_right fun hs ↦ ?_⟩
  intro F hF r hr hlt hgen ht i hmono hc hi
  have eq := hilbertPolynomial_iso P b E.coherent G.coherent
  unfold slope
  rw [← rank, ← eq]
  let := hmono
  exact hs F hF r hr (rank ▸ hlt) hgen ht (i ≫ b.inv) inferInstance
    (coker_torsionFree (i ≫ b.inv) b (by simpa using hc)) (inv F i hi)

private lemma invariant_of_scale {X : ComplexScheme} {S : Scheme.{0}} {p : X.left ⟶ S}
    {a : Γ(S, ⊤)} {differential : Differential p}
    (N : LambdaConnection p a differential) (u : Γ(S, ⊤)ˣ)
    (E : X.left.Modules) (i : E ⟶ N.object)
    (h : LambdaConnectionStability.IsInvariant (scale u.val N) E i) :
    LambdaConnectionStability.IsInvariant N E i := by
  intro U s
  obtain ⟨t, ht⟩ := h U s
  let v : Γ(X.left, U)ˣ := Units.map
    (p.appLE (⊤ : S.Opens) U le_top).hom u
  refine ⟨(↑v⁻¹ : Γ(X.left, U)) • t, ?_⟩
  change onSections (tensorMap i (𝟙 (forms p 1))) U t =
    (↑v : Γ(X.left, U)) • N.nabla0 U (onSections i U s) at ht
  change onSections (tensorMap i (𝟙 (forms p 1))) U
    ((↑v⁻¹ : Γ(X.left, U)) • t) = _
  rw [map_smul, ht, smul_smul, Units.inv_mul, one_smul]

private lemma semistable_scale {X : ComplexScheme} {S : Scheme.{0}} {p : X.left ⟶ S}
    {lambda : Γ(S, ⊤)} {D : Differential p} {d : ℕ} {H : LineBundle X.left}
    (P : HilbertNumerics X H d)
    (E : LambdaConnectionStability.CoherentConnection p lambda D) (u : Γ(S, ⊤)ˣ)
    (h : LambdaConnectionStability.IsSemistable P E) :
    LambdaConnectionStability.IsSemistable P
      ⟨scale u.val E.connection, E.coherent⟩ := by
  refine ⟨h.1, h.2.imp_right fun hs ↦ ?_⟩
  intro F hF r hr hlt hgen ht i hmono hc hi
  exact hs F hF r hr hlt hgen ht i hmono hc (invariant_of_scale E.connection u F i hi)

private lemma invariant_of_operator {Y : ComplexScheme} {S : Scheme.{0}} {p : Y.left ⟶ S}
    {lambda₁ lambda₂ : Γ(S, ⊤)} {D : Differential p}
    (E : LambdaConnection p lambda₁ D) (G : LambdaConnection p lambda₂ D)
    (b : E.object ≅ G.object)
    (op0 : ∀ U s, onSections (tensorMap b.hom (𝟙 (forms p 1))) U (E.nabla0 U s) =
      G.nabla0 U (onSections b.hom U s))
    (F : Y.left.Modules) (i : F ⟶ G.object)
    (h : LambdaConnectionStability.IsInvariant G F i) :
    LambdaConnectionStability.IsInvariant E F (i ≫ b.inv) := by
  intro U s
  obtain ⟨t, ht⟩ := h U s
  refine ⟨t, ?_⟩
  let bt := NativeTensorComparisons.tensorIso b (Iso.refl (forms p 1))
  have hinj : Function.Injective (onSections bt.hom U) := by
    have hi : Function.LeftInverse (onSections bt.inv U) (onSections bt.hom U) := by
      intro z
      rw [← onSections_comp, Iso.hom_inv_id]
      rfl
    exact hi.injective
  apply hinj
  change onSections (tensorMap b.hom (𝟙 (forms p 1))) U
    (onSections (tensorMap (i ≫ b.inv) (𝟙 (forms p 1))) U t) =
      onSections (tensorMap b.hom (𝟙 (forms p 1))) U
        (E.nabla0 U (onSections (i ≫ b.inv) U s))
  rw [← onSections_comp, ← tensorMap_comp_right, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, op0, ← onSections_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ht

private lemma chernZero_of_iso {Y : ComplexScheme} [IsComplexVariety Y] {d n n' : ℕ}
    [SmoothOfRelativeDimension d Y.hom] {E G : Y.left.Modules} (b : E ≅ G)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q) (C : ChernGeometry Y d n E)
    (C' : ChernGeometry Y d n' G) (rank : n = n')
    (h : AllRationalChernZero D Q T.toProjectiveBundleTheory C) :
    AllRationalChernZero D Q T.toProjectiveBundleTheory C' := by
  subst n'
  rcases C with ⟨r, hr, B, V⟩
  rcases C' with ⟨r', hr', B', V'⟩
  have eq : r' = r := by omega
  subst r'
  intro i hi
  have hb : (Scheme.Modules.pullback ((𝟙 Y : Y ⟶ Y)).left).obj E ≅ G :=
    (Scheme.Modules.pullbackId Y.left).app E ≪≫ b
  have he := T.pullback_chern Y Y d d r E G B B' V V' (𝟙 Y) hb i
  have hz : chern D Q d r E B V T.toProjectiveBundleTheory i = 0 := h i hi
  rwa [hz, map_zero, eq_comm] at he

variable {X : ComplexScheme} {x : scalarBase ⟶ X} {n : ℕ}
  {P : PullbackSystem X x n} {V : UnitFibreComparison X x n P} {d : ℕ}
  {H : LineBundle X.left} [IsComplexVariety (unitProduct X)]
  [SmoothOfRelativeDimension d (unitProduct X).hom]
  {F : FibreTests X x n P V d H}
  {D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y)}
  {Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
    (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f)}
  {T : CharacteristicClassTheory D Q}

private def pullScale {S R : ComplexScheme} (f : S ⟶ R)
    (E : Family X x R (P.differential R) n) (u : Γ(R.left, ⊤)) :
    Family.Iso ((P.pull X x n f E).scale (f.left.appTop.hom u))
      (P.pull X x n f (E.scale u)) := by
  let A := P.lift f E
  let B := P.lift f (E.scale u)
  let q := (P.square f).square
  let a : E.connection.object ≅ (E.scale u).connection.object := Iso.refl _
  let b := A.pull.bundleIso.symm ≪≫ (Scheme.Modules.pullback q.total).mapIso a ≪≫
    B.pull.bundleIso
  have hu : q.parameter u = f.left.appTop.hom u := by
    change (q.base.appTop.hom) u = _
    rw [(P.square f).base_eq]
  have hw := scaled_pull_operator0 q (P.tensor f) (P.formComparison f) A.pull B.pull
    u rfl a (by intro U s; simp [a]; rfl)
  have hw' := scaled_pull_operator1 q (P.tensor f) (P.formComparison f) A.pull B.pull
    u rfl a (by intro U s; simp [a]; rfl)
  refine { parameter_eq := ?_, bundle := b, operator0 := ?_, operator1 := ?_, frame_eq := ?_ }
  · change f.left.appTop.hom u * q.parameter E.parameter = q.parameter (u * E.parameter)
    rw [← hu]
    exact (map_mul q.base.appTop.hom _ _).symm
  · intro U s
    change onSections (tensorMap b.hom (𝟙 _)) U
      (lambdaOnOpen (projection X S) (f.left.appTop.hom u) U • A.pull.connection.nabla0 U s) = _
    rw [← hu]
    exact hw U s
  · intro U s
    change onSections (tensorMap b.hom (𝟙 _)) U
      (lambdaOnOpen (projection X S) (f.left.appTop.hom u) U • A.pull.connection.nabla1 U s) = _
    rw [← hu]
    exact hw' U s
  · let J := Scheme.Modules.pullback (framingSection X S x).left
    change J.map b.hom ≫ B.frame.hom = A.frame.hom
    apply (cancel_epi (J.map A.pull.bundleIso.hom)).mp
    have hb : A.pull.bundleIso.hom ≫ b.hom = B.pull.bundleIso.hom := by
      have ha : (Scheme.Modules.pullback q.total).map a.hom = 𝟙 _ :=
        (Scheme.Modules.pullback q.total).map_id _
      simp only [b, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.hom_inv_id_assoc, ha]
      exact Category.id_comp _
    rw [← Functor.map_comp_assoc, hb, B.frame_normalization, A.frame_normalization]
    rfl

private def pullChangeFrame {S R : ComplexScheme} (f : S ⟶ R)
    (E : Family X x R (P.differential R) n) (g : Aut (CurveVectorBundles.trivialBundle R.left n)) :
    Family.Iso ((P.pull X x n f E).changeFrame (pullFrame f n (P.free f) g))
      (P.pull X x n f (E.changeFrame g)) := by
  let A := P.lift f E
  let B := P.lift f (E.changeFrame g)
  let q := (P.square f).square
  let a : E.connection.object ≅ (E.changeFrame g).connection.object := Iso.refl _
  let b := A.pull.bundleIso.symm ≪≫ (Scheme.Modules.pullback q.total).mapIso a ≪≫
    B.pull.bundleIso
  have hu : q.parameter 1 = 1 := map_one q.base.appTop.hom
  have hw := scaled_pull_operator0 q (P.tensor f) (P.formComparison f) A.pull B.pull
    1 (by simp) a (by intro U s; simp [a]; rfl)
  have hw' := scaled_pull_operator1 q (P.tensor f) (P.formComparison f) A.pull B.pull
    1 (by simp) a (by intro U s; simp [a]; rfl)
  refine { parameter_eq := rfl, bundle := b, operator0 := ?_, operator1 := ?_, frame_eq := ?_ }
  · intro U s
    have h := hw U s
    rw [hu, lambdaOnOpen_one, one_smul] at h
    exact h
  · intro U s
    have h := hw' U s
    rw [hu, lambdaOnOpen_one, one_smul] at h
    exact h
  · let J := Scheme.Modules.pullback (framingSection X S x).left
    change J.map b.hom ≫ B.frame.hom = A.frame.hom ≫ (pullFrame f n (P.free f) g).asIso.hom
    apply (cancel_epi (J.map A.pull.bundleIso.hom)).mp
    have hb : A.pull.bundleIso.hom ≫ b.hom = B.pull.bundleIso.hom := by
      have ha : (Scheme.Modules.pullback q.total).map a.hom = 𝟙 _ :=
        (Scheme.Modules.pullback q.total).map_id _
      simp only [b, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.hom_inv_id_assoc, ha]
      exact Category.id_comp _
    rw [← Functor.map_comp_assoc, hb, B.frame_normalization, ← Category.assoc,
      A.frame_normalization]
    simp [pulledFrame, Family.changeFrame, pullFrame, Category.assoc]

private abbrev fibreTestsHold (e : Family X x scalarBase (P.differential scalarBase) n) :=
  LambdaConnectionStability.IsSemistable F.numerics (coherentFibre X x n P V d H F e) ∧
    (V.parameter X x n P e = 0 → AllRationalChernZero D Q T.toProjectiveBundleTheory (F.chern e))

private lemma fibreTests_of_scaled
    (e g : Family X x scalarBase (P.differential scalarBase) n) (u : Γ(scalarBase.left, ⊤)ˣ)
    (parameter : g.parameter = u.val * e.parameter)
    (b : e.connection.object ≅ g.connection.object)
    (op0 : ∀ U s, onSections (tensorMap b.hom (𝟙 (forms (projection X scalarBase) 1))) U
      (lambdaOnOpen (projection X scalarBase) u.val U • e.connection.nabla0 U s) =
        g.connection.nabla0 U (onSections b.hom U s))
    (h : fibreTestsHold (F := F) (T := T) e) : fibreTestsHold (F := F) (T := T) g := by
  let u₂ := Units.map V.square.base.appTop.hom.toMonoidHom u
  let E' := coherentFibre X x n P V d H F e
  let G' := coherentFibre X x n P V d H F g
  let c := (V.lift e).bundleIso.symm ≪≫ (Scheme.Modules.pullback V.square.total).mapIso b ≪≫
    (V.lift g).bundleIso
  have op₂ := scaled_pull_operator0 V.square V.tensor V.forms (V.lift e) (V.lift g)
    u.val parameter b op0
  have rank : E'.connection.rank = G'.connection.rank :=
    ((V.lift e).rank_eq.trans e.rank_eq).trans ((V.lift g).rank_eq.trans g.rank_eq).symm
  obtain ⟨hs, hc⟩ := h
  have par₂ : V.parameter X x n P g = u₂.val * V.parameter X x n P e :=
    (congrArg V.square.parameter parameter).trans (map_mul _ _ _)
  constructor
  · let E'' : LambdaConnectionStability.CoherentConnection (unitProduct X).hom
        (u₂.val * V.parameter X x n P e) V.differential :=
      ⟨scale u₂.val E'.connection, E'.coherent⟩
    exact semistable_of_iso F.numerics E'' G' rank c
      (invariant_of_operator E''.connection G'.connection c op₂)
      (semistable_scale F.numerics E' u₂ hs)
  · intro hz
    change V.parameter X x n P g = 0 at hz
    rw [par₂] at hz
    have hz' : V.parameter X x n P e = 0 := by
      have hh := congrArg (fun a ↦ (↑u₂⁻¹ : Γ(Spec (CommRingCat.of ℂ), ⊤)) * a) hz
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using hh
    exact chernZero_of_iso c D Q T (F.chern e) (F.chern g) rank (hc hz')

private lemma finiteTypeAdmissible_of_scaled {S : ComplexScheme}
    (E G : Family X x S (P.differential S) n) (u : Γ(S.left, ⊤)ˣ)
    (parameter : G.parameter = u.val * E.parameter) (a : E.connection.object ≅ G.connection.object)
    (op0 : ∀ U s, onSections (tensorMap a.hom (𝟙 (forms (projection X S) 1))) U
      (lambdaOnOpen (projection X S) u.val U • E.connection.nabla0 U s) =
        G.connection.nabla0 U (onSections a.hom U s))
    (h : FiniteTypeAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F E) :
    FiniteTypeAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F G := by
  refine ⟨h.1, h.2.1, fun t ↦ ?_⟩
  let e := P.pull X x n t E
  let g := P.pull X x n t G
  let A := (P.lift t E).pull
  let B := (P.lift t G).pull
  let u₁ := Units.map (P.square t).square.base.appTop.hom.toMonoidHom u
  let b := A.bundleIso.symm ≪≫ (Scheme.Modules.pullback (P.square t).square.total).mapIso a ≪≫
    B.bundleIso
  have par₁ : g.parameter = u₁.val * e.parameter :=
    (congrArg (P.square t).square.parameter parameter).trans (map_mul _ _ _)
  have op₁ := scaled_pull_operator0 (P.square t).square (P.tensor t) (P.formComparison t)
    A B u.val parameter a op0
  exact fibreTests_of_scaled e g u₁ par₁ b op₁ (h.2.2 t)

private lemma finiteTypeAdmissible_pull (PC : PullbackCoherence X x n P)
    {S R : ComplexScheme} (f : S ⟶ R)
    (E : Family X x R (P.differential R) n)
    (h : FiniteTypeAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F E)
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] :
    FiniteTypeAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F (P.pull X x n f E) := by
  refine ⟨inferInstance, inferInstance, fun t ↦ ?_⟩
  let a := familyIsoSymm (PC.composition t f E).some
  refine fibreTests_of_scaled (P.pull X x n (t ≫ f) E)
    (P.pull X x n t (P.pull X x n f E)) 1 (by simpa using a.parameter_eq.symm)
    a.bundle ?_ (h.2.2 (t ≫ f))
  intro U s
  simpa only [Units.val_one, lambdaOnOpen_one, one_smul] using a.operator0 U s

private abbrev structureSheaf (S : ComplexScheme) : S.left.Modules :=
  CoherentCurveLinearSeries.structureModule S.left

private abbrev freeSheaf (S : ComplexScheme) (n : ℕ) : S.left.Modules :=
  CurveVectorBundles.trivialBundle S.left n

private abbrev scalarEnd (S : ComplexScheme) (c : Γ(S.left, ⊤)) :
    (structureSheaf S ⟶ structureSheaf S) :=
  GenericSectionMaps.sectionHom S (CoherentCurveLinearSeries.structureModule S.left) c

private lemma scalarEnd_top {S : ComplexScheme} (c : Γ(S.left, ⊤)) :
    onSections (scalarEnd S c) ⊤ (1 : Γ(S.left, ⊤)) = c :=
  GenericSectionMaps.homSection_sectionHom S (structureSheaf S) c

private lemma scalarEnd_section {S : ComplexScheme} (φ : structureSheaf S ⟶ structureSheaf S) :
    scalarEnd S (onSections φ ⊤ (1 : Γ(S.left, ⊤))) = φ :=
  GenericSectionMaps.sectionHom_homSection S (structureSheaf S) φ

private lemma scalarEnd_apply {S : ComplexScheme} (c : Γ(S.left, ⊤)) (U : S.left.Opens)
    (s : Γ(S.left, U)) :
    onSections (scalarEnd S c) U s =
      (S.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom c * s := by
  have h₂ := onSections_restriction (scalarEnd S c) (le_top : U ≤ ⊤) (1 : Γ(S.left, ⊤))
  change onSections (scalarEnd S c) U
    ((S.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom 1) = _ at h₂
  rw [map_one, scalarEnd_top] at h₂
  calc
    onSections (scalarEnd S c) U s = onSections (scalarEnd S c) U (s • (1 : Γ(S.left, U))) := by
      congr 1
      exact (mul_one s).symm
    _ = _ := by
      rw [(onSections (scalarEnd S c) U).map_smul, h₂]
      change s * (S.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom c = _
      exact mul_comm _ _

private lemma scalarEnd_ext {S : ComplexScheme}
    (a b : (structureSheaf S ⟶ structureSheaf S))
    (h : onSections a ⊤ (1 : Γ(S.left, ⊤)) = onSections b ⊤ (1 : Γ(S.left, ⊤))) : a = b :=
  calc
    a = scalarEnd S (onSections a ⊤ (1 : Γ(S.left, ⊤))) := (scalarEnd_section a).symm
    _ = scalarEnd S (onSections b ⊤ (1 : Γ(S.left, ⊤))) := by rw [h]
    _ = b := scalarEnd_section b

private lemma scalarEnd_add (S : ComplexScheme) (a b : Γ(S.left, ⊤)) :
    scalarEnd S (a + b) = scalarEnd S a + scalarEnd S b := by
  apply scalarEnd_ext
  rw [scalarEnd_top]
  change a + b = onSections (scalarEnd S a) ⊤ (1 : Γ(S.left, ⊤)) +
    onSections (scalarEnd S b) ⊤ (1 : Γ(S.left, ⊤))
  rw [scalarEnd_top, scalarEnd_top]

private lemma scalarEnd_zero (S : ComplexScheme) : scalarEnd S 0 = 0 := by
  have h := scalarEnd_add S 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma scalarEnd_one (S : ComplexScheme) : scalarEnd S 1 = 𝟙 _ := by
  apply scalarEnd_ext
  rw [scalarEnd_top]
  rfl

private lemma scalarEnd_mul (S : ComplexScheme) (a b : Γ(S.left, ⊤)) :
    scalarEnd S (a * b) = scalarEnd S a ≫ scalarEnd S b := by
  apply scalarEnd_ext
  rw [onSections_comp, scalarEnd_top, scalarEnd_top, scalarEnd_apply,
    show (homOfLE (le_top : (⊤ : S.left.Opens) ≤ ⊤)).op = 𝟙 (op ⊤) from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]
  exact mul_comm a b

private lemma scalarEnd_sum {ι : Type*} (S : ComplexScheme) (s : Finset ι)
    (v : ι → Γ(S.left, ⊤)) : scalarEnd S (∑ i ∈ s, v i) = ∑ i ∈ s, scalarEnd S (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scalarEnd_zero S
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, scalarEnd_add, ih]

private abbrev frameInclusion (S : ComplexScheme) (n : ℕ) (i : Fin n) :
    structureSheaf S ⟶ freeSheaf S n :=
  Sigma.ι (fun _ : Fin n ↦ CoherentCurveLinearSeries.structureModule S.left) i

private def frameHom (S : ComplexScheme) {n : ℕ} (M : Matrix (Fin n) (Fin n) Γ(S.left, ⊤)) :
    (freeSheaf S n ⟶ freeSheaf S n) :=
  Sigma.desc (fun i ↦ ∑ j, scalarEnd S (M i j) ≫ frameInclusion S n j)

private lemma inclusion_frameHom (S : ComplexScheme) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) Γ(S.left, ⊤)) (i : Fin n) :
    frameInclusion S n i ≫ frameHom S M = ∑ j, scalarEnd S (M i j) ≫ frameInclusion S n j :=
  Sigma.ι_comp_desc _ _

private def frameEntry (S : ComplexScheme) {n : ℕ}
    (g : (freeSheaf S n ⟶ freeSheaf S n)) : Matrix (Fin n) (Fin n) Γ(S.left, ⊤) :=
  Matrix.of fun i j ↦
    onSections (frameInclusion S n i ≫ g ≫ coordinateProjection S n j) ⊤ (1 : Γ(S.left, ⊤))

private lemma frameProjection_inclusion (S : ComplexScheme) (n : ℕ) (i j : Fin n) :
    frameInclusion S n i ≫ coordinateProjection S n j =
      if i = j then 𝟙 _ else 0 := by
  simp [coordinateProjection]

private lemma frameResolution (S : ComplexScheme) (n : ℕ) :
    ∑ j, coordinateProjection S n j ≫ frameInclusion S n j = 𝟙 (freeSheaf S n) := by
  apply Sigma.hom_ext
  intro i
  change frameInclusion S n i ≫ _ = frameInclusion S n i ≫ 𝟙 (freeSheaf S n)
  rw [Preadditive.comp_sum, Category.comp_id]
  simp only [← Category.assoc, frameProjection_inclusion]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, Category.id_comp]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), Limits.zero_comp]
  · simp

private lemma frameHom_entry (S : ComplexScheme) {n : ℕ}
    (g : (freeSheaf S n ⟶ freeSheaf S n)) :
    frameHom S (frameEntry S g) = g := by
  apply Sigma.hom_ext
  intro i
  change frameInclusion S n i ≫ frameHom S (frameEntry S g) = frameInclusion S n i ≫ g
  rw [inclusion_frameHom]
  simp only [frameEntry, Matrix.of_apply, scalarEnd_section, Category.assoc,
    ← Preadditive.comp_sum, frameResolution, Category.comp_id]

private lemma inclusion_comp (S : ComplexScheme) {n : ℕ}
    (g : (freeSheaf S n ⟶ freeSheaf S n)) (i : Fin n) :
    frameInclusion S n i ≫ g = ∑ j, scalarEnd S (frameEntry S g i j) ≫ frameInclusion S n j := by
  conv_lhs => rw [← frameHom_entry S g]
  exact inclusion_frameHom S _ i

private lemma frameEntry_hom (S : ComplexScheme) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) Γ(S.left, ⊤)) : frameEntry S (frameHom S M) = M := by
  ext i j
  rw [frameEntry, Matrix.of_apply, ← Category.assoc, inclusion_frameHom, Preadditive.sum_comp]
  simp only [Category.assoc, frameProjection_inclusion]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl, Category.comp_id]
    exact scalarEnd_top _
  · intro k _ hk
    rw [ite_eq_right hk, Limits.comp_zero]
  · simp

private lemma frameHom_one (S : ComplexScheme) (n : ℕ) :
    frameHom S (1 : Matrix (Fin n) (Fin n) Γ(S.left, ⊤)) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro i
  change frameInclusion S n i ≫ frameHom S 1 = frameInclusion S n i ≫ 𝟙 (freeSheaf S n)
  rw [inclusion_frameHom, Category.comp_id, Finset.sum_eq_single i]
  · rw [Matrix.one_apply, ite_eq_left rfl, scalarEnd_one, Category.id_comp]
  · intro j _ hj
    rw [Matrix.one_apply, ite_eq_right (Ne.symm hj), scalarEnd_zero, Limits.zero_comp]
  · simp

private lemma frameHom_mul (S : ComplexScheme) {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) Γ(S.left, ⊤)) :
    frameHom S (M * N) = frameHom S M ≫ frameHom S N := by
  apply Sigma.hom_ext
  intro i
  change frameInclusion S n i ≫ frameHom S (M * N) =
    frameInclusion S n i ≫ frameHom S M ≫ frameHom S N
  rw [← Category.assoc, inclusion_frameHom, inclusion_frameHom]
  simp only [Matrix.mul_apply, scalarEnd_sum, Preadditive.sum_comp, Category.assoc,
    inclusion_frameHom, Preadditive.comp_sum, scalarEnd_mul]
  rw [Finset.sum_comm]

private def frameIso (S : ComplexScheme) {n : ℕ} (M N : Matrix (Fin n) (Fin n) Γ(S.left, ⊤))
    (h : M * N = 1) (h' : N * M = 1) : Aut (CurveVectorBundles.trivialBundle S.left n) :=
  Aut.of
    { hom := frameHom S M
      inv := frameHom S N
      hom_inv_id := by rw [← frameHom_mul, h, frameHom_one]
      inv_hom_id := by rw [← frameHom_mul, h', frameHom_one] }

private lemma pullbackUnit_apply {S R : ComplexScheme} (f : S ⟶ R) (U : R.left.Opens)
    (s : Γ(R.left, U)) :
    onSections (AlgebraicBundleGeometry.pullbackUnit S.left R.left f.left).hom (f.left ⁻¹ᵁ U)
      (pullSection f.left (CoherentCurveLinearSeries.structureModule R.left) U s) =
        (f.left.app U).hom s := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.left.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun k ↦ onSections k U s) h

private lemma scalarEnd_pull {S R : ComplexScheme} (f : S ⟶ R) (a : Γ(R.left, ⊤)) :
    (Scheme.Modules.pullback f.left).map (scalarEnd R a) ≫
        (AlgebraicBundleGeometry.pullbackUnit S.left R.left f.left).hom =
      (AlgebraicBundleGeometry.pullbackUnit S.left R.left f.left).hom ≫
        scalarEnd S (f.left.appTop.hom a) := by
  apply pullSection_hom_ext f.left
  intro U s
  simp only [onSections_comp, pullSection_naturality f.left, pullbackUnit_apply, scalarEnd_apply,
    map_mul]
  congr 1
  simp only [← CommRingCat.comp_apply, Scheme.Hom.naturality, Scheme.Hom.appTop,
    TopologicalSpace.Opens.map_top]
  rfl

private lemma pullFrame_hom {S R : ComplexScheme} (f : S ⟶ R) (n : ℕ)
    (I : FreePullbackComparison f n) (g : Aut (CurveVectorBundles.trivialBundle R.left n)) :
    (pullFrame f n I g).asIso.hom =
      frameHom S (fun i j ↦ f.left.appTop.hom (frameEntry R g.asIso.hom i j)) := by
  apply Sigma.hom_ext
  intro i
  let J := Scheme.Modules.pullback f.left
  let u := AlgebraicBundleGeometry.pullbackUnit S.left R.left f.left
  have gen (j : Fin n) : J.map (frameInclusion R n j) ≫ I.iso.hom =
      u.hom ≫ frameInclusion S n j := I.generators j
  have h' : frameInclusion S n i ≫ I.iso.inv = u.inv ≫ J.map (frameInclusion R n i) := by
    rw [Iso.comp_inv_eq, Category.assoc, gen, Iso.inv_hom_id_assoc]
  change frameInclusion S n i ≫ I.iso.inv ≫ J.map g.asIso.hom ≫ I.iso.hom =
    frameInclusion S n i ≫ frameHom S _
  rw [← Category.assoc, h', Category.assoc, ← J.map_comp_assoc, inclusion_comp R g.asIso.hom i,
    inclusion_frameHom]
  simp only [Functor.map_sum, Functor.map_comp, Preadditive.comp_sum, Preadditive.sum_comp,
    Category.assoc, gen]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Category.assoc (J.map _) u.hom, scalarEnd_pull, Category.assoc]
  exact Iso.inv_hom_id_assoc u _

private lemma frame_from_finiteType (S : ComplexScheme) (n : ℕ)
    (g : Aut (CurveVectorBundles.trivialBundle S.left n)) :
    ∃ (Z : ComplexScheme) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
      (f : S ⟶ Z) (h : Aut (CurveVectorBundles.trivialBundle Z.left n)),
        ∀ I : FreePullbackComparison f n, pullFrame f n I h = g := by
  let scalar := CoherentCurveLinearSeries.globalScalarMap S.hom
  let : Algebra ℂ Γ(S.left, ⊤) := scalar.toAlgebra
  let M : Matrix (Fin n) (Fin n) Γ(S.left, ⊤) := frameEntry S g.asIso.hom
  let N : Matrix (Fin n) (Fin n) Γ(S.left, ⊤) := frameEntry S g.asIso.inv
  let s := Set.range (fun ij : Fin n × Fin n ↦ M ij.1 ij.2) ∪
    Set.range (fun ij : Fin n × Fin n ↦ N ij.1 ij.2)
  let A := Algebra.adjoin ℂ s
  have hA : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _))
  let M' : Matrix (Fin n) (Fin n) A := fun i j ↦
    ⟨M i j, Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)⟩
  let N' : Matrix (Fin n) (Fin n) A := fun i j ↦
    ⟨N i j, Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)⟩
  have mn : M * N = 1 := by
    rw [← frameEntry_hom S (M * N), frameHom_mul, frameHom_entry, frameHom_entry,
      Iso.hom_inv_id, ← frameHom_one S n, frameEntry_hom]
  have nm : N * M = 1 := by
    rw [← frameEntry_hom S (N * M), frameHom_mul, frameHom_entry, frameHom_entry,
      Iso.inv_hom_id, ← frameHom_one S n, frameEntry_hom]
  let ι : A →+* Γ(S.left, ⊤) := A.subtype
  have hι : Function.Injective ι := Subtype.val_injective
  have hm : M' * N' = 1 := by
    refine Matrix.map_injective hι ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)]
    exact mn
  have hn : N' * M' = 1 := by
    refine Matrix.map_injective hι ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)]
    exact nm
  let R := CommRingCat.of A
  let Z : ComplexScheme := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
  let jr : R ⟶ Γ(S.left, ⊤) := CommRingCat.ofHom A.subtype
  let f : S.left ⟶ Z.left := S.left.toSpecΓ ≫ Spec.map jr
  have hf : f ≫ Z.hom = S.hom := by
    have hj : CommRingCat.ofHom (algebraMap ℂ A) ≫ jr =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ S.hom.appTop := by
      ext z
      rfl
    change (S.left.toSpecΓ ≫ Spec.map jr) ≫ Spec.map _ = _
    rw [Category.assoc, ← Spec.map_comp, hj, Spec.map_comp, ← Category.assoc,
      ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  let k := (Scheme.ΓSpecIso R).inv.hom
  have hk : M'.map k * N'.map k = 1 := by
    rw [← Matrix.map_mul, hm, Matrix.map_one _ (map_zero k) (map_one k)]
  have hk' : N'.map k * M'.map k = 1 := by
    rw [← Matrix.map_mul, hn, Matrix.map_one _ (map_zero k) (map_one k)]
  let h := frameIso Z (M'.map k) (N'.map k) hk hk'
  refine ⟨Z, ?_, inferInstanceAs (QuasiCompact (Spec.map _)), Over.homMk f hf, h, ?_⟩
  · exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr hA)
  · intro I
    apply Aut.ext
    apply Iso.ext
    rw [pullFrame_hom]
    change frameHom S (fun i j ↦ f.appTop.hom (frameEntry Z (frameHom Z (M'.map k)) i j)) =
      g.asIso.hom
    rw [frameEntry_hom, ← frameHom_entry S g.asIso.hom]
    congr 1
    ext i j
    have hj : f.appTop = (Scheme.ΓSpecIso R).hom ≫ jr := by
      dsimp only [f]
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]
    change f.appTop.hom (k (M' i j)) = _
    rw [hj]
    change jr.hom ((Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
      ((Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm _)) = _
    rw [RingEquiv.apply_symm_apply]
    rfl

private lemma unit_from_finiteType (S : ComplexScheme) (a : Γ(S.left, ⊤)ˣ) :
    ∃ (Z : ComplexScheme) (_ : LocallyOfFiniteType Z.hom) (_ : QuasiCompact Z.hom)
      (f : S ⟶ Z) (b : Γ(Z.left, ⊤)ˣ), f.left.appTop.hom b.val = a.val := by
  let scalar := CoherentCurveLinearSeries.globalScalarMap S.hom
  let : Algebra ℂ Γ(S.left, ⊤) := scalar.toAlgebra
  let A := Algebra.adjoin ℂ ({a.val, (↑a⁻¹ : Γ(S.left, ⊤))} : Set Γ(S.left, ⊤))
  have hA : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_singleton _).insert _)
  let b : Aˣ :=
    { val := ⟨a.val, Algebra.subset_adjoin (by simp)⟩
      inv := ⟨↑a⁻¹, Algebra.subset_adjoin (by simp)⟩
      val_inv := Subtype.ext (Units.mul_inv a)
      inv_val := Subtype.ext (Units.inv_mul a) }
  let R := CommRingCat.of A
  let Z : ComplexScheme := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
  let j : R ⟶ Γ(S.left, ⊤) := CommRingCat.ofHom A.subtype
  let f : S.left ⟶ Z.left := S.left.toSpecΓ ≫ Spec.map j
  have hf : f ≫ Z.hom = S.hom := by
    have hj : CommRingCat.ofHom (algebraMap ℂ A) ≫ j =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ S.hom.appTop := by
      ext z
      rfl
    change (S.left.toSpecΓ ≫ Spec.map j) ≫ Spec.map _ = _
    rw [Category.assoc, ← Spec.map_comp, hj, Spec.map_comp, ← Category.assoc,
      ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  refine ⟨Z, ?_, inferInstanceAs (QuasiCompact (Spec.map _)), Over.homMk f hf,
    Units.map (Scheme.ΓSpecIso R).inv.hom.toMonoidHom b, ?_⟩
  · exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr hA)
  · have hj : f.appTop = (Scheme.ΓSpecIso R).hom ≫ j := by
      dsimp only [f]
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]
    change f.appTop.hom ((Scheme.ΓSpecIso R).inv.hom b.val) = _
    rw [hj]
    change j.hom ((Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
      ((Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm _)) = _
    rw [RingEquiv.apply_symm_apply]
    rfl

private lemma scaleAdmissible (PC : PullbackCoherence X x n P) {S : ComplexScheme}
    (E : Family X x S (P.differential S) n) (a : Γ(S.left, ⊤)ˣ)
    (h : IsAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F E) :
    IsAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F (E.scale a.val) := by
  obtain ⟨C⟩ := h
  have localData (s : S.left) :
      ∃ R : ComplexScheme, ∃ f : openBase S (C.opens s) ⟶ R,
        ∃ G : Family X x R (P.differential R) n,
          FiniteTypeAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F G ∧
            Nonempty (Family.Iso (restrictFamily X x n P (E.scale a.val) (C.opens s))
              (P.pull X x n f G)) := by
    let U := openBase S (C.opens s)
    let j := openInclusion S (C.opens s)
    let aU := Units.map j.left.appTop.hom.toMonoidHom a
    obtain ⟨Z, hZ, hZ', k, b, hb⟩ := unit_from_finiteType U aU
    let A := C.base s
    let R : ComplexScheme := Over.mk (pullback.snd A.hom Z.hom ≫ Z.hom)
    let p : R ⟶ A := Over.homMk (pullback.fst A.hom Z.hom) pullback.condition
    let q : R ⟶ Z := Over.homMk (pullback.snd A.hom Z.hom) rfl
    let f : U ⟶ R := Over.homMk (pullback.lift (C.map s).left k.left
      ((Over.w (C.map s)).trans (Over.w k).symm)) (by simp [R, Over.w k])
    have hpf : f ≫ p = C.map s := by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    have hqf : f ≫ q = k := by
      apply Over.OverMorphism.ext
      exact pullback.lift_snd _ _ _
    have : LocallyOfFiniteType A.hom := (C.admissible s).1
    have : LocallyOfFiniteType R.hom := by dsimp [R]; infer_instance
    have : QuasiCompact A.hom := (C.admissible s).2.1
    have : QuasiCompact R.hom := by dsimp [R]; infer_instance
    let G := P.pull X x n p (C.family s)
    let bR := Units.map q.left.appTop.hom.toMonoidHom b
    have hG := finiteTypeAdmissible_pull PC p (C.family s) (C.admissible s)
    have hG' := finiteTypeAdmissible_of_scaled G (G.scale bR.val) bR rfl (Iso.refl _)
      (by intro W z; simp; rfl) hG
    refine ⟨R, f, G.scale bR.val, hG', ?_⟩
    have hbR : f.left.appTop.hom bR.val = aU.val := by
      rw [← hb, ← hqf]
      rfl
    have e₁ := pullScale (P := P) j E a.val
    have e₂ := familyIsoScale (C.comparison s) aU.val
    have e₃ := (PC.composition f p (C.family s)).some
    have e₄ := pullScale (P := P) f G bR.val
    rw [hbR] at e₄
    have e₃' := familyIsoScale e₃ aU.val
    rw [hpf] at e₃'
    exact ⟨familyIsoTrans (familyIsoSymm e₁)
      (familyIsoTrans e₂ (familyIsoTrans (familyIsoSymm e₃') e₄))⟩
  classical
  choose R f G hG iso using localData
  exact ⟨⟨C.opens, C.contains, R, f, G, hG, fun s ↦ (iso s).some⟩⟩

private lemma frameAdmissible (PC : PullbackCoherence X x n P) {S : ComplexScheme}
    (E : Family X x S (P.differential S) n) (a : Aut (CurveVectorBundles.trivialBundle S.left n))
    (h : IsAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F E) :
    IsAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F (E.changeFrame a) := by
  obtain ⟨C⟩ := h
  have localData (s : S.left) :
      ∃ R : ComplexScheme, ∃ f : openBase S (C.opens s) ⟶ R,
        ∃ G : Family X x R (P.differential R) n,
          FiniteTypeAdmissible X x n P V d H D Q T.toProjectiveBundleTheory F G ∧
            Nonempty (Family.Iso (restrictFamily X x n P (E.changeFrame a) (C.opens s))
              (P.pull X x n f G)) := by
    let U := openBase S (C.opens s)
    let j := openInclusion S (C.opens s)
    let aU := pullFrame j n (P.free j) a
    obtain ⟨Z, hZ, hZ', k, b, hb⟩ := frame_from_finiteType U n aU
    let A := C.base s
    let R : ComplexScheme := Over.mk (pullback.snd A.hom Z.hom ≫ Z.hom)
    let p : R ⟶ A := Over.homMk (pullback.fst A.hom Z.hom) pullback.condition
    let q : R ⟶ Z := Over.homMk (pullback.snd A.hom Z.hom) rfl
    let f : U ⟶ R := Over.homMk (pullback.lift (C.map s).left k.left
      ((Over.w (C.map s)).trans (Over.w k).symm)) (by simp [R, Over.w k])
    have hpf : f ≫ p = C.map s := by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    have hqf : f ≫ q = k := by
      apply Over.OverMorphism.ext
      exact pullback.lift_snd _ _ _
    have : LocallyOfFiniteType A.hom := (C.admissible s).1
    have : LocallyOfFiniteType R.hom := by dsimp [R]; infer_instance
    have : QuasiCompact A.hom := (C.admissible s).2.1
    have : QuasiCompact R.hom := by dsimp [R]; infer_instance
    let G := P.pull X x n p (C.family s)
    let bR := pullFrame q n (P.free q) b
    have hG := finiteTypeAdmissible_pull PC p (C.family s) (C.admissible s)
    have hG' := finiteTypeAdmissible_of_scaled G (G.changeFrame bR) 1 (by simp) (Iso.refl _)
      (by intro W z; simp; rfl) hG
    refine ⟨R, f, G.changeFrame bR, hG', ?_⟩
    have hbR : pullFrame f n (P.free f) bR = aU := by
      rw [← hb (P.free k)]
      apply Aut.ext
      apply Iso.ext
      rw [pullFrame_hom, pullFrame_hom k]
      dsimp only [bR]
      rw [pullFrame_hom q, frameEntry_hom]
      congr 1
      ext i j
      have hh := congrArg (fun t : U ⟶ Z ↦ t.left.appTop) hqf
      change q.left.appTop ≫ f.left.appTop = k.left.appTop at hh
      exact congrArg (fun t ↦ t.hom (frameEntry Z b.asIso.hom i j)) hh
    have e₁ := pullChangeFrame (P := P) j E a
    have e₂ := familyIsoChangeFrame (C.comparison s) aU
    have e₃ := (PC.composition f p (C.family s)).some
    have e₄ := pullChangeFrame (P := P) f G bR
    rw [hbR] at e₄
    have e₃' := familyIsoChangeFrame e₃ aU
    rw [hpf] at e₃'
    exact ⟨familyIsoTrans (familyIsoSymm e₁)
      (familyIsoTrans e₂ (familyIsoTrans (familyIsoSymm e₃') e₄))⟩
  classical
  choose R f G hG iso using localData
  exact ⟨⟨C.opens, C.contains, R, f, G, hG, fun s ↦ (iso s).some⟩⟩

end Helpers

/-- **Action admissibility from pullback coherence.** For any complex scheme `X`, dimension `d`,
point `x`, rank `n`, line bundle `H`, pullback system `P` with coherence `PC`, unit-fibre
comparison `V`, variety and smoothness instances on `unitProduct X`, fibre tests `F`, and
characteristic class theory `T`, both change of frame by an automorphism of `𝒪_S^n` and scaling by
a global unit preserve admissibility (`ActionAdmissibility`), without requiring variety, smoothness,
properness, Noetherian, integrality, projectivity, positive-rank, or ampleness hypotheses on `X`.

Source: derived here. -/
public theorem actionAdmissibility_of_pullbackCoherence
    (X : ComplexScheme) (d : ℕ) (x : scalarBase ⟶ X) (n : ℕ) (H : LineBundle X.left)
    (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
    (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q) :
    ActionAdmissibility X x n P V d H D Q T.toProjectiveBundleTheory F :=
  ⟨fun _ E g ↦ frameAdmissible PC E.val g E.property,
    fun _ E a ↦ scaleAdmissible PC E.val a E.property⟩

/-- Change of frame and scaling preserve admissibility. Let $X$ be an integral, Noetherian, proper
and projective complex variety, smooth of dimension $d$, with a complex point $x$ and an ample line
bundle $H$, and let $n > 0$. Families over a complex scheme $S$ are framed rank-$n$ relative
λ-connections on $X \times S$ over $S$; admissibility (`IsAdmissible`) is taken for the given
pullback system with its coherence, unit-fibre comparison and fibre tests, and the given dualizing
complexes, proper pullbacks and characteristic class theory. Then for every complex scheme $S$ and
every admissible family $E$ over $S$, changing the frame of $E$ by an automorphism of
$\mathcal{O}_S^n$, or scaling $E$ by a unit of $\Gamma(S, \mathcal{O}_S)$, gives an admissible
family (`ActionAdmissibility`). -/
-- Retain `[IsComplexVariety X]`, `[SmoothOfRelativeDimension d X.hom]`, `[IsProper X.hom]`,
-- `[IsNoetherian X.left]`, `[IsIntegral X.left]`, `_projective`, `_rank`, and `_ample` to preserve
-- the exact retired `WantedExt` target signature; see `actionAdmissibility_of_pullbackCoherence`
-- for the general statement without those hypotheses.
@[nolint unusedArguments]
public theorem actionAdmissibility
    (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (_projective : ProjectiveSpace.IsProjective X)
    (x : scalarBase ⟶ X) (n : ℕ) (_rank : 0 < n)
    (H : LineBundle X.left) (_ample : IsAmpleLine H)
    (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
    (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q) :
    ActionAdmissibility X x n P V d H D Q T.toProjectiveBundleTheory F
    :=
  actionAdmissibility_of_pullbackCoherence X d x n H P PC V F D Q T

end WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted
