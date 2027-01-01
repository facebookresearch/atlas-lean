/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.Algebra.DualNumber
public import MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

/-!
# The tangent map at a fixed marking

We test the two dual maps on pulled-back differentials of local functions. Along a fixed
marking the derivative in the parameter direction agrees with the derivative after restriction:
on affine opens we package both derivatives as maps to dual numbers and use the universal
property of the product to check equality on the two projections.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open MathlibExt.AlgebraicGeometry.MarkedHomEvaluation
open MathlibExt.AlgebraicGeometry.MapModuliCharts
open MathlibExt.AlgebraicGeometry.MapFamilyDeformationComplexes
open MathlibExt.AlgebraicGeometry.LocalDifferentialPullbacks
open MathlibExt.AlgebraicGeometry.AlgebraicDifferentialSheaves
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.RelativeReflexiveCanonicalPowers
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.BirationalDualityReferences
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{0}} {k : Type} [Field k]

-- A local, linear property of sections can be checked on any family detecting morphisms.
private lemma section_induction (M : X.Modules) (Q : ∀ U : X.Opens, Γ(M,U) → Prop)
    (zero : ∀ U, Q U 0)
    (add : ∀ U a b, Q U a → Q U b → Q U (a + b))
    (smul : ∀ U (r : Γ(X,U)) a, Q U a → Q U (r • a))
    (loc : ∀ U a, (∀ x ∈ U, ∃ (W : X.Opens) (i : W ⟶ U), x ∈ W ∧
      Q W (M.presheaf.map i.op a)) → Q U a)
    (detect : ∀ (N : X.Modules) (g h : M ⟶ N),
      (∀ U a, (∀ (W : X.Opens) (i : W ⟶ U), Q W (M.presheaf.map i.op a)) →
        g.app U a = h.app U a) → g = h) (U : X.Opens) (a : Γ(M,U)) : Q U a := by
  let S : SheafOfModules.Submodule M := {
    obj V := {
      carrier := {b | ∀ (W : X.Opens) (i : W ⟶ V.unop), Q W (M.presheaf.map i.op b)}
      zero_mem' := fun W i ↦ by rw [map_zero]; exact zero W
      add_mem' := fun {b c} hb hc W i ↦ by rw [map_add]; exact add _ _ _ (hb W i) (hc W i)
      smul_mem' := fun r b hb W i ↦ by
        change Q W (M.presheaf.map i.op ((show Γ(X,V.unop) from r) • (show Γ(M,V.unop) from b)))
        rw [Scheme.Modules.map_smul]
        exact smul _ _ _ (hb W i) }
    map := by
      intro V W f b hb A i
      have e := hb A (i ≫ f.unop)
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at e
      exact e
    isSheaf := by
      intro V b cover W i
      apply loc
      intro x hx
      obtain ⟨A, j, hj, hxA⟩ := cover x (i.le hx)
      let B := A ⊓ W
      let p : B ⟶ A := homOfLE inf_le_left
      let q : B ⟶ W := homOfLE inf_le_right
      refine ⟨B, q, ⟨hxA, hx⟩, ?_⟩
      have e : p ≫ j = q ≫ i := Subsingleton.elim _ _
      have hh : Q B (M.presheaf.map p.op (M.presheaf.map j.op b)) := hj B p
      rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e, op_comp,
        Functor.map_comp, ConcreteCategory.comp_apply] at hh }
  let L : X.Modules := S.toSheafOfModules
  let t : L ⟶ M := S.ι
  have : Mono t := inferInstanceAs (Mono S.ι)
  have : Epi t := by
    constructor
    intro N g h e
    apply detect N g h
    intro V b hb
    exact congrArg (fun u : L ⟶ N ↦ u.app V (show Γ(L,V) from ⟨b, hb⟩)) e
  have := isIso_of_mono_of_epi t
  let b := (inv t).app U a
  have e : t.app U b = a := congrArg (fun u : M ⟶ M ↦ u.app U a) (IsIso.inv_hom_id t)
  have h : Q U (M.presheaf.map (𝟙 U).op (t.app U b)) :=
    (show S.obj (op U) from b).property U (𝟙 U)
  rw [e, op_id, M.presheaf.map_id] at h
  exact h

private lemma pullback_ext (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (g h : (Scheme.Modules.pullback f).obj M ⟶ N)
    (agree : ∀ U a, g.app (f ⁻¹ᵁ U) (localPullback f M U a) =
      h.app (f ⁻¹ᵁ U) (localPullback f M U a)) : g = h := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact Scheme.Modules.hom_ext _ _ fun U ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext (agree U))

open PresheafOfModulesOfCommRing.DifferentialsConstruction

private lemma forms_ext (V : Over (Spec (.of k))) {N : V.left.Modules}
    (g h : forms k V 1 ⟶ N)
    (agree : ∀ U a, g.app U (differential V U a) = h.app U (differential V U a)) : g = h := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 V.left.ringCatSheaf.obj)
  apply (A.homEquiv (formsPresheaf k V 1) N).injective
  apply PresheafOfModules.hom_ext
  rintro ⟨U⟩
  let E := (exteriorPower.oneEquiv Γ(V.left,U) ((differentials k V).obj (op U))).symm
  let e := E.toModuleIso
  apply (cancel_epi e.hom).mp
  apply CommRingCat.KaehlerDifferential.ext (f := (scalarMap k V).app (op U))
  exact agree U

private lemma differential_mul (V : Over (Spec (.of k))) (U : V.left.Opens)
    (a b : Γ(V.left,U)) : differential V U (a * b) =
      a • differential V U b + b • differential V U a := by
  have linear (r : Γ(V.left,U)) (x : (differentials k V).obj (op U)) :
      firstExteriorSection V U (r • x) = r • firstExteriorSection V U x := by
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 V.left.ringCatSheaf.obj)).unit.app
      (formsPresheaf k V 1)
    let E := (exteriorPower.oneEquiv Γ(V.left,U) ((differentials k V).obj (op U))).symm
    exact (congrArg (fun y ↦ (η.app (op U)).hom y) (E.map_smul r x)).trans
      ((η.app (op U)).hom.map_smul r (E x))
  unfold differential
  simp only [AddMonoidHom.comp_apply, (derivation' (scalarMap k V)).d_mul, map_add, linear]

private lemma differential_res (V : Over (Spec (.of k))) {U W : V.left.Opens} (i : W ⟶ U)
    (a : Γ(V.left,U)) :
    (forms k V 1).presheaf.map i.op (differential V U a) =
      differential V W (V.left.presheaf.map i.op a) := by
  let D := derivation' (scalarMap k V)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 V.left.ringCatSheaf.obj)).unit.app
    (formsPresheaf k V 1)
  let w (A : V.left.Opens) (x : (differentials k V).obj (op A)) :
      (formsPresheaf k V 1).obj (op A) :=
    (exteriorPower.oneEquiv Γ(V.left,A) ((differentials k V).obj (op A))).symm x
  have hw (x : (differentials k V).obj (op U)) :
      (formsPresheaf k V 1).map i.op (w U x) = w W ((differentials k V).map i.op x) := by
    unfold w
    rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.oneEquiv_symm_apply]
    exact PresheafOfModules.extPow_map_ιMulti 1 (differentials k V) i.op (fun _ ↦ x)
  refine (PresheafOfModules.naturality_apply η i.op (w U (D.d a))).symm.trans ?_
  exact congrArg (fun b ↦ (η.app (op W)).hom b)
    ((hw (D.d a)).trans (congrArg (w W) (D.d_map i.op a).symm))

open ModuleInternalHom

private abbrev value {M : X.Modules} {U : X.Opens} (φ : Γ(dual M,U)) (a : Γ(M,U)) : Γ(X,U) :=
  localHomValue X M (structureModule X) U φ a

private lemma value_res {M : X.Modules} {U W : X.Opens} (i : W ⟶ U)
    (φ : Γ(dual M,U)) (a : Γ(M,U)) :
    X.presheaf.map i.op (value φ a) =
      value ((dual M).presheaf.map i.op φ) (M.presheaf.map i.op a) := by
  let φ' : (restrFun X.presheaf U).obj M.val ⟶
      (restrFun X.presheaf U).obj (structureModule X).val := φ
  let j : Over.mk i ⟶ Over.mk (𝟙 U) := Over.homMk i
  exact (PresheafOfModules.naturality_apply φ' j.op a).symm

private lemma value_smul {M : X.Modules} {U : X.Opens} (r : Γ(X,U))
    (φ : Γ(dual M,U)) (a : Γ(M,U)) : value (r • φ) a = r * value φ a := by
  change X.presheaf.map (𝟙 U).op r * value φ a = _
  rw [op_id, X.presheaf.map_id]
  rfl

private lemma value_smul_right {M : X.Modules} {U : X.Opens} (r : Γ(X,U))
    (φ : Γ(dual M,U)) (a : Γ(M,U)) : value φ (r • a) = r * value φ a := by
  let φ' : (restrFun X.presheaf U).obj M.val ⟶
      (restrFun X.presheaf U).obj (structureModule X).val := φ
  exact (φ'.app (op (Over.mk (𝟙 U)))).hom.map_smul r a

private lemma app_res {M N : X.Modules} (g : M ⟶ N) {U W : X.Opens} (i : W ⟶ U)
    (a : Γ(M,U)) : g.app W (M.presheaf.map i.op a) = N.presheaf.map i.op (g.app U a) :=
  PresheafOfModules.naturality_apply g.val i.op a

private lemma value_ext {M N : X.Modules} (g h : N ⟶ dual M)
    (e : ∀ U (φ : Γ(N,U)) (a : Γ(M,U)), value (g.app U φ) a = value (h.app U φ) a) : g = h := by
  apply Scheme.Modules.hom_ext
  intro U
  ext φ
  apply PresheafOfModules.hom_ext
  rintro ⟨W⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have H := e W.left (N.presheaf.map W.hom.op φ) a
  rw [app_res, app_res] at H
  exact H

open Scheme.Modules (pullbackPushforwardAdjunction pullbackComp pullbackId pullbackCongr)
open MathlibExt.AlgebraicGeometry.GenericSectionMaps (localPullbackSection openSectionsIso
  topSectionHom homSection_sectionHom)

-- Compute the open-section definition via the unit of the module adjunction.
private lemma pb_res (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) {W W' : Y.Opens}
    (h : W ≤ f ⁻¹ᵁ U) (i : W' ⟶ W) (a : Γ(M,U)) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map i.op (localPullbackOn f M U W h a) =
      localPullbackOn f M U W' (i.le.trans h) a := by
  unfold localPullbackOn
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma pb_of_res (f : Y ⟶ X) (M : X.Modules) {U U' : X.Opens} (i : U' ⟶ U)
    (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U') (a : Γ(M,U)) :
    localPullbackOn f M U' W h (M.presheaf.map i.op a) =
      localPullbackOn f M U W (h.trans ((TopologicalSpace.Opens.map f.base).map i).le) a := by
  let j := (TopologicalSpace.Opens.map f.base).map i
  have e : localPullback f M U' (M.presheaf.map i.op a) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map j.op (localPullback f M U a) :=
    app_res ((pullbackPushforwardAdjunction f).unit.app M) i a
  unfold localPullbackOn
  rw [e, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma pb_map (f : Y ⟶ X) {M N : X.Modules} (g : M ⟶ N)
    (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (a : Γ(M,U)) :
    ((Scheme.Modules.pullback f).map g).app W (localPullbackOn f M U W h a) =
      localPullbackOn f N U W h (g.app U a) := by
  unfold localPullbackOn
  rw [app_res]
  exact congrArg (((Scheme.Modules.pullback f).obj N).presheaf.map (homOfLE h).op)
    (congrArg (fun u ↦ Scheme.Modules.Hom.app u U a)
      ((pullbackPushforwardAdjunction f).unit.naturality g).symm)

private lemma pb_self (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) (a : Γ(M,U)) :
    localPullbackOn f M U (f ⁻¹ᵁ U) le_rfl a = localPullback f M U a := by
  unfold localPullbackOn
  rw [show (homOfLE (le_refl (f ⁻¹ᵁ U))).op = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  rfl

private lemma pb_comp (f : Y ⟶ X) (s : Z ⟶ Y) (M : X.Modules)
    (U : X.Opens) (W : Y.Opens) (O : Z.Opens) (h : W ≤ f ⁻¹ᵁ U) (j : O ≤ s ⁻¹ᵁ W)
    (a : Γ(M,U)) :
    ((pullbackComp s f).hom.app M).app O (localPullbackOn s ((Scheme.Modules.pullback f).obj M)
      W O j (localPullbackOn f M U W h a)) =
        localPullbackOn (s ≫ f) M U O (j.trans ((TopologicalSpace.Opens.map s.base).map
          (homOfLE h)).le) a := by
  have e := unit_conjugateEquiv ((pullbackPushforwardAdjunction f).comp
    (pullbackPushforwardAdjunction s)) (pullbackPushforwardAdjunction (s ≫ f))
    (pullbackComp s f).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at e
  have e' : localPullback s ((Scheme.Modules.pullback f).obj M) _ (localPullback f M U a) =
      ((pullbackComp s f).inv.app M).app _ (localPullback (s ≫ f) M U a) :=
    congrArg (fun u ↦ Scheme.Modules.Hom.app u U a) e
  have r := pb_of_res s ((Scheme.Modules.pullback f).obj M) (homOfLE h) O j
    (localPullback f M U a)
  erw [r, localPullbackOn, app_res, e']
  have cancel := congrArg (fun u ↦ Scheme.Modules.Hom.app u ((s ≫ f) ⁻¹ᵁ U)
    (localPullback (s ≫ f) M U a)) ((pullbackComp s f).inv_hom_id_app M)
  exact congrArg (((Scheme.Modules.pullback (s ≫ f)).obj M).presheaf.map _) cancel

private lemma pb_congr {f g : Y ⟶ X} (e : f = g) (M : X.Modules)
    (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (a : Γ(M,U)) :
    ((pullbackCongr e).hom.app M).app W (localPullbackOn f M U W h a) =
      localPullbackOn g M U W (e ▸ h) a := by
  subst g
  rfl

private lemma pb_id (M : X.Modules) (U : X.Opens) (a : Γ(M,U)) :
    ((pullbackId X).hom.app M).app U (localPullbackOn (𝟙 X) M U U le_rfl a) = a := by
  have e := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction (𝟙 X))
    (pullbackId X).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at e
  erw [pb_self]
  exact congrArg (fun u ↦ Scheme.Modules.Hom.app u U a) e.symm

private lemma pb_open (M : X.Modules) (U : X.Opens) (a : Γ(M,U)) :
    (openSectionsIso (Over.mk X.toSpecΓ) M U).inv a =
      localPullbackOn U.ι M U ⊤ (by simp) a := by
  let e := Scheme.Modules.restrictFunctorIsoPullback U.ι
  let i := homOfLE (show ⊤ ≤ U.ι ⁻¹ᵁ U by simp)
  let j := homOfLE (U.ι.image_preimage_le U)
  have t : (e.hom.app M).app (U.ι ⁻¹ᵁ U) (M.presheaf.map j.op a) = localPullback U.ι M U a :=
    congrArg (fun u ↦ Scheme.Modules.Hom.app u U a)
      (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction U.ι)
        (pullbackPushforwardAdjunction U.ι) M)
  unfold localPullbackOn
  rw [← t, ← app_res]
  change _ = (e.hom.app M).app ⊤
    (M.presheaf.map (U.ι.opensFunctor.map i).op (M.presheaf.map j.op a))
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma pb_top (f : Y ⟶ X) (M : X.Modules) (a : Γ(M,⊤)) :
    (LineBundleTaskContracts.pullbackSection f (topSectionHom X M a)).app ⊤
      (1 : Γ(Y,⊤)) = localPullbackOn f M ⊤ ⊤ le_rfl a := by
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit
    (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom)
  let e : (Scheme.Modules.pullback f).obj (structureModule X) ≅ structureModule Y := e
  have t : e.hom.app ⊤ (localPullback f (structureModule X) ⊤ (1 : Γ(X,⊤))) =
      (1 : Γ(Y,⊤)) := by
    have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
    rw [Adjunction.homEquiv_unit] at h
    exact (congrArg (fun u ↦ Scheme.Modules.Hom.app (M := structureModule X)
      (N := (Scheme.Modules.pushforward f).obj (structureModule Y)) u ⊤ (1 : Γ(X,⊤))) h).trans
      (map_one f.appTop.hom)
  have ht : e.inv.app ⊤ (1 : Γ(Y,⊤)) = localPullbackOn f (structureModule X) ⊤ ⊤ le_rfl
      (1 : Γ(X,⊤)) := by
    refine (congrArg (fun z ↦ e.inv.app ⊤ z) t.symm).trans ?_
    exact (congrArg (fun u ↦ Scheme.Modules.Hom.app u ⊤
      (localPullback f (structureModule X) ⊤ (1 : Γ(X,⊤)))) e.hom_inv_id).trans
        (pb_self f _ ⊤ _).symm
  change ((Scheme.Modules.pullback f).map (topSectionHom X M a)).app ⊤
    (e.inv.app ⊤ (1 : Γ(Y,⊤))) = _
  rw [ht, pb_map]
  exact congrArg (localPullbackOn f M ⊤ ⊤ le_rfl) (homSection_sectionHom (Over.mk X.toSpecΓ) M a)

private lemma top_comp {M N : X.Modules} (a : structureModule X ⟶ M) (b : M ⟶ N) :
    ((a ≫ b).val.app (op ⊤)).hom (1 : Γ(X,⊤)) = b.app ⊤ (a.app ⊤ (1 : Γ(X,⊤))) := rfl

/-- For a scheme morphism `f : Y ⟶ X`, a module sheaf `M` on `X` and a section over an
open `U` of `X`, pulling the section back along the restricted map from an open
`W ≤ f ⁻¹ᵁ U` gives the restriction to `W` of its image under the pullback adjunction unit. -/
public lemma pb_eq (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (a : Γ(M,U)) :
    localPullbackSection f M U W h a = localPullbackOn f M U W h a := by
  let g := f.resLE U W h
  let e := openSectionsIso (Over.mk Y.toSpecΓ) ((Scheme.Modules.pullback f).obj M) W
  let w := (pullbackComp W.ι f).app M
  let v := (pullbackCongr (Scheme.Hom.resLE_comp_ι f h)).hom.app M
  let b := localPullbackOn f M U W h a
  have t := pb_comp U.ι g M U ⊤ ⊤ (by simp) (by simp) a
  have r := pb_congr (Scheme.Hom.resLE_comp_ι f h) M U ⊤
    (by rw [Scheme.Hom.resLE_comp_ι]; exact fun z _ ↦ h z.property) a
  have y := pb_comp f W.ι M U W ⊤ h (by simp) a
  have z := congrArg (fun x ↦ w.hom.app ⊤ x) (pb_open _ W b)
  have cancel : w.inv.app ⊤ (w.hom.app ⊤ (e.inv b)) = e.inv b :=
    congrArg (fun u ↦ Scheme.Modules.Hom.app u ⊤ (e.inv b)) w.hom_inv_id
  simp only [localPullbackSection, top_comp, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, pb_top, pb_open]
  have eq := (congrArg (fun x ↦ v.app ⊤ x) t).trans (r.trans (y.symm.trans z.symm))
  exact (congrArg (fun x ↦ e.hom (w.inv.app ⊤ x)) eq).trans
    ((congrArg e.hom cancel).trans (ConcreteCategory.congr_hom e.inv_hom_id b))

private lemma value_add {M : X.Modules} {U : X.Opens} (φ ψ : Γ(dual M,U)) (a : Γ(M,U)) :
    value (φ + ψ) a = value φ a + value ψ a := rfl

private lemma value_add_right {M : X.Modules} {U : X.Opens} (φ : Γ(dual M,U)) (a b : Γ(M,U)) :
    value φ (a + b) = value φ a + value φ b := by
  let φ' : (restrFun X.presheaf U).obj M.val ⟶
      (restrFun X.presheaf U).obj (structureModule X).val := φ
  exact map_add (φ'.app (op (Over.mk (𝟙 U)))).hom a b

private lemma value_zero_right {M : X.Modules} {U : X.Opens} (φ : Γ(dual M,U)) :
    value φ 0 = 0 := by
  simpa using value_smul_right 0 φ 0

private lemma dual_forms_ext (V : Over (Spec (.of k))) (f : Y ⟶ V.left) {N : Y.Modules}
    (g h : N ⟶ dual ((Scheme.Modules.pullback f).obj (forms k V 1)))
    (agree : ∀ (U : V.left.Opens) (W : Y.Opens) (i : W ≤ f ⁻¹ᵁ U) (a : Γ(V.left,U))
      (φ : Γ(N,W)), value (g.app W φ) (localPullbackOn f _ U W i (differential V U a)) =
        value (h.app W φ) (localPullbackOn f _ U W i (differential V U a))) : g = h := by
  apply value_ext
  intro W φ m
  let M := (Scheme.Modules.pullback f).obj (forms k V 1)
  let Q := fun (W : Y.Opens) (m : Γ(M,W)) ↦
    ∀ ψ : Γ(N,W), value (g.app W ψ) m = value (h.app W ψ) m
  suffices Q W m from this φ
  apply section_induction M Q
  · intro U ψ
    rw [value_zero_right, value_zero_right]
  · intro U a b ha hb ψ
    rw [value_add_right, value_add_right, ha ψ, hb ψ]
  · intro U r a ha ψ
    rw [value_smul_right, value_smul_right, ha ψ]
  · intro U a ha ψ
    apply Y.IsSheaf.section_ext
    intro y hy
    obtain ⟨T, i, hyT, he⟩ := ha y hy
    refine ⟨T, i.le, hyT, ?_⟩
    rw [value_res, value_res, ← app_res, ← app_res]
    exact he _
  · intro L p q H
    apply ((pullbackPushforwardAdjunction f).homEquiv (forms k V 1) L).injective
    apply forms_ext V
    intro U a
    apply H _ (localPullback f _ U (differential V U a))
    intro T i ψ
    exact agree U T i.le a ψ

private lemma pb_smul (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) (W : Y.Opens)
    (h : W ≤ f ⁻¹ᵁ U) (r : Γ(X,U)) (a : Γ(M,U)) :
    localPullbackOn f M U W h (r • a) = f.appLE U W h r • localPullbackOn f M U W h a := by
  have e : localPullback f M U (r • a) = f.app U r • localPullback f M U a :=
    Scheme.Modules.Hom.app_smul ((pullbackPushforwardAdjunction f).unit.app M) r a
  unfold localPullbackOn
  rw [e, Scheme.Modules.map_smul]
  rfl

private lemma pb_add (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) (W : Y.Opens)
    (h : W ≤ f ⁻¹ᵁ U) (a b : Γ(M,U)) :
    localPullbackOn f M U W h (a + b) = localPullbackOn f M U W h a +
      localPullbackOn f M U W h b := by
  have e : localPullback f M U (a + b) = localPullback f M U a + localPullback f M U b :=
    map_add (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U)).hom a b
  unfold localPullbackOn
  rw [e, map_add]

private lemma dual_eval {f : Y ⟶ X} {M : X.Modules} (D : DualPullback f M)
    (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (φ : Γ(dual M,U)) (a : Γ(M,U)) :
    value (D.comparison.hom.app W (localPullbackOn f _ U W h φ))
      (localPullbackOn f _ U W h a) = f.appLE U W h (value φ a) := by
  rw [← pb_eq, ← pb_eq]
  exact D.normalized U W h φ a

private lemma dual_eval_two_opens {f : Y ⟶ X} {M : X.Modules} (D : DualPullback f M)
    (U V : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (j : W ≤ f ⁻¹ᵁ V)
    (φ : Γ(dual M,U)) (a : Γ(M,V)) :
    value (D.comparison.hom.app W (localPullbackOn f _ U W h φ))
      (localPullbackOn f _ V W j a) = f.appLE (U ⊓ V) W (le_inf h j)
        (value ((dual M).presheaf.map (homOfLE inf_le_left).op φ)
          (M.presheaf.map (homOfLE inf_le_right).op a)) := by
  rw [← dual_eval D, pb_of_res, pb_of_res]

-- Pulling a dual section back a second time respects evaluation, also when the section
-- on the intermediate scheme is not itself a pullback.
private lemma dual_comp {f : Y ⟶ X} {s : Z ⟶ Y} {M : X.Modules} (D : DualPullback f M)
    (E : DualPullback (s ≫ f) M) (W : Y.Opens)
    (ψ : Γ((Scheme.Modules.pullback f).obj (dual M),W))
    (U : X.Opens) (h : W ≤ f ⁻¹ᵁ U) (a : Γ(M,U))
    (O : Z.Opens) (j : O ≤ s ⁻¹ᵁ W) (l : O ≤ (s ≫ f) ⁻¹ᵁ U) :
    value (E.comparison.hom.app O (((pullbackComp s f).hom.app (dual M)).app O
        (localPullbackOn s _ W O j ψ))) (localPullbackOn (s ≫ f) M U O l a) =
      s.appLE W O j (value (D.comparison.hom.app W ψ) (localPullbackOn f M U W h a)) := by
  let N := (Scheme.Modules.pullback f).obj (dual M)
  let Q := fun (W : Y.Opens) (ψ : Γ(N,W)) ↦
    ∀ (U : X.Opens) (h : W ≤ f ⁻¹ᵁ U) (a : Γ(M,U)) (O : Z.Opens) (j : O ≤ s ⁻¹ᵁ W)
      (l : O ≤ (s ≫ f) ⁻¹ᵁ U),
      value (E.comparison.hom.app O (((pullbackComp s f).hom.app (dual M)).app O
        (localPullbackOn s N W O j ψ))) (localPullbackOn (s ≫ f) M U O l a) =
        s.appLE W O j (value (D.comparison.hom.app W ψ) (localPullbackOn f M U W h a))
  suffices Q W ψ from this U h a O j l
  apply section_induction N Q
  · intro B A i b T p q
    have e : localPullbackOn s N B T p 0 = 0 := by
      simpa using pb_smul s N B T p 0 0
    have vz {K : Scheme.{0}} {L : K.Modules} {A : K.Opens} (x : Γ(L,A)) :
        value (0 : Γ(dual L,A)) x = 0 := rfl
    rw [e, map_zero, map_zero, map_zero, vz, vz, map_zero]
  · intro B x y hx hy A i b T p q
    rw [pb_add, map_add, map_add, value_add, map_add, value_add, map_add, hx A i b T p q,
      hy A i b T p q]
  · intro B r x hx A i b T p q
    rw [pb_smul, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, value_smul,
      Scheme.Modules.Hom.app_smul, value_smul, map_mul, hx A i b T p q]
  · intro B x hx A i b T p q
    apply Z.IsSheaf.section_ext
    intro z hz
    obtain ⟨B', u, hz', hu⟩ := hx (s z) (p hz)
    let T' := T ⊓ s ⁻¹ᵁ B'
    let v : T' ⟶ T := homOfLE inf_le_left
    refine ⟨T', v.le, ⟨hz, hz'⟩, ?_⟩
    have hh := hu A (u.le.trans i) b T' inf_le_right (v.le.trans q)
    rw [pb_of_res, app_res, ← pb_res f M A i u, ← value_res,
      ← CommRingCat.comp_apply, Scheme.Hom.map_appLE] at hh
    erw [value_res, ← app_res, ← app_res, pb_res s N B p v x, pb_res, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_map]
    exact hh
  · intro L g k' agree
    apply pullback_ext f
    intro A x
    apply agree
    intro B u V i b T p q
    change value (E.comparison.hom.app T (((pullbackComp s f).hom.app (dual M)).app T
      (localPullbackOn s N B T p (localPullbackOn f (dual M) A B u.le x)))) _ =
        s.appLE B T p (value (D.comparison.hom.app B (localPullbackOn f _ A B u.le x)) _)
    rw [pb_comp, dual_eval_two_opens E, dual_eval_two_opens D, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE]

-- Two derivations along the same ring map give maps to the same dual-number ring.
private def jet {A B : CommRingCat.{0}} (r : A ⟶ B) (d : A → B)
    (add : ∀ a b, d (a + b) = d a + d b)
    (mul : ∀ a b, d (a * b) = r a * d b + r b * d a) :
    A ⟶ CommRingCat.of (DualNumber B) :=
  CommRingCat.ofHom {
    toFun a := (r a, d a)
    map_one' := by
      have h : d 1 = 0 := by simpa using (mul 1 1).symm
      exact TrivSqZeroExt.ext (map_one r.hom) h
    map_zero' := by
      have h : d 0 = 0 := by simpa using (add 0 0).symm
      exact TrivSqZeroExt.ext (map_zero r.hom) h
    map_add' a b := TrivSqZeroExt.ext (map_add r.hom a b) (add a b)
    map_mul' a b := by
      refine TrivSqZeroExt.ext (map_mul r.hom a b) ?_
      change d (a * b) = r a * d b + d a * r b
      rw [mul, mul_comm (d a)] }

-- On any affine open inside the product of two affine opens, the projections detect maps
-- of section rings. This does not require that rectangles form a basis for the product.
private lemma product_ext (C T : Over (Spec (.of k))) {U : C.left.Opens} {V : T.left.Opens}
    {W : (fixedCurve C T).left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (i : W ≤ fixedSourceProjection C T ⁻¹ᵁ U)
    (j : W ≤ fixedProjection C T ⁻¹ᵁ V) {B : CommRingCat.{0}}
    (g h : Γ((fixedCurve C T).left, W) ⟶ B)
    (left : ∀ a, g ((fixedSourceProjection C T).appLE U W i a) =
      h ((fixedSourceProjection C T).appLE U W i a))
    (right : ∀ a, g ((fixedProjection C T).appLE V W j a) =
      h ((fixedProjection C T).appLE V W j a)) : g = h := by
  apply Spec.map_injective
  rw [← cancel_mono hW.fromSpec]
  apply Limits.pullback.hom_ext
  · have e : (fixedSourceProjection C T).appLE U W i ≫ g =
        (fixedSourceProjection C T).appLE U W i ≫ h := by ext a; exact left a
    rw [Category.assoc, Category.assoc, ← hU.SpecMap_appLE_fromSpec _ hW i,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, e]
  · have e : (fixedProjection C T).appLE V W j ≫ g =
        (fixedProjection C T).appLE V W j ≫ h := by ext a; exact right a
    rw [Category.assoc, Category.assoc, ← hV.SpecMap_appLE_fromSpec _ hW j,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, e]

private lemma app_section {s : X ⟶ Y} {p : Y ⟶ X} (e : s ≫ p = 𝟙 X)
    {U : X.Opens} {W : Y.Opens} {O : X.Opens} (h : W ≤ p ⁻¹ᵁ U)
    (j : O ≤ s ⁻¹ᵁ W) (i : O ⟶ U) (a : Γ(X,U)) :
    s.appLE W O j (p.appLE U W h a) = X.presheaf.map i.op a := by
  simp only [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, e]
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
  rfl

private lemma d_constant (T : Over (Spec (.of k))) {C : Scheme.{0}}
    (x : Spec (.of k) ⟶ C) {U : C.Opens} {O : T.left.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (h : O ≤ (T.hom ≫ x) ⁻¹ᵁ U) (a : Γ(C,U)) :
    differential T O ((T.hom ≫ x).appLE U O h a) = 0 := by
  let b := x.appLE U ⊤ hx a
  let e := Scheme.ΓSpecIso (.of k)
  have eq : (T.hom ≫ x).appLE U O h a = (scalarMap k T).app (op O) (e.hom b) := by
    rw [← Scheme.Hom.appLE_comp_appLE T.hom x U ⊤ O hx le_top]
    change T.hom.appLE ⊤ O le_top b = (e.inv ≫ T.hom.appTop ≫
      T.left.presheaf.map (homOfLE le_top).op) (e.hom b)
    rw [← CommRingCat.comp_apply e.hom, e.hom_inv_id_assoc]
    rfl
  rw [eq, differential_scalar]

private lemma parameter_affine (C T : Over (Spec (.of k))) (P : ProductParameterDifferential C T)
    (D : DualPullback (fixedProjection C T) (forms k T 1))
    (s : T.left ⟶ (fixedCurve C T).left) (x : Spec (.of k) ⟶ C.left)
    (es : s ≫ fixedSourceProjection C T = T.hom ≫ x) (ep : s ≫ fixedProjection C T = 𝟙 _)
    {U : C.left.Opens} {V O : T.left.Opens} {W : (fixedCurve C T).left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (i : W ≤ fixedSourceProjection C T ⁻¹ᵁ U) (j : W ≤ fixedProjection C T ⁻¹ᵁ V)
    (l : O ≤ s ⁻¹ᵁ W) (m : O ⟶ V) (φ : Γ(tangent T,V)) (a : Γ((fixedCurve C T).left,W)) :
    s.appLE W O l (value (D.comparison.hom.app W
        (localPullbackOn (fixedProjection C T) _ V W j φ))
      (P.map.app W (differential (fixedCurve C T) W a))) =
    value ((tangent T).presheaf.map m.op φ) (differential T O (s.appLE W O l a)) := by
  let Y := fixedCurve C T
  let r := s.appLE W O l
  let ψ := D.comparison.hom.app W (localPullbackOn (fixedProjection C T) _ V W j φ)
  let φ' := (tangent T).presheaf.map m.op φ
  let d (b : Γ(Y.left,W)) := r (value ψ (P.map.app W (differential Y W b)))
  let d' (b : Γ(Y.left,W)) := value φ' (differential T O (r b))
  let g := jet r d (by
    intro b c
    unfold d
    rw [map_add, map_add, value_add_right, map_add]) (by
    intro b c
    unfold d
    rw [differential_mul, map_add, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      value_add_right, value_smul_right, value_smul_right, map_add, map_mul, map_mul])
  let h := jet r d' (by
    intro b c
    unfold d'
    rw [map_add, map_add, value_add_right]) (by
    intro b c
    unfold d'
    rw [map_mul, differential_mul, value_add_right, value_smul_right, value_smul_right])
  suffices g = h from congrArg (@TrivSqZeroExt.snd Γ(T.left,O) Γ(T.left,O))
    (ConcreteCategory.congr_hom this a)
  apply product_ext C T hU hV hW i j
  · intro b
    refine TrivSqZeroExt.ext rfl ?_
    change d ((fixedSourceProjection C T).appLE U W i b) = d' _
    unfold d d' Y r
    erw [P.source_constant U W i b, value_zero_right, map_zero]
    simp only [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, es, d_constant T x hx,
      value_zero_right]
  · intro b
    refine TrivSqZeroExt.ext rfl ?_
    change d ((fixedProjection C T).appLE V W j b) = d' _
    unfold d d' Y r ψ φ'
    erw [P.parameter_identity V W j b, pb_eq, dual_eval D, app_section ep j l m,
      app_section ep j l m, value_res, differential_res]

private lemma parameter_section (C T : Over (Spec (.of k))) (P : ProductParameterDifferential C T)
    (D : DualPullback (fixedProjection C T) (forms k T 1))
    (s : T.left ⟶ (fixedCurve C T).left) (x : Spec (.of k) ⟶ C.left)
    (es : s ≫ fixedSourceProjection C T = T.hom ≫ x) (ep : s ≫ fixedProjection C T = 𝟙 _)
    (O : T.left.Opens) (W : (fixedCurve C T).left.Opens) (j : W ≤ fixedProjection C T ⁻¹ᵁ O)
    (l : O ≤ s ⁻¹ᵁ W) (φ : Γ(tangent T,O)) (a : Γ((fixedCurve C T).left,W)) :
    s.appLE W O l (value (D.comparison.hom.app W
        (localPullbackOn (fixedProjection C T) _ O W j φ))
      (P.map.app W (differential (fixedCurve C T) W a))) =
    value φ (differential T O (s.appLE W O l a)) := by
  apply T.left.IsSheaf.section_ext
  intro t ht
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := C.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x (T.hom t))) isOpen_univ
  have hx' : ⊤ ≤ x ⁻¹ᵁ U := fun z _ ↦ by rw [Subsingleton.elim z (T.hom t)]; exact hx
  obtain ⟨_, ⟨V, hV, rfl⟩, htV, hVO : V ≤ O⟩ :=
    T.left.isBasis_affineOpens.exists_subset_of_mem_open (a := t) ht O.2
  let B := W ⊓ fixedSourceProjection C T ⁻¹ᵁ U ⊓ fixedProjection C T ⁻¹ᵁ V
  have hB : s t ∈ B := by
    refine ⟨⟨l ht, ?_⟩, ?_⟩
    · change (s ≫ fixedSourceProjection C T) t ∈ U
      rw [es]
      exact hx
    · change (s ≫ fixedProjection C T) t ∈ V
      rw [ep]
      exact htV
  obtain ⟨_, ⟨A, hA, rfl⟩, htA, hAB : A ≤ B⟩ :=
    (fixedCurve C T).left.isBasis_affineOpens.exists_subset_of_mem_open hB B.2
  let R := V ⊓ s ⁻¹ᵁ A
  let i : A ⟶ W := homOfLE (hAB.trans (inf_le_left.trans inf_le_left))
  let m : R ⟶ V := homOfLE inf_le_left
  let n : V ⟶ O := homOfLE hVO
  refine ⟨R, (m ≫ n).le, ⟨htV, htA⟩, ?_⟩
  have H := parameter_affine C T P D s x es ep hU hV hA hx'
    (hAB.trans (inf_le_left.trans inf_le_right)) (hAB.trans inf_le_right) inf_le_right m
    ((tangent T).presheaf.map n.op φ) ((fixedCurve C T).left.presheaf.map i.op a)
  rw [pb_of_res, ← pb_res _ _ _ j i, app_res, ← differential_res, app_res,
    ← value_res, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, ← ConcreteCategory.comp_apply,
    ← CategoryTheory.Functor.map_comp, ← op_comp] at H
  rw [value_res, differential_res, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact H

private lemma marking_inv (C T : Over (Spec (.of k))) {n : ℕ} (P : Markings C n) (i : Fin n)
    (M : T.left.Modules) (O : T.left.Opens) (W : (fixedCurve C T).left.Opens)
    (j : W ≤ fixedProjection C T ⁻¹ᵁ O) (l : O ≤ parameterMark P i ⁻¹ᵁ W) (a : Γ(M,O)) :
    (markingPullbackBaseIso C T P i M).inv.app O a =
      localPullbackOn (parameterMark P i) _ W O l
        (localPullbackOn (fixedProjection C T) M O W j a) := by
  let e := markingPullbackBaseIso C T P i M
  let s := parameterMark (T := T) P i
  let p := fixedProjection C T
  have ep : s ≫ p = 𝟙 _ := parameterMark_projection P i
  have h : O ≤ (s ≫ p) ⁻¹ᵁ O := by rw [ep]; exact le_rfl
  have eq := pb_comp p s M O W O j l a
  have t := pb_congr ep M O O h a
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app O)).injective
  refine (congrArg (fun u ↦ Scheme.Modules.Hom.app u O a) e.inv_hom_id).trans ?_
  symm
  exact (congrArg (fun b ↦ ((pullbackId T.left).hom.app M).app O
    (((pullbackCongr ep).hom.app M).app O b)) eq).trans
      ((congrArg (fun b ↦ ((pullbackId T.left).hom.app M).app O b) t).trans (pb_id M O a))

private lemma pull_d {V T : Over (Spec (.of k))} {f : T ⟶ V} (D : PullbackDifferential V f)
    (U : V.left.Opens) (W : T.left.Opens) (h : W ≤ f.left ⁻¹ᵁ U) (a : Γ(V.left,U)) :
    D.map.app W (localPullbackOn f.left _ U W h (differential V U a)) =
      differential T W (f.left.appLE U W h a) := by
  rw [← pb_eq]
  exact D.normalized U W h a

private lemma precomp_value {M N : X.Modules} {u : M ⟶ N} (D : DualPrecomposition u)
    (W : X.Opens) (φ : Γ(dual N,W)) (a : Γ(M,W)) :
    value (D.map.app W φ) a = value φ (u.app W a) := D.normalized W φ a

/-- The actual marked universal-map restriction satisfies the Kähler chain rule. -/
public theorem markedEvaluationTangentChainRule
    {k : Type} [Field k]
    [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}] [HasDerivedTensors.{0}]
    (C V : Over (Spec (.of k))) (n : ℕ) (P : Markings C n)
    (M : FixedModel C.hom V.hom) (a : M.stack.EtaleAtlas)
    (B : DifferentialData C V P M a) (i : Fin n) :
    B.universalEvaluationTangent i = B.evaluationTangent i := by
  let s := parameterMark (T := a.U) P i
  let p := fixedProjection C a.U
  let F := M.family a.U a.point
  let d := B.universal
  let u := parameterTangent C V a.U F d.parameter d.differential d.precomposition
    d.dualParameter d.dualTarget
  have ep : s ≫ p = 𝟙 _ := parameterMark_projection P i
  have es : s ≫ fixedSourceProjection C a.U = a.U.hom ≫ P.map i := Limits.pullback.lift_fst _ _ _
  unfold DifferentialData.evaluationTangent
  rw [← cancel_mono (B.evaluationDual i).comparison.hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  apply dual_forms_ext V (s ≫ F.map)
  intro U O h b φ
  let W := F.map ⁻¹ᵁ U ⊓ p ⁻¹ᵁ O
  have j : W ≤ p ⁻¹ᵁ O := inf_le_right
  have l : O ≤ s ⁻¹ᵁ W := by
    intro t ht
    refine ⟨h ht, ?_⟩
    change (s ≫ p) t ∈ O
    rw [ep]
    exact ht
  let v := localPullbackOn p (tangent a.U) O W j φ
  let E := B.evaluationDual i
  unfold DifferentialData.universalEvaluationTangent
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [marking_inv C a.U P i _ O W j l, pb_map]
  refine (dual_comp d.dualTarget (s := s) E W (u.app W v) U inf_le_left
    (differential V U b) O l h).trans ?_
  have H : d.dualTarget.comparison.hom.app W (u.app W v) =
      d.precomposition.map.app W (d.dualParameter.comparison.hom.app W v) := by
    have e : u ≫ d.dualTarget.comparison.hom =
        d.dualParameter.comparison.hom ≫ d.precomposition.map := by
      simp only [u, parameterTangent, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun g ↦ Scheme.Modules.Hom.app g W v) e
  let ω := localPullbackOn F.map (forms k V 1) U W inf_le_left (differential V U b)
  let ψ := d.dualParameter.comparison.hom.app W v
  have A := (congrArg (fun z ↦ value z ω) H).trans
    (precomp_value d.precomposition W ψ ω)
  have A' := A.trans (congrArg (fun z ↦ value ψ (d.parameter.map.app W z))
    (pull_d d.differential U W inf_le_left b))
  refine (congrArg (fun z ↦ s.appLE W O l z) A').trans ?_
  refine (parameter_section C a.U d.parameter d.dualParameter s (P.map i) es ep O W j l φ
    (F.map.appLE U W inf_le_left b)).trans ?_
  have e := Scheme.Hom.appLE_comp_appLE s F.map U W O inf_le_left l
  refine (congrArg (fun z ↦ value φ (differential a.U O z))
    (ConcreteCategory.congr_hom e b)).trans ?_
  symm
  refine (precomp_value (B.evaluationPrecomposition i) O φ
    (localPullbackOn (s ≫ F.map) (forms k V 1) U O h (differential V U b))).trans ?_
  exact congrArg (value φ) (pull_d (B.evaluationDifferential i) U O h b)

end MathlibExt.AlgebraicGeometry.MarkedHomEvaluationDifferentials
