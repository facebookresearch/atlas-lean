/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts.Action
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.PrimitiveCriterion
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ColimitModule
import Mathlib.Algebra.Module.Shrink

/-!
# Projectivity against large trivial fibrations

For a map from the lifted module into the base of a large trivial fibration, pull back
inside a small stable family of coefficients. The first projection is a small trivial
fibration. A module section gives the desired lift by taking its second coordinates.
-/

noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGModuleHomogeneousMaps
open MathlibExt.CategoryTheory.DGModuleConeShiftModels MathlibExt.CategoryTheory.DGModuleColimits
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels

namespace MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts

universe u

variable {k : Type u} [CommRing k] {C : CochainLiftModel k} {T : DGCat k} {M : RightModule k T}
  {N P : RightModule (LargeScalar k) (liftedDGCategory C T)} {p : N ⟶ P} {f : liftModule C M ⟶ P}
  (S : SmallFamily C M p (fun x ↦ moduleComponent f (index C x)))

private abbrev atTest {A B : RightModule (LargeScalar k) (liftedDGCategory C T)}
    (g : A ⟶ B) (x : Tᵒᵖ) := moduleComponent g (index C x)

private def pairs (x : Tᵒᵖ) (i : ℤ) : Submodule k (Fiber M x i × S.piece x i) where
  carrier := {v | (atTest p x).f i v.2.val = (atTest f x).f i (ULift.up v.1)}
  zero_mem' := (map_zero ((atTest p x).f i).hom).trans (map_zero ((atTest f x).f i).hom).symm
  add_mem' := by
    intro v w hv hw
    exact (((atTest p x).f i).hom.map_add v.2.val w.2.val).trans ((congrArg₂ (· + ·) hv hw).trans
      (((atTest f x).f i).hom.map_add (ULift.up v.1) (ULift.up w.1)).symm)
  smul_mem' := by
    intro c v hv
    exact (((atTest p x).f i).hom.map_smul (ULift.up c) v.2.val).trans
      ((congrArg (ULift.up c • ·) hv).trans
        (((atTest f x).f i).hom.map_smul (ULift.up c) (ULift.up v.1)).symm)

private instance instSmallPairs (x : Tᵒᵖ) (i : ℤ) : Small.{u} (pairs S x i) := by
  have := S.small x i
  unfold pairs
  infer_instance

private abbrev Term (x : Tᵒᵖ) (i : ℤ) := Shrink.{u} (pairs S x i)

private def coord (x : Tᵒᵖ) (i : ℤ) : Term S x i ≃ₗ[k] pairs S x i :=
  Shrink.linearEquiv k _

private def first (x : Tᵒᵖ) (i : ℤ) : Term S x i →ₗ[k] Fiber M x i :=
  (LinearMap.fst k _ _).comp ((pairs S x i).subtype.comp (coord S x i).toLinearMap)

private def second (x : Tᵒᵖ) (i : ℤ) : Term S x i →ₗ[k] restricted C N x i :=
  (S.piece x i).subtype.comp ((LinearMap.snd k _ _).comp
    ((pairs S x i).subtype.comp (coord S x i).toLinearMap))

variable {x y z : Tᵒᵖ} {i j l n m r : ℤ}

private theorem joint {v w : Term S x i} (h : first S x i v = first S x i w)
    (e : second S x i v = second S x i w) : v = w :=
  (coord S x i).injective (Subtype.ext (Prod.ext h (Subtype.ext e)))

private theorem condition (v : Term S x i) :
    (atTest p x).f i (second S x i v) = (atTest f x).f i (ULift.up (first S x i v)) :=
  (coord S x i v).property

private def diffPair (x : Tᵒᵖ) (i : ℤ) : pairs S x i →ₗ[k] pairs S x (i + 1) where
  toFun v := ⟨((M.toEnrichedFunctor.obj x).d i (i + 1) v.1.1,
    ⟨(N.toEnrichedFunctor.obj (index C x)).d i (i + 1) v.1.2.val, S.diff v.1.2.property⟩), by
      exact (CategoryTheory.congr_fun ((atTest p x).comm i (i + 1)) v.1.2.val).symm.trans
        ((congrArg ((P.toEnrichedFunctor.obj (index C x)).d i (i + 1)) v.property).trans
          (CategoryTheory.congr_fun ((atTest f x).comm i (i + 1)) (ULift.up v.1.1)))⟩
  map_add' v w := Subtype.ext (Prod.ext (map_add _ _ _) (Subtype.ext (map_add _ _ _)))
  map_smul' c v := Subtype.ext (Prod.ext (map_smul _ _ _) (Subtype.ext
    (((N.toEnrichedFunctor.obj (index C x)).d i (i + 1)).hom.map_smul (ULift.up c) v.1.2.val)))

private def actionPair (a : DGHom k n x y) (e : i + n = j) :
    pairs S x i →ₗ[k] pairs S y j where
  toFun v := ⟨(act M a e v.1.1, ⟨act N (x := index C x) (y := index C y) (ULift.up a) e v.1.2.val,
    S.action a e v.1.2.property⟩), by
      have h := moduleComponent_act p (x := index C x) (y := index C y) (p := n)
        (ULift.up a) e v.1.2.val
      refine h.trans ((congrArg (act P (x := index C x) (y := index C y) (ULift.up a) e)
        v.property).trans ?_)
      exact (moduleComponent_act f (x := index C x) (y := index C y) (p := n)
        (ULift.up a) e (ULift.up v.1.1)).symm.trans
        (congrArg ((atTest f y).f j) (liftModule_act C M a e v.1.1))⟩
  map_add' v w := Subtype.ext (Prod.ext (map_add _ _ _) (Subtype.ext (map_add _ _ _)))
  map_smul' c v := Subtype.ext (Prod.ext (map_smul _ _ _) (Subtype.ext
    (map_smul (act N (x := index C x) (y := index C y) (ULift.up a) e) (ULift.up c) v.1.2.val)))

private def diff (x : Tᵒᵖ) (i : ℤ) : Term S x i →ₗ[k] Term S x (i + 1) :=
  (coord S x (i + 1)).symm.toLinearMap.comp ((diffPair S x i).comp (coord S x i).toLinearMap)

private def action (a : DGHom k n x y) (e : i + n = j) : Term S x i →ₗ[k] Term S y j :=
  (coord S y j).symm.toLinearMap.comp ((actionPair S a e).comp (coord S x i).toLinearMap)

private theorem first_diff (v : Term S x i) :
    first S x (i + 1) (diff S x i v) = (M.toEnrichedFunctor.obj x).d i (i + 1) (first S x i v) :=
  congrArg (fun t : pairs S x (i + 1) ↦ t.1.1)
    ((coord S x (i + 1)).apply_symm_apply (diffPair S x i (coord S x i v)))

private theorem second_diff (v : Term S x i) : second S x (i + 1) (diff S x i v) =
    (N.toEnrichedFunctor.obj (index C x)).d i (i + 1) (second S x i v) :=
  congrArg (fun t : pairs S x (i + 1) ↦ t.1.2.val)
    ((coord S x (i + 1)).apply_symm_apply (diffPair S x i (coord S x i v)))

private theorem first_action (a : DGHom k n x y) (e : i + n = j) (v : Term S x i) :
    first S y j (action S a e v) = act M a e (first S x i v) :=
  congrArg (fun t : pairs S y j ↦ t.1.1)
    ((coord S y j).apply_symm_apply (actionPair S a e (coord S x i v)))

private theorem second_action (a : DGHom k n x y) (e : i + n = j) (v : Term S x i) :
    second S y j (action S a e v) =
      act N (x := index C x) (y := index C y) (ULift.up a) e (second S x i v) :=
  congrArg (fun t : pairs S y j ↦ t.1.2.val)
    ((coord S y j).apply_symm_apply (actionPair S a e (coord S x i v)))

private def complex (x : Tᵒᵖ) : Cochains k :=
  CochainComplex.of (fun i ↦ ModuleCat.of k (Term S x i))
    (fun i ↦ ModuleCat.ofHom (diff S x i)) (by
      intro i
      refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
      change diff S x (i + 1) (diff S x i v) = 0
      apply joint S
      · rw [first_diff, first_diff, map_zero, ← ModuleCat.comp_apply,
          HomologicalComplex.d_comp_d]
        rfl
      · rw [second_diff, second_diff, map_zero]
        exact CategoryTheory.congr_fun ((N.toEnrichedFunctor.obj (index C x)).d_comp_d
          i (i + 1) (i + 1 + 1)) (second S x i v))

private theorem complex_d (x : Tᵒᵖ) (i : ℤ) :
    (complex S x).d i (i + 1) = ModuleCat.ofHom (diff S x i) :=
  CochainComplex.of_d (fun j ↦ ModuleCat.of k (Term S x j))
    (fun j ↦ ModuleCat.ofHom (diff S x j)) i

private def actionMap (n : ℤ) : DGHom k n x y →ₗ[k] DGHom k n (complex S x) (complex S y) where
  toFun a := Cochain.mk fun i j e ↦ ModuleCat.ofHom (action S a e)
  map_add' a b := by
    refine Cochain.ext _ _ fun i j e ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    change action S (a + b) e v = action S a e v + action S b e v
    apply joint S
    · erw [map_add, first_action, first_action, first_action]
      exact act_add a b e _
    · erw [map_add, second_action, second_action, second_action]
      exact act_add (M := N) (x := index C x) (y := index C y) (p := n)
        (ULift.up a) (ULift.up b) e _
  map_smul' c a := by
    refine Cochain.ext _ _ fun i j e ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    change action S (c • a) e v = c • action S a e v
    apply joint S
    · erw [map_smul, first_action, first_action]
      exact act_smul c a e _
    · erw [map_smul, second_action, second_action]
      exact act_smul (M := N) (x := index C x) (y := index C y) (p := n)
        (ULift.up c) (ULift.up a) e _

private theorem action_d (a : DGHom k n x y) (e : i + n = j) (v : Term S x i) :
    action S (dgDifferential k n a) (show i + (n + 1) = j + 1 by omega) v =
      diff S y j (action S a e v) + (n + 1).negOnePow •
        action S a (show i + 1 + n = j + 1 by omega) (diff S x i v) := by
  apply joint S
  · rw [map_add, map_zsmul_unit, first_diff, first_action, first_action, first_action, first_diff]
    exact StablePart.act_d a e _
  · rw [map_add, map_zsmul_unit, second_diff, second_action, second_action, second_action,
      second_diff]
    exact StablePart.act_d (M := N) (x := index C x) (y := index C y) (p := n) (ULift.up a) e _

private theorem action_comp (a : DGHom k n x y) (b : DGHom k m y z) (e : n + m = r)
    (h : i + n = j) (g : j + m = l) (v : Term S x i) :
    action S (dgComp k a b e) (show i + r = l by omega) v =
      (n * m).negOnePow • action S b g (action S a h v) := by
  apply joint S
  · rw [map_zsmul_unit, first_action, first_action, first_action]
    exact StablePart.act_comp a b e h g _
  · rw [map_zsmul_unit, second_action, second_action, second_action, ← index_comp C a b e]
    exact StablePart.act_comp (M := N) (x := index C x) (y := index C y) (z := index C z)
      (p := n) (q := m) (ULift.up a) (ULift.up b) e h g _

private def pullbackModule : RightModule k T := by
  refine ⟨EnrichedFunctor.ofDGMap (complex S) (fun {_ _} ↦ actionMap S) ?_ ?_ ?_⟩
  · intro x y n a
    rw [dgDifferential_linearHomComplex]
    refine Cochain.ext _ _ fun i j e ↦ ?_
    obtain rfl : j = i + n + 1 := by omega
    rw [δ_v _ _ rfl _ i (i + n + 1) e (i + n) (i + 1) (by omega) rfl, complex_d, complex_d]
    exact ModuleCat.hom_ext (LinearMap.ext (action_d S a (i := i) rfl))
  · intro x
    rw [dgId_linearHomComplex]
    refine Cochain.ext₀ _ _ fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    change action S (dgId k x) (add_zero i) v = v
    apply joint S
    · erw [first_action, act_id]
    · erw [second_action, ← index_id C x, act_id]
  · intro x y z n m r a b e
    refine Cochain.ext _ _ fun i j h ↦ ?_
    rw [dgComp_v k _ _ e i (i + n) j rfl (by omega)]
    exact ModuleCat.hom_ext (LinearMap.ext (action_comp S a b e (i := i) rfl (l := j) (by omega)))

private theorem pullback_act (a : DGHom k n x y) (e : i + n = j) (v : Term S x i) :
    act (pullbackModule S) a e v = action S a e v := by
  unfold act pullbackModule
  generalize_proofs
  rw [EnrichedFunctor.dgMap_ofDGMap] <;> first | assumption | rfl

private def projectAt (x : Tᵒᵖ) : complex S x ⟶ M.toEnrichedFunctor.obj x :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (first S x i)) (by
    intro i
    rw [complex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun v ↦ (first_diff S v).symm))

private theorem project_compatible : MapCompatible (pullbackModule S) M (projectAt S) := by
  intro x y n a i j e
  refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  change first S y j (act (pullbackModule S) a e v) = act M a e (first S x i v)
  erw [pullback_act, first_action]

private def project : pullbackModule S ⟶ M := ofPointwise (projectAt S) (project_compatible S)

private theorem project_component (x : Tᵒᵖ) : moduleComponent (project S) x = projectAt S x :=
  ofPointwise_component (M := pullbackModule S) (N := M) (projectAt S) (project_compatible S) x

private theorem project_trivial : IsModuleTrivialFibration (project S) := by
  intro x
  rw [project_component, and_comm]
  apply CochainComplex.surjective_quasiIso_of_primitive_lift
  intro i z hz b hb
  erw [complex_d S x (i + 1)] at hz
  erw [complex_d S x i]
  change diff S x (i + 1) z = 0 at hz
  change first S x (i + 1) z = _ at hb
  have hd : (N.toEnrichedFunctor.obj (index C x)).d (i + 1) (i + 2) (second S x (i + 1) z) = 0 := by
    rw [show i + 2 = i + 1 + 1 by omega]
    exact (second_diff S (x := x) (i := i + 1) z).symm.trans
      ((congrArg (second S x (i + 1 + 1)) hz).trans (map_zero _))
  have he := condition S (x := x) (i := i + 1) z
  rw [hb] at he
  obtain ⟨w, hw, dw, pw⟩ := S.primitive x i b (second S x (i + 1) z)
    (coord S x (i + 1) z).1.2.property hd
    (he.trans (CategoryTheory.congr_fun ((atTest f x).comm i (i + 1)) (ULift.up b)).symm)
  let t : pairs S x i := ⟨(b, ⟨w, hw⟩), pw⟩
  let v := (coord S x i).symm t
  have hv : first S x i v = b := congrArg (fun a : pairs S x i ↦ a.1.1)
    ((coord S x i).apply_symm_apply t)
  have hv' : second S x i v = w := congrArg (fun a : pairs S x i ↦ a.1.2.val)
    ((coord S x i).apply_symm_apply t)
  refine ⟨v, ?_, hv⟩
  change diff S x i v = z
  apply joint S
  · rw [first_diff, hv, hb]
  · rw [second_diff, hv', dw]

variable (s : M ⟶ pullbackModule S)

private def liftAt (X : (liftedDGCategory C T)ᵒᵖ) (i : ℤ) :
    Fiber (liftModule C M) X i →ₗ[LargeScalar k] Fiber N X i := by
  let x := original C X
  let g := (second S x i).comp ((moduleComponent s x).f i).hom
  exact {
    toFun := fun v ↦ g v.down
    map_add' := fun v w ↦ g.map_add v.down w.down
    map_smul' := fun c v ↦ g.map_smul c.down v.down }

private def liftChain (X : (liftedDGCategory C T)ᵒᵖ) :
    (liftModule C M).toEnrichedFunctor.obj X ⟶ N.toEnrichedFunctor.obj X :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom (liftAt S s X i)) (by
    intro i
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    let x := original C X
    let b : Fiber M x i := v.down
    have h := (moduleComponent s x).comm i (i + 1)
    erw [complex_d S x i] at h
    exact (second_diff S (x := x) (i := i) ((moduleComponent s x).f i b)).symm.trans
      (congrArg (second S x (i + 1)) (CategoryTheory.congr_fun h b)))

private theorem lift_compatible : MapCompatible (liftModule C M) N (liftChain S s) := by
  intro X Y n a i j e
  refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  let x := original C X
  let y := original C Y
  let b : Fiber M x i := v.down
  let t : DGHom k n x y := a.down
  have h := moduleComponent_act s t e b
  erw [pullback_act S t e] at h
  exact (congrArg (liftAt S s Y j) (liftModule_act C M t e b)).trans
    ((congrArg (second S y j) h).trans (second_action S t e ((moduleComponent s x).f i b)))

private theorem factor (hs : s ≫ project S = 𝟙 M) :
    ofPointwise (M := liftModule C M) (N := N) (liftChain S s) (lift_compatible S s) ≫ p = f := by
  apply module_hom_ext
  intro X i
  rw [moduleComponent_comp, ofPointwise_component]
  refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
  let x := original C X
  let b : Fiber M x i := v.down
  have h := congrArg (fun g : M ⟶ M ↦ moduleComponent g x) hs
  rw [moduleComponent_comp, project_component, component_id] at h
  have hb : first S x i ((moduleComponent s x).f i b) = b :=
    CategoryTheory.congr_fun (HomologicalComplex.congr_hom h i) b
  exact (condition S (x := x) (i := i) ((moduleComponent s x).f i b)).trans
    (congrArg (fun t ↦ (atTest f x).f i (ULift.up t)) hb)

/-- The native coefficient lift of a projectively cofibrant right DG module lifts against
all componentwise surjective quasi-isomorphisms in the larger module category. -/
public theorem liftModule_cofibrant (C : CochainLiftModel k) (h : IsCofibrantModule M) :
    IsCofibrantModule (liftModule C M) := by
  intro N P p hp f
  obtain ⟨S⟩ := nonempty_smallFamily C M p (fun x ↦ moduleComponent f (index C x)) hp
  obtain ⟨s, hs⟩ := h (pullbackModule S) M (project S) (project_trivial S) (𝟙 M)
  exact ⟨_, factor S s hs⟩

end MathlibExt.AlgebraicGeometry.NativeLargeModuleLifts
