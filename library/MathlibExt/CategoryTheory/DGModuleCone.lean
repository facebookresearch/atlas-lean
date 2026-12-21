/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleConeShiftModels

/-!
# The cone of a map of DG modules

The mapping cone of a map `f : M ⟶ N` of right DG modules over a DG category, built pointwise
from `CochainComplex.mappingCone` of the components of `f` and carrying the diagonal action
`coneActionDegree`. The elementwise laws of `CategoryTheory.EnrichedFunctor.ofDGMap` assemble
those pointwise complexes into a DG module.

`coneAction` is the diagonal action written at an arbitrary target index, so that its
components match the indices of the cochains they are compared with; it agrees with
`coneActionDegree` at the canonical index.

Cofibrancy of the cone is not proved here, so what this module builds is a `ModuleConeModel`
and not a `CofibrantConeModel`. A blockwise lift of a map out of the cone lifts the target block
by cofibrancy of the target module and then needs a lift of a cochain of degree `-1` with a
prescribed differential, which is beyond `IsCofibrantModule`: that property concerns closed
morphisms of degree zero. Either of two pieces supplies the missing lift: a cocone or path
object for DG modules, with which a lift in degree `n` reduces to one in degree zero, or the
statement that `Hom(M, -)` carries a trivial fibration to a surjective quasi-isomorphism for
cofibrant `M`.

References: Keller, Deriving DG categories, §§2--3;
Brav--Dyckerhoff, arXiv:1606.00619v1, §§2.1/4.2.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

open _root_.CategoryTheory _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex CochainComplex.HomComplex

universe u
variable {k : Type u} [CommRing k]

/-- The diagonal cone action of a homogeneous morphism, at an arbitrary target index: the
shifted source block carries the Koszul sign, and the target block is the action on `N`. -/
def coneAction {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ) (p r r' : ℤ)
    (h : r + p = r') (a : DGHom k p x y) :
    (CochainComplex.mappingCone (moduleComponent f x)).X r ⟶
      (CochainComplex.mappingCone (moduleComponent f y)).X r' :=
  (p.negOnePow • (CochainComplex.mappingCone.fst (moduleComponent f x)).val.v r (r + 1) rfl) ≫
      (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (r + 1) (r' + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (moduleComponent f y)).v (r' + 1) r' (by omega) +
    (CochainComplex.mappingCone.snd (moduleComponent f x)).v r r (by omega) ≫
      (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r r' h ≫
      (CochainComplex.mappingCone.inr (moduleComponent f y)).f r'

/-- At the canonical target index the flexible cone action is the one the cone model fixes. -/
theorem coneAction_eq_coneActionDegree {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N)
    (x y : Cᵒᵖ) (p r : ℤ) (a : DGHom k p x y) :
    coneAction f x y p r (r + p) rfl a = coneActionDegree f x y p r a :=
  rfl

/-- The cone action of a homogeneous morphism, as a cochain between the pointwise mapping
cones. -/
def coneCochain {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ) (p : ℤ)
    (a : DGHom k p x y) :
    DGHom k p (CochainComplex.mappingCone (moduleComponent f x))
      (CochainComplex.mappingCone (moduleComponent f y)) :=
  (Cochain.mk fun r r' h => coneAction f x y p r r' h a :
    Cochain (CochainComplex.mappingCone (moduleComponent f x))
      (CochainComplex.mappingCone (moduleComponent f y)) p)

@[simp]
theorem coneCochain_v {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ)
    (p r r' : ℤ) (h : r + p = r') (a : DGHom k p x y) :
    (coneCochain f x y p a : Cochain _ _ p).v r r' h = coneAction f x y p r r' h a :=
  rfl

/-- The cone action of the identity is the identity: the two blocks recombine into the identity
of the mapping cone. -/
theorem coneCochain_dgId {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x : Cᵒᵖ) :
    coneCochain f x x 0 (dgId k x) = dgId k (CochainComplex.mappingCone (moduleComponent f x)) := by
  rw [dgId_linearHomComplex]
  refine Cochain.ext _ _ fun r r' hrr' ↦ ?_
  obtain rfl : r = r' := by omega
  rw [coneCochain_v, coneAction]
  simp only [Int.negOnePow_zero, one_smul, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex,
    Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp]
  simp [CochainComplex.mappingCone.id_X (moduleComponent f x) r (r + 1) rfl]

/-- The cone action of a composite is the composite of the cone actions: the cross terms vanish
because `inl` lands in the kernel of `snd` and `inr` in the kernel of `fst`, and the two
diagonal blocks compose by the actions on `M` and on `N`. -/
theorem coneCochain_dgComp {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y z : Cᵒᵖ)
    {p q n : ℤ} (a : DGHom k p x y) (b : DGHom k q y z) (h : p + q = n) :
    coneCochain f x z n (dgComp k a b h) =
      dgComp k (coneCochain f x y p a) (coneCochain f y z q b) h := by
  refine Cochain.ext _ _ fun r r'' hr ↦ ?_
  rw [coneCochain_v, coneAction, EnrichedFunctor.dgMap_dgComp, EnrichedFunctor.dgMap_dgComp,
    dgComp_linearHomComplex, dgComp_linearHomComplex, dgComp_linearHomComplex]
  simp only [Cochain.comp_v _ _ h r (r + p) r'' rfl (by omega),
    Cochain.comp_v _ _ h (r + 1) (r + p + 1) (r'' + 1) (by omega) (by omega),
    coneCochain_v, coneAction, Cochain.units_smul_v, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc,
    Linear.units_smul_comp, Linear.comp_units_smul,
    CochainComplex.mappingCone.inl_v_fst_v_assoc, CochainComplex.mappingCone.inl_v_snd_v_assoc,
    CochainComplex.mappingCone.inr_f_fst_v_assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc,
    Limits.zero_comp, Limits.comp_zero, add_zero]
  subst h
  simp only [Int.negOnePow_add, mul_smul]
  simp only [smul_comm (Int.negOnePow p) (Int.negOnePow q), smul_zero, zero_add, smul_add]

/-- The degreewise component of a map of DG modules is the component of its degree-zero
cochain. -/
theorem moduleComponent_f {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (z : Cᵒᵖ) (s : ℤ) :
    (moduleComponent f z).f s = (f.dgApp z : Cochain _ _ 0).v s s (add_zero s) :=
  rfl

/-- A map of DG modules commutes with the action of a homogeneous morphism, componentwise. -/
@[reassoc]
theorem moduleComponent_dgMap {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) {x y : Cᵒᵖ}
    {p : ℤ} (a : DGHom k p x y) (r r' : ℤ) (h : r + p = r') :
    (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r r' h ≫ (moduleComponent f y).f r' =
      (moduleComponent f x).f r ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r r' h := by
  have hl := dgComp_v k (M.toEnrichedFunctor.dgMap p a) (f.dgApp y) (add_zero p) r r' r' h
    (add_zero r')
  have hrr := dgComp_v k (f.dgApp x) (N.toEnrichedFunctor.dgMap p a) (zero_add p) r r r'
    (add_zero r) h
  rw [DGNatTrans.dgComp_dgMap_dgApp f a, hrr] at hl
  simpa [moduleComponent_f] using hl.symm

/-- The cone action commutes with the differential. -/
theorem coneCochain_dgDifferential {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N)
    (x y : Cᵒᵖ) (p : ℤ) (a : DGHom k p x y) :
    coneCochain f x y (p + 1) (dgDifferential k p a) =
      dgDifferential k p (coneCochain f x y p a) := by
  rw [dgDifferential_linearHomComplex]
  refine Cochain.ext _ _ fun r r' hr ↦ ?_
  obtain rfl : r' = r + p + 1 := by omega
  rw [coneCochain_v, coneAction, EnrichedFunctor.dgMap_dgDifferential,
    EnrichedFunctor.dgMap_dgDifferential, dgDifferential_linearHomComplex,
    dgDifferential_linearHomComplex,
    δ_v p (p + 1) rfl (coneCochain f x y p a) r (r + p + 1) hr (r + p) (r + 1) (by omega) rfl,
    δ_v p (p + 1) rfl _ (r + 1) (r + p + 1 + 1) (by omega) (r + p + 1) (r + 1 + 1) (by omega)
      (by omega),
    δ_v p (p + 1) rfl _ r (r + p + 1) hr (r + p) (r + 1) (by omega) rfl]
  simp only [coneCochain_v, coneAction,
    CochainComplex.mappingCone.inr_f_d,
    CochainComplex.mappingCone.d_fst_v_assoc,
    CochainComplex.mappingCone.d_snd_v_assoc, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.neg_comp, Preadditive.comp_neg,
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
    Int.negOnePow_succ, Units.neg_smul,
    Preadditive.neg_comp, Preadditive.comp_neg]
  rw [CochainComplex.mappingCone.inl_v_d (moduleComponent f y) (r + p + 1) (r + p)
    (r + p + 1 + 1) (by omega) (by omega)]
  simp only [Preadditive.comp_add,
    Preadditive.comp_neg,
    moduleComponent_dgMap_assoc, smul_smul, Int.units_mul_self, one_smul,
    smul_add, smul_neg, sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

/-- The cone action is linear in the homogeneous morphism. -/
def coneLinearMap {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ) (p : ℤ) :
    DGHom k p x y →ₗ[k] DGHom k p (CochainComplex.mappingCone (moduleComponent f x))
      (CochainComplex.mappingCone (moduleComponent f y)) where
  toFun a := coneCochain f x y p a
  map_add' a b := by
    refine Cochain.ext _ _ fun r r' hrr' ↦ ?_
    change coneAction f x y p r r' hrr' (a + b) =
      coneAction f x y p r r' hrr' a + coneAction f x y p r r' hrr' b
    have add_v {F G : CochainComplex (ModuleCat.{u} k) ℤ} (z₁ z₂ : DGHom k p F G) (s s' : ℤ)
        (hs : s + p = s') : ((z₁ + z₂ : DGHom k p F G) : Cochain F G p).v s s' hs =
          (z₁ : Cochain F G p).v s s' hs + (z₂ : Cochain F G p).v s s' hs := rfl
    simp only [coneAction, map_add, add_v, Preadditive.add_comp, Preadditive.comp_add]
    abel
  map_smul' c a := by
    refine Cochain.ext _ _ fun r r' hrr' ↦ ?_
    change coneAction f x y p r r' hrr' (c • a) = c • coneAction f x y p r r' hrr' a
    have smul_v {F G : CochainComplex (ModuleCat.{u} k) ℤ} (z : DGHom k p F G) (s s' : ℤ)
        (hs : s + p = s') : ((c • z : DGHom k p F G) : Cochain F G p).v s s' hs =
          c • (z : Cochain F G p).v s s' hs := rfl
    simp only [coneAction, map_smul, smul_v, Linear.smul_comp, Linear.comp_smul, smul_add]

/-- The cone of a map of DG modules: the pointwise mapping cone with the diagonal action. -/
def coneModule {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) : RightModule k C :=
  ⟨EnrichedFunctor.ofDGMap (fun x => CochainComplex.mappingCone (moduleComponent f x))
    (fun {x y} p => coneLinearMap f x y p)
    (fun {x y} p a => coneCochain_dgDifferential f x y p a)
    (fun x => coneCochain_dgId f x)
    (fun {x y z} {_ _ _} a b h => coneCochain_dgComp f x y z a b h)⟩

/-- The component of the cone action at the canonical index. -/
@[simp]
theorem coneModule_dgMap {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ) (p : ℤ)
    (a : DGHom k p x y) :
    ((coneModule f).toEnrichedFunctor.dgMap p a : Cochain _ _ p) = coneCochain f x y p a := by
  simp [coneModule, coneLinearMap]

/-- The component of the cone module's action. -/
theorem coneModule_dgMap_v {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ)
    (p r r' : ℤ) (h : r + p = r') (a : DGHom k p x y) :
    ((coneModule f).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r r' h =
      coneAction f x y p r r' h a := by
  rw [coneModule_dgMap, coneCochain_v]

set_option maxHeartbeats 1000000 in
-- The statement names the action of the assembled cone module, whose elaboration unfolds the
-- enriched functor built from the three elementwise laws; that exceeds the default budget.
/-- The pointwise inclusion `mappingCone.inr` is natural for the cone action. -/
theorem inr_naturality {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) {x y : Cᵒᵖ} (n : ℤ)
    (a : DGHom k n x y) :
    dgComp k (N.toEnrichedFunctor.dgMap n a)
        (Cochain.ofHom (CochainComplex.mappingCone.inr (moduleComponent f y)) : DGHom k 0 _ _)
        (add_zero n) =
      dgComp k (Cochain.ofHom (CochainComplex.mappingCone.inr (moduleComponent f x)) :
          DGHom k 0 _ _)
        ((coneModule f).toEnrichedFunctor.dgMap n a) (zero_add n) := by
  refine Cochain.ext _ _ fun r r' hrr' ↦ ?_
  rw [dgComp_v k _ _ (add_zero n) r r' r' hrr' (add_zero r'),
    dgComp_v k _ _ (zero_add n) r r r' (add_zero r) hrr', coneModule_dgMap_v, coneAction]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v,
    Preadditive.comp_add, Linear.comp_units_smul, Linear.units_smul_comp,
    CochainComplex.mappingCone.inr_f_fst_v_assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc]
  simp only [Limits.zero_comp, smul_zero, zero_add]

set_option maxHeartbeats 1000000 in
-- Same elaboration cost as `inr_naturality`: the target type names the assembled cone module.
/-- The inclusion of the target module into the cone, pointwise `mappingCone.inr`. -/
def coneInclusion {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) : N ⟶ coneModule f :=
  DGNatTrans.ofDGApp
    (fun x => (Cochain.ofHom (CochainComplex.mappingCone.inr (moduleComponent f x)) :
      DGHom k 0 _ _))
    (fun _ => (mem_dgCycles k).2 ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _)))
    (fun {_ _} n a => inr_naturality f n a)

set_option maxHeartbeats 1000000 in
-- The family's type names the action of the assembled cone module, as in `inr_naturality`.
/-- The pointwise projection `mappingCone.fst` is a natural family of degree one. -/
theorem fst_isNatural {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) :
    DGFunctor.IsNatural (F := coneModule f) (G := M) (n := 1)
      (fun x => ((CochainComplex.mappingCone.fst (moduleComponent f x)).val :
        DGHom k 1 _ _)) := by
  rw [DGFunctor.isNatural_def]
  intro x y p m a h₁ h₂
  refine Cochain.ext _ _ fun r r' hrr' ↦ ?_
  rw [dgComp_v k _ _ h₁ r (r + p) r' rfl (by omega),
    Cochain.units_smul_v, dgComp_v k _ _ h₂ r (r + 1) r' rfl (by omega),
    coneModule_dgMap_v, coneAction]
  obtain rfl : r' = r + p + 1 := by omega
  simp only [Preadditive.add_comp, Category.assoc,
    CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inr_f_fst_v,
    Linear.units_smul_comp, Limits.comp_zero, Category.comp_id,
    add_zero, smul_smul, mul_one, Int.units_mul_self, one_smul]
  rw [one_mul, Int.units_mul_self, one_smul]

set_option maxHeartbeats 1000000 in
-- Same elaboration cost as `fst_isNatural`: the type names the assembled cone module.
/-- The projection of the cone onto the source module, a morphism of degree one whose components
are the pointwise `mappingCone.fst`. It is closed: `dgDifferential_coneProjection`. -/
def coneProjection {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) :
    DGHom k 1 (coneModule f) M :=
  (DGFunctor.dgHomEquiv k (coneModule f) M 1).symm
    ⟨fun x => ((CochainComplex.mappingCone.fst (moduleComponent f x)).val : DGHom k 1 _ _),
      (DGFunctor.mem_natTransSubmodule).2 (fst_isNatural f)⟩

set_option maxHeartbeats 1000000 in
-- The statement names the assembled cone module, as in `inr_naturality`.
/-- The projection of the cone onto the source module is closed. -/
theorem dgDifferential_coneProjection {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) :
    dgDifferential k 1 (coneProjection f) = 0 := by
  refine DGFunctor.dgHom_ext k fun x ↦ ?_
  rw [DGFunctor.dgApp_dgDifferential, coneProjection,
    DGFunctor.dgApp_dgHomEquiv_symm_apply, map_zero, dgDifferential_linearHomComplex]
  exact (CochainComplex.mappingCone.fst (moduleComponent f x)).2

set_option maxHeartbeats 1000000 in
-- The fields name the action of the assembled cone module, as in `inr_naturality`.
/-- The cone of a map of DG modules, as a cone model: its values are the pointwise mapping
cones, its action is the diagonal one, and its inclusion and projection are the pointwise
`mappingCone.inr` and `mappingCone.fst`. -/
def coneModelOfMap {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) : ModuleConeModel f where
  module := coneModule f
  valueIso _ := Iso.refl _
  action_eq x y p r a := by
    simp only [Iso.refl_hom, HomologicalComplex.id_f, Category.comp_id]
    exact coneModule_dgMap_v f x y p r (r + p) rfl a
  inclusion := coneInclusion f
  inclusion_eq x r := by
    simp only [Iso.refl_hom, HomologicalComplex.id_f, Category.comp_id]
    rw [moduleComponent_f, coneInclusion, DGNatTrans.dgApp_ofDGApp]
    rfl
  projection := coneProjection f
  projection_closed := dgDifferential_coneProjection f
  projection_eq x r := by
    simp only [Iso.refl_hom, HomologicalComplex.id_f, Category.id_comp]
    rw [coneProjection, DGFunctor.dgApp_dgHomEquiv_symm_apply]

end MathlibExt.CategoryTheory.DGModuleConeShiftModels

end
