/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleAcyclicHom
import MathlibExt.CategoryTheory.DGModuleShift
import MathlibExt.CategoryTheory.DGPerfectExtension.AttachmentLifts
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# Lifting homogeneous maps of right DG modules

Over a commutative ring, let `M` be a cofibrant right DG module and let `f : N ⟶ V`
be a trivial fibration. A degree-`n` map `a` from `M` to `V` admits a lift to `N` with
differential `b` whenever `b` is closed of degree `n + 1` and projects to the differential
of `a`. We lift the pair through the map of shifted cones induced by `f`.
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleAcyclicHom
open CochainComplex CochainComplex.HomComplex

universe u

noncomputable section

namespace MathlibExt.CategoryTheory.DGModuleCochain

variable {k : Type u} [CommRing k] {C : DGCat k} {M N V : RightModule k C}
variable {n p : ℤ} {x y : Cᵒᵖ}

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-- Over a commutative ring, evaluate a degree-`n` map of right DG modules at `x`
from degree `r` to degree `s`, where `r + n = s`. -/
def component (x : Cᵒᵖ) (r s : ℤ) (h : r + n = s) : DGHom k n M N →ₗ[k]
    ((M.toEnrichedFunctor.obj x).X r ⟶ (N.toEnrichedFunctor.obj x).X s) where
  toFun a := (DGFunctor.dgApp k n x a : Cochain _ _ n).v r s h
  map_add' a b := by rw [map_add]; rfl
  map_smul' t a := by rw [map_smul]; rfl

/-- For a homogeneous right DG module map of degree `n` and `r + n = s`, evaluation
at `x` followed by taking the `(r,s)` component is the linear map `component x r s h`. -/
theorem component_apply (a : DGHom k n M N) (x : Cᵒᵖ) (r s : ℤ) (h : r + n = s) :
    component x r s h a = (DGFunctor.dgApp k n x a : Cochain _ _ n).v r s h := rfl

/-- In degrees `r` and `s = r + n`, postcomposing a degree-`n` map by a module morphism
postcomposes its component by the morphism in degree `s`. -/
theorem component_post (a : DGHom k n M N) (f : N ⟶ V) (x : Cᵒᵖ) (r s : ℤ) (h : r + n = s) :
    component x r s h (dgComp k a (moduleCycle f) (add_zero n)) =
      component x r s h a ≫ (moduleComponent f x).f s := by
  rw [moduleComponent_f_eq]
  simpa only [component_apply, mul_zero, Int.negOnePow_zero, one_smul] using
    dgComp_app_v a (moduleCycle f) (add_zero n) x r s s h (add_zero s)

/-- In degrees `r` and `s = r + n`, precomposing a degree-`n` map by a module morphism
precomposes its component by the morphism in degree `r`. -/
theorem component_pre (f : M ⟶ N) (a : DGHom k n N V) (x : Cᵒᵖ) (r s : ℤ) (h : r + n = s) :
    component x r s h (dgComp k (moduleCycle f) a (zero_add n)) =
      (moduleComponent f x).f r ≫ component x r s h a := by
  rw [moduleComponent_f_eq]
  simpa only [component_apply, zero_mul, Int.negOnePow_zero, one_smul] using
    dgComp_app_v (moduleCycle f) a (zero_add n) x r r s (add_zero r) h

/-- Right DG module morphisms are equal if their components agree at every object and degree. -/
theorem map_ext {f g : M ⟶ N}
    (h : ∀ x r, (moduleComponent f x).f r = (moduleComponent g x).f r) : f = g := by
  apply (DGFunctor.homEquivDGCycles k M N).injective
  apply Subtype.ext
  change moduleCycle f = moduleCycle g
  refine hom_ext_v fun x r s hrs => ?_
  obtain rfl : s = r := by omega
  rw [← moduleComponent_f_eq, ← moduleComponent_f_eq, h]

/-- Assemble a module morphism from degreewise maps commuting with the action and differential. -/
def ofMaps (v : ∀ x r, (M.toEnrichedFunctor.obj x).X r ⟶ (N.toEnrichedFunctor.obj x).X r)
    (nat : ∀ ⦃x y : Cᵒᵖ⦄ (p : ℤ) (f : DGHom k p x y) (r s : ℤ) (h : r + p = s),
      (M.toEnrichedFunctor.dgMap p f : Cochain _ _ p).v r s h ≫ v y s =
        v x r ≫ (N.toEnrichedFunctor.dgMap p f : Cochain _ _ p).v r s h)
    (comm : ∀ x r, v x r ≫ (N.toEnrichedFunctor.obj x).d r (r + 1) =
      (M.toEnrichedFunctor.obj x).d r (r + 1) ≫ v x (r + 1)) : M ⟶ N := by
  let a (x : Cᵒᵖ) : M.toEnrichedFunctor.obj x ⟶ N.toEnrichedFunctor.obj x :=
    { f := v x
      comm' := by
        intro i j h
        obtain rfl : j = i + 1 := h.symm
        exact comm x i }
  refine DGNatTrans.ofDGApp (fun x => (Cochain.ofHom (a x) : DGHom k 0 _ _))
    (fun x => (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans
      (δ_ofHom _))) ?_
  intro x y p f
  refine Cochain.ext _ _ fun r s h => ?_
  rw [dgComp_v k _ _ (add_zero p) r s s h (add_zero s),
    dgComp_v k _ _ (zero_add p) r r s (add_zero r) h, mul_zero, zero_mul,
    Int.negOnePow_zero, one_smul, one_smul]
  exact nat p f r s h

/-- For degreewise maps commuting with every homogeneous action and with the differential,
the resulting module morphism has the given components in every degree. -/
theorem ofMaps_f (v : ∀ x r, (M.toEnrichedFunctor.obj x).X r ⟶ (N.toEnrichedFunctor.obj x).X r)
    (nat comm) (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (ofMaps (M := M) (N := N) v nat comm) x).f r = v x r := by
  rw [moduleComponent_f, ofMaps, DGNatTrans.dgApp_ofDGApp]
  · rfl
  · intro x y p f
    refine Cochain.ext _ _ fun r s h => ?_
    rw [dgComp_v k _ _ (add_zero p) r s s h (add_zero s),
      dgComp_v k _ _ (zero_add p) r r s (add_zero r) h, mul_zero, zero_mul,
      Int.negOnePow_zero, one_smul, one_smul]
    exact nat p f r s h

end

private abbrev disk (f : N ⟶ V) (n : ℤ) : RightModule k C :=
  ⟨(coneModule f).toEnrichedFunctor.comp (Cochains k) (shiftCochains n)⟩

private abbrev first (f : N ⟶ V) (x : Cᵒᵖ) (r : ℤ) :=
  (mappingCone.fst (moduleComponent f x)).1.v r (r + 1) rfl

private abbrev second (f : N ⟶ V) (x : Cᵒᵖ) (r : ℤ) :=
  (mappingCone.snd (moduleComponent f x)).v r r (add_zero r)

private theorem disk_action (f : N ⟶ V) (n : ℤ) (a : DGHom k p x y) (r s : ℤ)
    (h : r + p = s) :
    ((disk f n).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h =
      (n * p).negOnePow • coneAction f x y p (r + n) (s + n) (by omega) a := by
  unfold disk
  dsimp only
  rw [shiftCochains_map, Cochain.units_smul_v, Cochain.shift_v', coneModule_dgMap_v]

private theorem disk_first (f : N ⟶ V) (n : ℤ) (a : DGHom k p x y) (r s : ℤ)
    (h : r + p = s) :
    ((disk f n).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫ first f y (s + n) =
      (p * (n + 1)).negOnePow • (first f x (r + n) ≫
        (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (r + n + 1) (s + n + 1) (by omega)) := by
  rw [disk_action]
  simp only [first, coneAction, Linear.units_smul_comp, Preadditive.add_comp, Category.assoc,
    mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, comp_zero, Category.comp_id, add_zero,
    mul_add, mul_one, mul_comm p n, Int.negOnePow_add, mul_smul]

private theorem disk_second (f : N ⟶ V) (n : ℤ) (a : DGHom k p x y) (r s : ℤ)
    (h : r + p = s) :
    ((disk f n).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r s h ≫ second f y (s + n) =
      (p * n).negOnePow • (second f x (r + n) ≫
        (V.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (r + n) (s + n) (by omega)) := by
  rw [disk_action]
  simp only [second, coneAction, Linear.units_smul_comp, Preadditive.add_comp, Category.assoc,
    mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, comp_zero, Category.comp_id,
    smul_zero, zero_add, mul_comm p n]

private def pair (f : N ⟶ V) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (x : Cᵒᵖ) (r : ℤ) :
    (M.toEnrichedFunctor.obj x).X r ⟶ ((disk f n).toEnrichedFunctor.obj x).X r :=
  -(component x r (r + n + 1) (by omega) b ≫
    (mappingCone.inl (moduleComponent f x)).v (r + n + 1) (r + n) (by omega)) +
    component x r (r + n) rfl a ≫ (mappingCone.inr (moduleComponent f x)).f (r + n)

private lemma pair_first (f : N ⟶ V) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (x : Cᵒᵖ) (r : ℤ) : pair f a b x r ≫ first f x (r + n) =
      -component x r (r + n + 1) (by omega) b := by
  simp only [pair, first, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
    mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, comp_zero, Category.comp_id, add_zero]

private lemma pair_second (f : N ⟶ V) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (x : Cᵒᵖ) (r : ℤ) : pair f a b x r ≫ second f x (r + n) = component x r (r + n) rfl a := by
  simp only [pair, second, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
    mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, comp_zero, Category.comp_id,
    neg_zero, zero_add]

private lemma pair_natural (f : N ⟶ V) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (g : DGHom k p x y) (r s : ℤ) (h : r + p = s) :
    (M.toEnrichedFunctor.dgMap p g : Cochain _ _ p).v r s h ≫ pair f a b y s =
      pair f a b x r ≫ ((disk f n).toEnrichedFunctor.dgMap p g : Cochain _ _ p).v r s h := by
  apply mappingCone.ext_to (moduleComponent f y) (s + n) _ rfl
  · change _ ≫ first f y (s + n) = _ ≫ first f y (s + n)
    rw [Category.assoc, pair_first, Category.assoc, disk_first, Linear.comp_units_smul,
      ← Category.assoc, pair_first, Preadditive.neg_comp, smul_neg, Preadditive.comp_neg]
    exact congrArg Neg.neg (natural_v b x y p g r s (r + n + 1) (s + n + 1) h
      (by omega) (by omega) (by omega))
  · change _ ≫ second f y (s + n) = _ ≫ second f y (s + n)
    rw [Category.assoc, pair_second, Category.assoc, disk_second, Linear.comp_units_smul,
      ← Category.assoc, pair_second]
    exact natural_v a x y p g r s (r + n) (s + n) h rfl rfl (by omega)

private lemma pair_first' (f : N ⟶ V) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (x : Cᵒᵖ) (r t : ℤ) (h : r + n + 1 = t) :
    pair f a b x r ≫ (mappingCone.fst (moduleComponent f x)).1.v (r + n) t h =
      -component x r t (by omega) b := by
  subst t
  exact pair_first f a b x r

private lemma disk_d (f : N ⟶ V) (n : ℤ) (x : Cᵒᵖ) (r : ℤ) :
    ((disk f n).toEnrichedFunctor.obj x).d r (r + 1) =
      n.negOnePow • (mappingCone (moduleComponent f x)).d (r + n) (r + 1 + n) := by
  exact shiftFunctor_obj_d' (mappingCone (moduleComponent f x)) n r (r + 1)

private lemma pair_comm (f : N ⟶ V) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (ha : dgDifferential k n a = dgComp k b (moduleCycle f) (add_zero _))
    (hb : dgDifferential k (n + 1) b = 0) (x : Cᵒᵖ) (r : ℤ) :
    pair f a b x r ≫ ((disk f n).toEnrichedFunctor.obj x).d r (r + 1) =
      (M.toEnrichedFunctor.obj x).d r (r + 1) ≫ pair f a b x (r + 1) := by
  apply mappingCone.ext_to (moduleComponent f x) (r + 1 + n) _ rfl
  · have e := congrArg (component (M := M) (N := N) (n := n + 1 + 1) x r (r + 1 + n + 1)
      (by omega)) hb
    rw [component_apply, dgDifferential_v b x r _ (r + 1 + n) (r + 1) (by omega) (by omega) rfl,
      ← component_apply, ← component_apply, map_zero,
      Int.negOnePow_succ, Int.negOnePow_succ, neg_neg] at e
    change _ ≫ first f x (r + 1 + n) = _ ≫ first f x (r + 1 + n)
    rw [Category.assoc, disk_d, Linear.units_smul_comp, first,
      mappingCone.d_fst_v _ (r + n) _ _ (by omega) rfl, Linear.comp_units_smul,
      Preadditive.comp_neg, ← Category.assoc, pair_first', Preadditive.neg_comp,
      neg_neg, Category.assoc, pair_first', Preadditive.comp_neg,
      eq_neg_of_add_eq_zero_left e, smul_neg, smul_smul, Int.units_mul_self, one_smul]
  · have e := congrArg (component (M := M) (N := V) (n := n + 1) x r (r + 1 + n)
      (by omega)) ha
    rw [component_apply, dgDifferential_v a x r _ (r + n) (r + 1) (by omega) rfl rfl,
      ← component_apply, ← component_apply, component_post,
      Int.negOnePow_succ, Units.neg_smul] at e
    change _ ≫ second f x (r + 1 + n) = _ ≫ second f x (r + 1 + n)
    rw [Category.assoc, disk_d, Linear.units_smul_comp, second,
      mappingCone.d_snd_v _ (r + n) _ (by omega), Linear.comp_units_smul,
      Preadditive.comp_add, ← Category.assoc, pair_first', Preadditive.neg_comp,
      ← Category.assoc, pair_second, Category.assoc, pair_second, ← e, neg_add_rev,
      neg_neg, neg_add_cancel_right, smul_smul, Int.units_mul_self, one_smul]

private def encode (f : N ⟶ V) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (ha : dgDifferential k n a = dgComp k b (moduleCycle f) (add_zero _))
    (hb : dgDifferential k (n + 1) b = 0) : M ⟶ disk f n :=
  ofMaps (pair f a b) (fun ⦃_ _⦄ _ g => pair_natural f a b g) (pair_comm f a b ha hb)

private lemma encode_f (f : N ⟶ V) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (ha : dgDifferential k n a = dgComp k b (moduleCycle f) (add_zero _))
    (hb : dgDifferential k (n + 1) b = 0) (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (encode f a b ha hb) x).f r = pair f a b x r := by
  unfold encode
  exact ofMaps_f _ (fun ⦃_ _⦄ _ g => pair_natural f a b g) (pair_comm f a b ha hb) x r

private def readPart (N : RightModule k C) (n : ℤ) (x : Cᵒᵖ) (r s : ℤ) (h : r + n = s) :
    ((disk (𝟙 N) n).toEnrichedFunctor.obj x).X r ⟶ (N.toEnrichedFunctor.obj x).X s := by
  subst s
  exact second (𝟙 N) x (r + n)

private def readDisk (N : RightModule k C) (n : ℤ) : DGHom k n (disk (𝟙 N) n) N := by
  refine homMk (fun x => Cochain.mk (readPart N n x)) ((isNatural_iff_v _).2 ?_)
  intro x y p a r s t u h hu ht _
  subst t u
  simp only [Cochain.mk_v]
  exact disk_second (𝟙 N) n a r s h

private lemma readDisk_v (N : RightModule k C) (n : ℤ) (x : Cᵒᵖ) (r : ℤ) :
    component x r (r + n) rfl (readDisk N n) = second (𝟙 N) x (r + n) := by
  erw [component_apply, readDisk, dgApp_homMk, Cochain.mk_v]
  rfl

private lemma readDisk_d (N : RightModule k C) (n : ℤ) (x : Cᵒᵖ) (r t : ℤ)
    (h : r + n + 1 = t) :
    component x r t (by omega) (dgDifferential k n (readDisk N n)) =
      -(mappingCone.fst (moduleComponent (𝟙 N) x)).1.v (r + n) t h := by
  obtain rfl : t = r + 1 + n := by omega
  have hi : (moduleComponent (𝟙 N) x).f (r + 1 + n) = 𝟙 _ := by
    rw [show moduleComponent (𝟙 N) x = 𝟙 _ from (moduleEvaluationFunctor x).map_id N,
      HomologicalComplex.id_f]
  rw [component_apply, dgDifferential_v (readDisk N n) x r _ (r + n) (r + 1) (by omega) rfl rfl,
    ← component_apply, ← component_apply, readDisk_v, readDisk_v,
    disk_d, second, second, Linear.units_smul_comp, mappingCone.d_snd_v _ _ _ h,
    Int.negOnePow_succ, Units.neg_smul, smul_smul, Int.units_mul_self, one_smul,
    hi, Category.comp_id, neg_add_rev, ← add_assoc,
    add_neg_cancel, zero_add]

private def diskMap (f : N ⟶ V) (n : ℤ) : disk (𝟙 N) n ⟶ disk f n :=
  encode f (dgComp k (readDisk N n) (moduleCycle f) (add_zero n))
    (dgDifferential k n (readDisk N n))
    (MathlibExt.DGPerfectExtension.d_post _ _ (dgDifferential_moduleCycle f))
    (dgDifferential_dgDifferential k _)

private lemma diskMap_first (f : N ⟶ V) (n : ℤ) (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (diskMap f n) x).f r ≫ first f x (r + n) = first (𝟙 N) x (r + n) := by
  rw [diskMap, encode_f, pair_first, readDisk_d N n x r _ rfl, neg_neg]

private lemma diskMap_second (f : N ⟶ V) (n : ℤ) (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (diskMap f n) x).f r ≫ second f x (r + n) =
      second (𝟙 N) x (r + n) ≫ (moduleComponent f x).f (r + n) := by
  rw [diskMap, encode_f, pair_second, component_post, readDisk_v]

private lemma cone_eq (f : N ⟶ V) (x : Cᵒᵖ) (s : ℤ)
    (z w : (mappingCone (moduleComponent f x)).X s)
    (h₁ : first f x s z = first f x s w) (h₂ : second f x s z = second f x s w) : z = w := by
  have e := mappingCone.id_X (moduleComponent f x) s _ rfl
  calc
    z = (𝟙 ((mappingCone (moduleComponent f x)).X s)) z := rfl
    _ = (𝟙 ((mappingCone (moduleComponent f x)).X s)) w := by
      rw [← e]
      let i := (mappingCone.inl (moduleComponent f x)).v (s + 1) s (by omega)
      let j := (mappingCone.inr (moduleComponent f x)).f s
      change i (first f x s z) + j (second f x s z) = i (first f x s w) + j (second f x s w)
      rw [h₁, h₂]
    _ = w := rfl

private lemma diskMap_surjective (f : N ⟶ V) (hf : IsModuleTrivialFibration f) (n : ℤ)
    (x : Cᵒᵖ) (r : ℤ) : Function.Surjective ((moduleComponent (diskMap f n) x).f r) := by
  intro z
  obtain ⟨v, hv⟩ := (hf x).2 (r + n) (second f x (r + n) z)
  let i := (mappingCone.inl (moduleComponent (𝟙 N) x)).v (r + n + 1) (r + n) (by omega)
  let j := (mappingCone.inr (moduleComponent (𝟙 N) x)).f (r + n)
  refine ⟨i (first f x (r + n) z) + j v, cone_eq f x (r + n) _ _ ?_ ?_⟩
  · refine (ConcreteCategory.congr_hom (diskMap_first f n x r) _).trans ?_
    rw [map_add]
    let q := moduleComponent (𝟙 N) x
    refine (congrArg₂ (· + ·)
      (ConcreteCategory.congr_hom (mappingCone.inl_v_fst_v q _ (r + n) rfl) (first f x (r + n) z))
      (ConcreteCategory.congr_hom (mappingCone.inr_f_fst_v q (r + n) _ rfl) v)).trans ?_
    exact add_zero _
  · refine (ConcreteCategory.congr_hom (diskMap_second f n x r) _).trans ?_
    rw [ModuleCat.comp_apply, map_add]
    refine Eq.trans (congrArg (fun w => (moduleComponent f x).f (r + n) w) ?_) hv
    let q := moduleComponent (𝟙 N) x
    refine (congrArg₂ (· + ·)
      (ConcreteCategory.congr_hom (mappingCone.inl_v_snd_v q (r + n + 1) (r + n) (by omega))
        (first f x (r + n) z))
      (ConcreteCategory.congr_hom (mappingCone.inr_f_snd_v q (r + n)) v)).trans ?_
    exact zero_add v

attribute [local instance] HasDerivedCategory.standard

private lemma disk_zero (f : N ⟶ V) (hf : ∀ x, QuasiIso (moduleComponent f x))
    (n : ℤ) (x : Cᵒᵖ) : IsZero (DerivedCategory.Q.obj ((disk f n).toEnrichedFunctor.obj x)) := by
  have h : IsZero (DerivedCategory.Q.obj (mappingCone (moduleComponent f x))) :=
    Pretriangulated.Triangle.isZero₃_of_isIso₁ _
      (DerivedCategory.mappingCone_triangle_distinguished (moduleComponent f x))
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hf x))
  exact ((CategoryTheory.shiftFunctor _ n).map_isZero h).of_iso
    ((DerivedCategory.Q.commShiftIso n).app (mappingCone (moduleComponent f x)))

private lemma diskMap_trivial (f : N ⟶ V) (hf : IsModuleTrivialFibration f) (n : ℤ) :
    IsModuleTrivialFibration (diskMap f n) := by
  intro x
  refine ⟨?_, diskMap_surjective f hf n x⟩
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  have hi : ∀ y, QuasiIso (moduleComponent (𝟙 N) y) := by
    intro y
    rw [show moduleComponent (𝟙 N) y = 𝟙 _ from (moduleEvaluationFunctor y).map_id N]
    infer_instance
  exact (disk_zero _ hi n x).isIso (disk_zero f (fun y => (hf y).1) n x) _

/-- A cofibrant right DG module lifts homogeneous maps of any degree through a module
trivial fibration with prescribed differential, provided that the prescribed differential
is closed and projects to the differential of the given map. -/
public theorem lift_with_differential (hM : IsCofibrantModule M) (f : N ⟶ V)
    (hf : IsModuleTrivialFibration f) (a : DGHom k n M V) (b : DGHom k (n + 1) M N)
    (hb : dgDifferential k (n + 1) b = 0)
    (ha : dgDifferential k n a = dgComp k b (moduleCycle f) (add_zero _)) :
    ∃ g : DGHom k n M N, dgComp k g (moduleCycle f) (add_zero n) = a ∧
      dgDifferential k n g = b := by
  obtain ⟨l, hl⟩ := hM _ _ _ (diskMap_trivial f hf n) (encode f a b ha hb)
  have he (x : Cᵒᵖ) (r : ℤ) : (moduleComponent l x).f r ≫ (moduleComponent (diskMap f n) x).f r =
      pair f a b x r := by
    rw [← HomologicalComplex.comp_f, ← moduleComponent_comp, hl, encode_f]
  refine ⟨dgComp k (moduleCycle l) (readDisk N n) (zero_add n), ?_, ?_⟩
  · refine hom_ext_v fun x r s h => ?_
    subst s
    rw [← component_apply, ← component_apply, component_post, component_pre, readDisk_v,
      Category.assoc, ← diskMap_second,
      ← Category.assoc, he, pair_second]
  · refine (MathlibExt.DGPerfectExtension.d_pre _ (dgDifferential_moduleCycle l)
      (readDisk N n)).trans ?_
    unfold MathlibExt.DGPerfectExtension.pre
    refine hom_ext_v fun x r s h => ?_
    obtain rfl : s = r + n + 1 := by omega
    rw [← component_apply, ← component_apply, component_pre, readDisk_d N n x r _ rfl,
      Preadditive.comp_neg]
    change -(_ ≫ first (𝟙 N) x (r + n)) = _
    rw [← diskMap_first f n x r, ← Category.assoc, he, pair_first, neg_neg]

end MathlibExt.CategoryTheory.DGModuleCochain
