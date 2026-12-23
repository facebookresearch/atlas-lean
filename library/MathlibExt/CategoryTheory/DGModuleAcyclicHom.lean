/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone
public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeModuleCat
import MathlibExt.Algebra.Homology.CyclicComplexHomology
import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact

/-!
# Hom complexes from a cofibrant DG module to an acyclic one

The Hom complex from a cofibrant right DG module to an acyclic right DG module is acyclic, over
any commutative ground ring. The module also records, on components, the calculus of homogeneous
maps of right DG modules that this uses: naturality, differentials and composites, and the two
inclusions and two projections of the cone `coneModule f` of a map `f`.

The acyclicity statement is derived here for the projective model of right DG modules in
`MathlibExt.CategoryTheory.DGQuasiFunctorModels`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGModuleAcyclicHom

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open CochainComplex CochainComplex.HomComplex

universe u
variable {k : Type u} [CommRing k]

/-- Reindexing of a complex, without any sign. -/
private def reindex (K : Cochains k) (m : ℤ) : Cochains k where
  X i := K.X (i + m)
  d i j := K.d (i + m) (j + m)
  shape i j h := K.shape _ _ (by simp only [ComplexShape.up_Rel] at h ⊢; omega)

private def reindexCochain {K L : Cochains k} (m p : ℤ) :
    DGHom k p K L →ₗ[k] DGHom k p (reindex K m) (reindex L m) where
  toFun z := (Cochain.mk fun i j h => (z : Cochain K L p).v (i + m) (j + m) (by omega) :
    Cochain (reindex K m) (reindex L m) p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reindexCochain_v {K L : Cochains k} (m p : ℤ) (z : DGHom k p K L) (i j : ℤ)
    (h : i + p = j) : (reindexCochain m p z : Cochain (reindex K m) (reindex L m) p).v i j h =
      (z : Cochain K L p).v (i + m) (j + m) (by omega) := rfl

private theorem reindexCochain_d {K L : Cochains k} (m p : ℤ) (z : DGHom k p K L) :
    reindexCochain m (p + 1) (dgDifferential k p z) =
      dgDifferential k p (reindexCochain m p z) := by
  rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
  refine Cochain.ext _ _ fun i j h => ?_
  rw [reindexCochain_v, δ_v p (p + 1) rfl _ (i + m) (j + m) (by omega) (i + p + m) (i + 1 + m)
    (by omega) (by omega), δ_v p (p + 1) rfl _ i j h (i + p) (i + 1) (by omega) rfl]
  rfl

private theorem reindexCochain_id (m : ℤ) (K : Cochains k) :
    reindexCochain m 0 (dgId k K) = dgId k (reindex K m) := by
  rw [dgId_linearHomComplex, dgId_linearHomComplex]
  refine Cochain.ext₀ _ _ fun i => ?_
  rw [reindexCochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
  rfl

private theorem reindexCochain_comp {K L N : Cochains k} (m : ℤ) {p q n : ℤ} (a : DGHom k p K L)
    (b : DGHom k q L N) (h : p + q = n) : reindexCochain m n (dgComp k a b h) =
      dgComp k (reindexCochain m p a) (reindexCochain m q b) h := by
  refine Cochain.ext _ _ fun i j hij => ?_
  rw [reindexCochain_v, dgComp_v k a b h (i + m) (i + p + m) (j + m) (by omega) (by omega),
    dgComp_v k _ _ h i (i + p) j rfl (by omega)]
  rfl

private def reindexFunctor (m : ℤ) : EnrichedFunctor (Cochains k) (Cochains k) (Cochains k) :=
  EnrichedFunctor.ofDGMap (fun K => reindex K m) (fun p => reindexCochain m p)
    (reindexCochain_d m) (reindexCochain_id m) (reindexCochain_comp m)

/-- The module with values `K(x)^{i+m}` in degree `i`, with the same action and differential. -/
private def shiftModule {C : DGCat k} (K : RightModule k C) (m : ℤ) : RightModule k C :=
  ⟨K.toEnrichedFunctor.comp (Cochains k) (reindexFunctor m)⟩

private theorem shiftModule_v {C : DGCat k} (K : RightModule k C) (m : ℤ) {x y : Cᵒᵖ} {p : ℤ}
    (a : DGHom k p x y) (i j : ℤ) (h : i + p = j) :
    ((shiftModule K m).toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h =
      (K.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (i + m) (j + m) (by omega) := by
  have e : (shiftModule K m).toEnrichedFunctor.dgMap p a =
      reindexCochain m p (K.toEnrichedFunctor.dgMap p a) :=
    (EnrichedFunctor.comp_dgMap _ _ a).trans 
      (EnrichedFunctor.dgMap_ofDGMap (fun K => reindex K m) (fun p => reindexCochain m p)
        (reindexCochain_d m) (reindexCochain_id m) (reindexCochain_comp m) p _)
  rw [e, reindexCochain_v]

/-- Naturality of a homogeneous family of cochains, on components. -/
theorem isNatural_iff_v {C : DGCat k} {M N : RightModule k C} {n : ℤ}
    (η : ∀ x : Cᵒᵖ, DGHom k n (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x)) :
    DGFunctor.IsNatural (F := M) (G := N) η ↔
      ∀ (x y : Cᵒᵖ) (p : ℤ) (a : DGHom k p x y) (i j i' j' : ℤ) (h : i + p = j)
        (h' : j + n = j') (h₁ : i + n = i') (h₂ : i' + p = j'),
        (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h ≫ (η y : Cochain _ _ n).v j j' h' =
          (p * n).negOnePow • ((η x : Cochain _ _ n).v i i' h₁ ≫
            (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i' j' h₂) := by
  rw [DGFunctor.isNatural_iff]
  have key (x y : Cᵒᵖ) (p : ℤ) (a : DGHom k p x y) (i j i' j' : ℤ) (h : i + p = j)
      (h' : j + n = j') (h₁ : i + n = i') (h₂ : i' + p = j') :
      ((dgComp k (M.toEnrichedFunctor.dgMap p a) (η y) rfl : Cochain _ _ (p + n)).v i j'
          (by omega) =
        (((p * n).negOnePow • dgComp k (η x) (N.toEnrichedFunctor.dgMap p a) (add_comm n p) :
          DGHom k (p + n) _ _) : Cochain _ _ (p + n)).v i j' (by omega)) ↔
      (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h ≫ (η y : Cochain _ _ n).v j j' h' =
          (p * n).negOnePow • ((η x : Cochain _ _ n).v i i' h₁ ≫
            (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i' j' h₂) := by
    rw [dgComp_v k _ _ rfl i j j' h h']
    erw [Cochain.units_smul_v]
    rw [dgComp_v k _ _ (add_comm n p) i i' j' h₁ h₂, mul_comm n p, smul_left_cancel_iff]
  constructor
  · intro H x y p a i j i' j' h h' h₁ h₂
    refine (key x y p a i j i' j' h h' h₁ h₂).1 ?_
    exact congrArg (fun z : Cochain _ _ (p + n) => z.v i j' (by omega)) (H p a)
  · intro H x y p a
    refine Cochain.ext _ _ fun i j' hij => ?_
    exact (key x y p a i (i + p) (i + n) j' rfl (by omega) rfl (by omega)).2
      (H x y p a _ _ _ _ _ _ _ _)

/-- The homogeneous map of right DG modules with prescribed components. -/
def homMk {C : DGCat k} {M N : RightModule k C} {n : ℤ}
    (η : ∀ x : Cᵒᵖ, DGHom k n (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x))
    (hη : DGFunctor.IsNatural (F := M) (G := N) η) : DGHom k n M N :=
  (DGFunctor.dgHomEquiv k M N n).symm ⟨η, DGFunctor.mem_natTransSubmodule.2 hη⟩

theorem dgApp_homMk {C : DGCat k} {M N : RightModule k C} {n : ℤ}
    (η : ∀ x : Cᵒᵖ, DGHom k n (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x))
    (hη : DGFunctor.IsNatural (F := M) (G := N) η) (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x (homMk η hη) = η x :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

/-- Naturality of a homogeneous map of right DG modules, on components. -/
theorem natural_v {C : DGCat k} {M N : RightModule k C} {n : ℤ} (a : DGHom k n M N)
    (x y : Cᵒᵖ) (p : ℤ) (f : DGHom k p x y) (i j i' j' : ℤ) (h : i + p = j)
    (h' : j + n = j') (h₁ : i + n = i') (h₂ : i' + p = j') :
    (M.toEnrichedFunctor.dgMap p f : Cochain _ _ p).v i j h ≫
        (DGFunctor.dgApp k n y a : Cochain _ _ n).v j j' h' =
      (p * n).negOnePow • ((DGFunctor.dgApp k n x a : Cochain _ _ n).v i i' h₁ ≫
        (N.toEnrichedFunctor.dgMap p f : Cochain _ _ p).v i' j' h₂) :=
  (isNatural_iff_v fun x => DGFunctor.dgApp k n x a).1 (DGFunctor.isNatural_dgApp k a)
    x y p f i j i' j' h h' h₁ h₂

variable {C : DGCat k} {M K : RightModule k C}

/-- Lower the degree of a homogeneous map by reindexing its target. -/
private def toShift (m : ℤ) {p q : ℤ} (h : q + m = p) (a : DGHom k p M K) :
    DGHom k q M (shiftModule K m) :=
  homMk (fun x => (Cochain.mk fun i j hij => (i * m).negOnePow •
      (DGFunctor.dgApp k p x a : Cochain _ _ p).v i (j + m) (by omega) :
      Cochain (M.toEnrichedFunctor.obj x) (reindex (K.toEnrichedFunctor.obj x) m) q)) (by
    rw [isNatural_iff_v]
    intro x y r f i j i' j' hi hj h₁ h₂
    subst h hi
    simp only [Cochain.mk_v, shiftModule_v, Linear.comp_units_smul, Linear.units_smul_comp]
    erw [natural_v a x y r f i (i + r) (i' + m) (j' + m) rfl (by omega) (by omega) (by omega)]
    rw [smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨r * m, by ring⟩)

private theorem toShift_v (m : ℤ) {p q : ℤ} (h : q + m = p) (a : DGHom k p M K) (x : Cᵒᵖ)
    (i j : ℤ) (hij : i + q = j) :
    (DGFunctor.dgApp k q x (toShift m h a) : Cochain _ _ q).v i j hij = (i * m).negOnePow •
      (DGFunctor.dgApp k p x a : Cochain _ _ p).v i (j + m) (by omega) := by
  rw [toShift, dgApp_homMk]; rfl

/-- The components of the differential of a homogeneous map of right DG modules. -/
theorem dgDifferential_v {n : ℤ} (a : DGHom k n M K) (x : Cᵒᵖ) (i j l i' : ℤ)
    (h : i + (n + 1) = j) (hl : i + n = l) (hi : i + 1 = i') :
    (DGFunctor.dgApp k (n + 1) x (dgDifferential k n a) : Cochain _ _ (n + 1)).v i j h =
      (DGFunctor.dgApp k n x a : Cochain _ _ n).v i l hl ≫ (K.toEnrichedFunctor.obj x).d l j +
        (n + 1).negOnePow • ((M.toEnrichedFunctor.obj x).d i i' ≫
          (DGFunctor.dgApp k n x a : Cochain _ _ n).v i' j (by omega)) := by
  rw [DGFunctor.dgApp_dgDifferential, dgDifferential_linearHomComplex]
  exact δ_v n (n + 1) rfl _ i j h l i' (by omega) hi

theorem hom_ext_v {n : ℤ} {a b : DGHom k n M K}
    (h : ∀ (x : Cᵒᵖ) (i j : ℤ) (hij : i + n = j),
      (DGFunctor.dgApp k n x a : Cochain _ _ n).v i j hij =
        (DGFunctor.dgApp k n x b : Cochain _ _ n).v i j hij) : a = b :=
  DGFunctor.dgHom_ext k fun x => Cochain.ext _ _ fun i j hij => h x i j hij

private theorem toShift_d (m : ℤ) {p q : ℤ} (h : q + m = p) (a : DGHom k p M K) :
    dgDifferential k q (toShift m h a) =
      toShift m (by omega : q + 1 + m = p + 1) (dgDifferential k p a) := by
  refine hom_ext_v fun x i j hij => ?_
  subst h
  rw [dgDifferential_v _ x i j (i + q) (i + 1) hij rfl rfl, toShift_v, toShift_v, toShift_v,
    dgDifferential_v _ x i (j + m) (i + q + m) (i + 1) (by omega) (by omega) rfl]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, smul_add, smul_smul,
    ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  exact ⟨0, by ring⟩

private theorem toShift_injective (m : ℤ) {p q : ℤ} (h : q + m = p) :
    Function.Injective (toShift (M := M) (K := K) m h) := by
  subst h
  intro a b e
  refine hom_ext_v fun x i j hij => ?_
  obtain rfl : j = i + q + m := by omega
  have e' := congrArg (fun z => (DGFunctor.dgApp k q x z : Cochain _ _ q).v i (i + q) rfl) e
  simp only [toShift_v] at e'
  exact smul_left_cancel _ e'

private theorem toShift_surjective (m : ℤ) {p q : ℤ} (h : q + m = p) :
    Function.Surjective (toShift (M := M) (K := K) m h) := by
  subst h
  intro b
  let η (x : Cᵒᵖ) : DGHom k (q + m) (M.toEnrichedFunctor.obj x) (K.toEnrichedFunctor.obj x) :=
    (Cochain.mk fun i j hij => (i * m).negOnePow •
      ((DGFunctor.dgApp k q x b : Cochain _ (reindex (K.toEnrichedFunctor.obj x) m) q).v i (i + q)
        rfl ≫ ((K.toEnrichedFunctor.obj x).XIsoOfEq (by omega : i + q + m = j)).hom) :
      Cochain (M.toEnrichedFunctor.obj x) (K.toEnrichedFunctor.obj x) (q + m))
  have hη : DGFunctor.IsNatural (F := M) (G := K) η := by
    rw [isNatural_iff_v]
    intro x y r f i j i' j' hi hj h₁ h₂
    subst hi
    obtain rfl : i' = i + q + m := by omega
    obtain rfl : j' = i + r + q + m := by omega
    simp only [η, Cochain.mk_v, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      Linear.comp_units_smul, Linear.units_smul_comp]
    erw [Category.comp_id, Category.comp_id]
    have e := natural_v b x y r f i (i + r) (i + q) (i + r + q) rfl rfl rfl (by omega)
    rw [shiftModule_v] at e
    erw [e]
    rw [smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨0, by ring⟩
  refine ⟨homMk η hη, hom_ext_v fun x i j hij => ?_⟩
  subst hij
  rw [toShift_v, dgApp_homMk]
  simp only [η, Cochain.mk_v, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
  erw [Category.comp_id]
  rw [smul_smul, Int.units_mul_self, one_smul]

/-- A closed degree-zero map of right DG modules, as a morphism. -/
def ofCycle (a : DGHom k 0 M K) (h : dgDifferential k 0 a = 0) : M ⟶ K :=
  (DGFunctor.homEquivDGCycles k M K).symm ⟨a, (mem_dgCycles k).2 h⟩

theorem moduleComponent_f_eq (f : M ⟶ K) (x : Cᵒᵖ) (i : ℤ) : (moduleComponent f x).f i =
    (DGFunctor.dgApp k 0 x (moduleCycle f) : Cochain _ _ 0).v i i (add_zero i) := by
  rw [moduleComponent_f, DGNatTrans.dgApp_eq_dgClosedHom, moduleCycle,
    DGFunctor.dgApp_homEquivDGCycles_apply]

theorem moduleCycle_ofCycle (a : DGHom k 0 M K) (h : dgDifferential k 0 a = 0) :
    moduleCycle (ofCycle a h) = a :=
  congrArg Subtype.val ((DGFunctor.homEquivDGCycles k M K).apply_symm_apply _)

theorem dgDifferential_moduleCycle (f : M ⟶ K) : dgDifferential k 0 (moduleCycle f) = 0 :=
  (mem_dgCycles k).1 (DGFunctor.homEquivDGCycles k M K f).2

theorem moduleCycle_comp {N : RightModule k C} (f : M ⟶ K) (g : K ⟶ N) :
    moduleCycle (f ≫ g) = dgComp k (moduleCycle f) (moduleCycle g) (add_zero 0) :=
  (DGFunctor.homEquivDGCycles_comp k f g).trans (dgCompZero_def k _ _)

theorem moduleCycle_id (M : RightModule k C) : moduleCycle (𝟙 M) = dgId k M :=
  DGFunctor.homEquivDGCycles_id k

/-- A right DG module is acyclic if its value at every object is an acyclic complex. -/
def Acyclic (K : RightModule k C) : Prop :=
  ∀ x : Cᵒᵖ, (K.toEnrichedFunctor.obj x).Acyclic

private theorem acyclic_shift (hK : Acyclic K) (m : ℤ) : Acyclic (shiftModule K m) := by
  intro x
  rw [acyclic_iff_exists_d_eq]
  intro i j l hi hj v hv
  exact (acyclic_iff_exists_d_eq _).1 (hK x) (i + m) (j + m) (l + m) (by omega) (by omega) v hv

private theorem acyclic_cone_id (N : RightModule k C) : Acyclic (coneModule (𝟙 N)) := by
  intro x
  change (mappingCone (moduleComponent (𝟙 N) x)).Acyclic
  rw [show moduleComponent (𝟙 N) x = 𝟙 _ from (moduleEvaluationFunctor x).map_id N]
  exact HomologicalComplex.acyclic_of_homotopy_id_zero (mappingCone.homotopyToZeroOfId _)

/-- The second projection of the cone of a map of right DG modules, of degree zero. -/
def coneSnd (f : M ⟶ K) : DGHom k 0 (coneModule f) K :=
  homMk (fun x => (mappingCone.snd (moduleComponent f x) : DGHom k 0 _ _)) (by
    rw [isNatural_iff_v]
    intro x y p a i j i' j' h h' h₁ h₂
    obtain rfl : i' = i := by omega
    obtain rfl : j' = j := by omega
    rw [coneModule_dgMap_v, coneAction]
    simp [Preadditive.add_comp, Category.assoc])

theorem coneSnd_v (f : M ⟶ K) (x : Cᵒᵖ) (i : ℤ) :
    (DGFunctor.dgApp k 0 x (coneSnd f) : Cochain _ _ 0).v i i (add_zero i) =
      (mappingCone.snd (moduleComponent f x)).v i i (add_zero i) := by
  rw [coneSnd, dgApp_homMk]

theorem coneProjection_v (f : M ⟶ K) (x : Cᵒᵖ) (i j : ℤ) (h : i + 1 = j) :
    (DGFunctor.dgApp k 1 x (coneProjection f) : Cochain _ _ 1).v i j h =
      (mappingCone.fst (moduleComponent f x)).1.v i j h := by
  rw [coneProjection, DGFunctor.dgApp_dgHomEquiv_symm_apply]

/-- The components of a composite of homogeneous maps of right DG modules. -/
theorem dgComp_app_v {N : RightModule k C} {p q n : ℤ} (a : DGHom k p M K) (b : DGHom k q K N)
    (h : p + q = n) (x : Cᵒᵖ) (i j l : ℤ) (hj : i + p = j) (hl : j + q = l) :
    (DGFunctor.dgApp k n x (dgComp k a b h) : Cochain _ _ n).v i l (by omega) =
      (p * q).negOnePow • ((DGFunctor.dgApp k p x a : Cochain _ _ p).v i j hj ≫
        (DGFunctor.dgApp k q x b : Cochain _ _ q).v j l hl) := by
  rw [DGFunctor.dgApp_dgComp]
  exact dgComp_v k _ _ h i j l hj hl

theorem neg_app_v {n : ℤ} (a : DGHom k n M K) (x : Cᵒᵖ) (i j : ℤ) (h : i + n = j) :
    (DGFunctor.dgApp k n x (-a) : Cochain _ _ n).v i j h =
      -(DGFunctor.dgApp k n x a : Cochain _ _ n).v i j h := by
  rw [map_neg]; rfl

theorem zero_app_v {n : ℤ} (x : Cᵒᵖ) (i j : ℤ) (h : i + n = j) :
    (DGFunctor.dgApp k n x (0 : DGHom k n M K) : Cochain _ _ n).v i j h = 0 := by
  rw [map_zero]; rfl

/-- The inclusion of the source of a map of right DG modules in its cone, of degree `-1`. -/
def coneInl (f : M ⟶ K) : DGHom k (-1) M (coneModule f) :=
  homMk (fun x => (mappingCone.inl (moduleComponent f x) : DGHom k (-1) _ _)) (by
    rw [isNatural_iff_v]
    intro x y p a i j i' j' h h' h₁ h₂
    obtain rfl : i = i' + 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    rw [coneModule_dgMap_v, coneAction]
    simp [Preadditive.comp_add, smul_smul])

theorem coneInl_v (f : M ⟶ K) (x : Cᵒᵖ) (i j : ℤ) (h : i + (-1) = j) :
    (DGFunctor.dgApp k (-1) x (coneInl f) : Cochain _ _ (-1)).v i j h =
      (mappingCone.inl (moduleComponent f x)).v i j h := by
  rw [coneInl, dgApp_homMk]

theorem coneInclusion_v (f : M ⟶ K) (x : Cᵒᵖ) (i : ℤ) :
    (DGFunctor.dgApp k 0 x (moduleCycle (coneInclusion f)) : Cochain _ _ 0).v i i (add_zero i) =
      (mappingCone.inr (moduleComponent f x)).f i := by
  rw [← moduleComponent_f_eq, moduleComponent_f, coneInclusion, DGNatTrans.dgApp_ofDGApp]
  exact Cochain.ofHom_v _ _

theorem dgDifferential_coneInl (f : M ⟶ K) : dgDifferential k (-1) (coneInl f) =
    dgComp k (moduleCycle f) (moduleCycle (coneInclusion f)) (add_zero 0) := by
  refine hom_ext_v fun x i j hij => ?_
  obtain rfl : j = i := by omega
  rw [dgDifferential_v _ x j j (j - 1) (j + 1) hij (by omega) rfl, coneInl_v, coneInl_v]
  erw [dgComp_app_v _ _ (add_zero 0) x j j j (add_zero j) (add_zero j), coneInclusion_v,
    mappingCone.inl_v_d (moduleComponent f x) j (j - 1) (j + 1) (by omega) (by omega),
    ← moduleComponent_f_eq]
  simp

theorem coneInclusion_comp_coneProjection (f : M ⟶ K) :
    dgComp k (moduleCycle (coneInclusion f)) (coneProjection f) (zero_add 1) = 0 := by
  refine hom_ext_v fun x i j hij => ?_
  rw [dgComp_app_v _ _ _ x i i j (add_zero i) hij, coneInclusion_v, coneProjection_v, zero_app_v]
  simp

theorem coneInclusion_comp_coneSnd (f : M ⟶ K) :
    dgComp k (moduleCycle (coneInclusion f)) (coneSnd f) (add_zero 0) = dgId k K := by
  refine hom_ext_v fun x i j hij => ?_
  obtain rfl : j = i := by omega
  rw [dgComp_app_v _ _ _ x j j j (add_zero j) hij, coneInclusion_v, coneSnd_v,
    DGFunctor.dgApp_dgId, dgId_linearHomComplex]
  simp

theorem coneInl_comp_coneProjection (f : M ⟶ K) :
    dgComp k (coneInl f) (coneProjection f) (neg_add_cancel 1) = -dgId k M := by
  refine hom_ext_v fun x i j hij => ?_
  obtain rfl : j = i := by omega
  rw [dgComp_app_v _ _ _ x j (j - 1) j (by omega) (by omega), coneInl_v, coneProjection_v,
    neg_app_v, DGFunctor.dgApp_dgId, dgId_linearHomComplex]
  simp

theorem dgDifferential_coneSnd (f : M ⟶ K) :
    dgDifferential k 0 (coneSnd f) =
      -dgComp k (coneProjection f) (moduleCycle f) (add_zero 1) := by
  refine hom_ext_v fun x i j hij => ?_
  rw [dgDifferential_v _ x i j i j hij (add_zero i) hij, neg_app_v,
    dgComp_app_v _ _ _ x i j j hij (add_zero j), coneSnd_v, coneSnd_v, ← moduleComponent_f_eq]
  erw [coneProjection_v f x i j hij, mappingCone.d_snd_v (moduleComponent f x) i j hij]
  simp

private theorem toShift_comp {N : RightModule k C} (m : ℤ) {p q : ℤ} (h : q + m = p)
    (a : DGHom k 0 M K) (b : DGHom k p K N) :
    toShift m h (dgComp k a b (zero_add p)) = dgComp k a (toShift m h b) (zero_add q) := by
  refine hom_ext_v fun x i j hij => ?_
  rw [toShift_v, dgComp_app_v _ _ _ x i i (j + m) (add_zero i) (by omega),
    dgComp_app_v _ _ _ x i i j (add_zero i) hij, toShift_v]
  simp only [zero_mul, Int.negOnePow_zero, one_smul, Linear.comp_units_smul]

/-- The cone of a componentwise quasi-isomorphism of right DG modules is acyclic. -/
theorem acyclic_coneModule (f : M ⟶ K) (h : ∀ x, QuasiIso (moduleComponent f x)) :
    Acyclic (coneModule f) :=
  fun x => (quasiIso_iff_acyclic_mappingCone (moduleComponent f x)).1 (h x)

private theorem exists_dgDifferential_eq (hM : IsCofibrantModule M) (hK : Acyclic K) {l : ℤ}
    (a : DGHom k (l + 1) M K) (ha : dgDifferential k (l + 1) a = 0) :
    ∃ b : DGHom k l M K, dgDifferential k l b = a := by
  let N := shiftModule K l
  let a₁ : DGHom k 1 M N := toShift l (add_comm 1 l) a
  have ha₁ : dgDifferential k 1 a₁ = 0 := by
    rw [toShift_d, ha]
    exact hom_ext_v fun x i j hij => by rw [toShift_v, zero_app_v, zero_app_v, smul_zero]
  have hz {V : RightModule k C} (z : DGHom k 1 V N) (hz : dgDifferential k 1 z = 0) :
      dgDifferential k 0 (toShift 1 (zero_add 1) z) = 0 := by
    rw [toShift_d, hz]
    exact hom_ext_v fun x i j hij => by rw [toShift_v, zero_app_v, zero_app_v, smul_zero]
  let P := coneModule (𝟙 N)
  let p : P ⟶ shiftModule N 1 := ofCycle _ (hz _ (dgDifferential_coneProjection (𝟙 N)))
  have hp : IsModuleTrivialFibration p := by
    intro x
    refine ⟨HomologicalComplex.quasiIso_of_acyclic _ (acyclic_cone_id N x)
      (acyclic_shift (acyclic_shift hK l) 1 x), fun i v => ?_⟩
    refine ⟨(i * 1).negOnePow • (mappingCone.inl (moduleComponent (𝟙 N) x)).v (i + 1) i
      (by omega) v, ?_⟩
    rw [moduleComponent_f_eq, moduleCycle_ofCycle, toShift_v, coneProjection_v]
    have e : (mappingCone.fst (moduleComponent (𝟙 N) x)).1.v i (i + 1) rfl
        ((mappingCone.inl (moduleComponent (𝟙 N) x)).v (i + 1) i (by omega) v) = v :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (mappingCone.inl_v_fst_v (moduleComponent (𝟙 N) x) (i + 1) i rfl)) v
    rcases Int.units_eq_one_or (i * 1).negOnePow with h | h <;> rw [h]
    · rw [one_smul, one_smul]
      exact e
    · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg]
      change -(-_) = _
      rw [neg_neg]
      exact e
  obtain ⟨g, hg⟩ := hM _ _ p hp (ofCycle _ (hz _ ha₁))
  have hg' := congrArg moduleCycle hg
  rw [moduleCycle_comp, moduleCycle_ofCycle, moduleCycle_ofCycle, ← toShift_comp] at hg'
  have hg₁ := toShift_injective _ _ hg'
  obtain ⟨b, hb⟩ := toShift_surjective l (zero_add l)
    (-dgComp k (moduleCycle g) (coneSnd (𝟙 N)) (add_zero 0))
  refine ⟨b, toShift_injective l (add_comm 1 l) ?_⟩
  rw [← toShift_d l (zero_add l) b, hb, map_neg]
  refine Eq.trans ?_ hg₁
  refine (congrArg Neg.neg (dgDifferential_dgComp k (moduleCycle g) (coneSnd (𝟙 N))
    (add_zero 0))).trans ?_
  simp only [dgDifferential_moduleCycle, zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]
  rw [dgDifferential_coneSnd, dgComp_neg, neg_neg, moduleCycle_id, dgComp_dgId]

/-- **The Hom complex from a cofibrant right DG module to an acyclic one is acyclic**, over any
commutative ground ring. -/
theorem acyclic_dgHomComplex (hM : IsCofibrantModule M) (hK : Acyclic K) :
    (dgHomComplex k M K).Acyclic := by
  rw [acyclic_iff_exists_d_eq]
  rintro i _ _ rfl rfl a ha
  exact exists_dgDifferential_eq hM hK a ha

end MathlibExt.CategoryTheory.DGModuleAcyclicHom
