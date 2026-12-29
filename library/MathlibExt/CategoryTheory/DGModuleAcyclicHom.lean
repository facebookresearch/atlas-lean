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
import MathlibExt.CategoryTheory.DGModuleCofibrantHom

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

/-- The cone of a componentwise quasi-isomorphism of right DG modules is acyclic. -/
theorem acyclic_coneModule (f : M ⟶ K) (h : ∀ x, QuasiIso (moduleComponent f x)) :
    Acyclic (coneModule f) :=
  fun x => (quasiIso_iff_acyclic_mappingCone (moduleComponent f x)).1 (h x)

private theorem exists_dgDifferential_eq (hM : IsCofibrantModule M) (hK : Acyclic K) {l : ℤ}
    (a : DGHom k (l + 1) M K) (ha : dgDifferential k (l + 1) a = 0) :
    ∃ b : DGHom k l M K, dgDifferential k l b = a := by
  let g : K ⟶ K := ofCycle 0 (map_zero _)
  have hg : ∀ x, QuasiIso (moduleComponent g x) :=
    fun x => HomologicalComplex.quasiIso_of_acyclic _ (hK x) (hK x)
  obtain ⟨_, ρ, _, hρ⟩ := DGModuleCofibrantHom.exists_dgDifferential_eq (l := l) 0 (-a) hM g hg
    (map_zero _) (by rw [map_neg, ha, neg_zero, zero_dgComp])
  refine ⟨ρ, ?_⟩
  simpa only [g, moduleCycle_ofCycle, dgComp_zero, zero_sub, neg_neg] using hρ

/-- **The Hom complex from a cofibrant right DG module to an acyclic one is acyclic**, over any
commutative ground ring. -/
theorem acyclic_dgHomComplex (hM : IsCofibrantModule M) (hK : Acyclic K) :
    (dgHomComplex k M K).Acyclic := by
  rw [acyclic_iff_exists_d_eq]
  rintro i _ _ rfl rfl a ha
  exact exists_dgDifferential_eq hM hK a ha

end MathlibExt.CategoryTheory.DGModuleAcyclicHom
