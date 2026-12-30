/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# Homotopy equivalences between cofibrant DG modules

A map between cofibrant right DG modules over a DG category whose components are all
quasi-isomorphisms is an isomorphism in the homotopy category of DG modules. In any DG category,
precomposition with a closed degree-zero morphism that is an isomorphism in the homotopy category
is a quasi-isomorphism of Hom complexes.

## Main results

* `isIso_homOf_homEquivDGCycles`: a pointwise quasi-isomorphism between cofibrant right DG modules
  is an isomorphism in the homotopy category.
* `quasiIso_eHomWhiskerRight_of_isIso_homOf`: precomposition with a closed degree-zero morphism
  that is an isomorphism in the homotopy category is a quasi-isomorphism of Hom complexes.

The source credits for DG categories, DG modules, cofibrancy and cones remain in the imported
modules.
-/

noncomputable section

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open CochainComplex CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence

universe v u

/-! ### Precomposition with an isomorphism of the homotopy category -/

section Precomposition

variable (R : Type v) [CommRing R] {D : Type u} [DGCategory R D]

private theorem homOf_comp_eq_id_iff {X Y : D} {f : DGHom R 0 X Y} {g : DGHom R 0 Y X}
    (hf : f ∈ dgCycles R X Y) (hg : g ∈ dgCycles R Y X) :
    DGHomotopyCategory.homOf R f hf ≫ DGHomotopyCategory.homOf R g hg = 𝟙 _ ↔
      dgCompZero R f g - dgId R X ∈ dgBoundaries R X X := by
  rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
    DGHomotopyCategory.homOf_eq_iff]

private theorem ofHom_eHomWhiskerRight {X Y : D} {f : DGHom R 0 X Y} (hf : f ∈ dgCycles R X Y)
    (Z : D) :
    Cochain.ofHom (eHomWhiskerRight (CochainComplex (ModuleCat.{v} R) ℤ) (dgClosedHomOf R f hf)
      (ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) Z)) = dgPrecomp R Z 0 f := by
  refine Cochain.ext₀ _ _ fun p ↦ ?_
  ext x
  rw [Cochain.ofHom_v]
  refine (eHomWhiskerRight_f_apply R (dgClosedHomOf R f hf) _ p x).trans ?_
  rw [dgClosedHom_dgClosedHomOf]
  exact (dgPrecomp_v R Z f p p (add_zero p) x).symm

/-- Precomposition with a closed endomorphism homotopic to the identity is homotopic to the
identity. -/
private theorem nonempty_homotopy_eHomWhiskerRight_id {X : D} {f : DGHom R 0 X X}
    (hf : f ∈ dgCycles R X X) (h : f - dgId R X ∈ dgBoundaries R X X) (Z : D) :
    Nonempty (Homotopy (eHomWhiskerRight (CochainComplex (ModuleCat.{v} R) ℤ)
      (dgClosedHomOf R f hf) (ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) Z))
        (𝟙 _)) := by
  obtain ⟨s, hs⟩ := (mem_dgBoundaries R).1 h
  have e := (dgPrecomp_dgDifferential R Z s).symm.trans (congrArg (dgPrecomp R Z 0) hs)
  rw [map_sub, dgPrecomp_dgId, ← ofHom_eHomWhiskerRight R hf Z] at e
  exact ⟨(Cochain.equivHomotopy _ _).symm ⟨dgPrecomp R Z (-1) s, sub_eq_iff_eq_add.1 e.symm⟩⟩

/-- In a DG category over a commutative ring, let `f : X ⟶ Y` be a closed morphism of degree zero
whose class in the homotopy category is an isomorphism. Then, for every object `Z`, precomposition
with `f` is a quasi-isomorphism of Hom complexes `Hom(Y, Z) ⟶ Hom(X, Z)`. -/
public theorem quasiIso_eHomWhiskerRight_of_isIso_homOf {X Y : D} {f : DGHom R 0 X Y}
    (hf : f ∈ dgCycles R X Y) (h : IsIso (DGHomotopyCategory.homOf R f hf)) (Z : D) :
    QuasiIso (eHomWhiskerRight (CochainComplex (ModuleCat.{v} R) ℤ) (dgClosedHomOf R f hf)
      (ForgetEnrichment.of (CochainComplex (ModuleCat.{v} R) ℤ) Z)) := by
  obtain ⟨g, hg, e⟩ := DGHomotopyCategory.exists_homOf_eq R (inv (DGHomotopyCategory.homOf R f hf))
  obtain ⟨s⟩ := nonempty_homotopy_eHomWhiskerRight_id R (dgCompZero_mem_dgCycles R hg hf)
    ((homOf_comp_eq_id_iff R hg hf).1 (by rw [e, IsIso.inv_hom_id])) Z
  obtain ⟨t⟩ := nonempty_homotopy_eHomWhiskerRight_id R (dgCompZero_mem_dgCycles R hf hg)
    ((homOf_comp_eq_id_iff R hf hg).1 (by rw [e, IsIso.hom_inv_id])) Z
  rw [dgClosedHomOf_dgCompZero R _ _ hg hf, eHomWhiskerRight_comp] at s
  rw [dgClosedHomOf_dgCompZero R _ _ hf hg, eHomWhiskerRight_comp] at t
  exact (HomotopyEquiv.mk _ _ s t).quasiIso_hom

end Precomposition

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [CommRing k] {C : DGCat k}

/-! ### Closed morphisms of DG modules -/

section Cycles

variable {M N P : RightModule k C}

private theorem moduleCycle_mem (f : M ⟶ N) : moduleCycle f ∈ dgCycles k M N :=
  (DGFunctor.homEquivDGCycles k M N f).2

private theorem moduleCycle_id : moduleCycle (𝟙 M) = dgId k M :=
  DGFunctor.homEquivDGCycles_id k

private theorem moduleCycle_comp (f : M ⟶ N) (g : N ⟶ P) :
    moduleCycle (f ≫ g) = dgCompZero k (moduleCycle f) (moduleCycle g) :=
  DGFunctor.homEquivDGCycles_comp k f g

/-- The map of DG modules underlying a closed morphism of degree zero. -/
private def ofCycle (a : DGHom k 0 M N) (ha : dgDifferential k 0 a = 0) : M ⟶ N :=
  (DGFunctor.homEquivDGCycles k M N).symm ⟨a, (mem_dgCycles k).2 ha⟩

private theorem moduleCycle_ofCycle (a : DGHom k 0 M N) (ha : dgDifferential k 0 a = 0) :
    moduleCycle (ofCycle a ha) = a := by
  rw [moduleCycle, ofCycle, Equiv.apply_symm_apply]

private theorem dgApp_moduleCycle (f : M ⟶ N) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (moduleCycle f) = Cochain.ofHom (moduleComponent f x) := by
  rw [moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply, ← DGNatTrans.dgApp_eq_dgClosedHom]
  exact Cochain.ext₀ _ _ fun i ↦
    (moduleComponent_f f x i).symm.trans (Cochain.ofHom_v (moduleComponent f x) i).symm

private theorem moduleComponent_ofCycle_f (a : DGHom k 0 M N) (ha : dgDifferential k 0 a = 0)
    (x : Cᵒᵖ) (i : ℤ) :
    (moduleComponent (ofCycle a ha) x).f i =
      (DGFunctor.dgApp k 0 x a : Cochain _ _ 0).v i i (add_zero i) := by
  rw [← Cochain.ofHom_v, ← dgApp_moduleCycle, moduleCycle_ofCycle]

private theorem moduleComponent_id (x : Cᵒᵖ) : moduleComponent (𝟙 M) x = 𝟙 _ :=
  (moduleEvaluationFunctor x).map_id M

/-- Homotopic maps of DG modules have homotopic components. -/
private theorem nonempty_homotopy_moduleComponent {f g : M ⟶ N}
    (h : moduleCycle f - moduleCycle g ∈ dgBoundaries k M N) (x : Cᵒᵖ) :
    Nonempty (Homotopy (moduleComponent f x) (moduleComponent g x)) := by
  obtain ⟨s, hs⟩ := (mem_dgBoundaries k).1 h
  have e := (dgDifferential_linearHomComplex k (-1) (DGFunctor.dgApp k (-1) x s)).symm.trans
    ((DGFunctor.dgApp_dgDifferential k s x).symm.trans (congrArg (DGFunctor.dgApp k 0 x) hs))
  rw [map_sub, dgApp_moduleCycle, dgApp_moduleCycle] at e
  exact ⟨(Cochain.equivHomotopy _ _).symm
    ⟨DGFunctor.dgApp k (-1) x s, sub_eq_iff_eq_add.1 e.symm⟩⟩

end Cycles

/-! ### The shift of a DG module -/

/-- The action of the shift by `n` on homogeneous cochains, with its Koszul sign. -/
private def shiftMap (n : ℤ) {K L : Cochains k} (p : ℤ) :
    DGHom k p K L →ₗ[k] DGHom k p (K⟦n⟧ : Cochains k) (L⟦n⟧ : Cochains k) :=
  (n * p).negOnePow • Cochain.shiftLinearMap (K := K) (L := L) k p n

private theorem shiftMap_apply (n : ℤ) {K L : Cochains k} (p : ℤ) (a : Cochain K L p) :
    shiftMap n p a = (n * p).negOnePow • a.shift n :=
  rfl

private theorem shiftMap_dgDifferential (n : ℤ) {K L : Cochains k} (p : ℤ) (a : DGHom k p K L) :
    shiftMap n (p + 1) (dgDifferential k p a) = dgDifferential k p (shiftMap n p a) := by
  rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex, shiftMap_apply,
    shiftMap_apply, δ_units_smul, Cochain.δ_shift, smul_smul, ← Int.negOnePow_add, mul_add, mul_one]

private theorem shiftMap_dgId (n : ℤ) (K : Cochains k) :
    shiftMap n 0 (dgId k K) = dgId k (K⟦n⟧ : Cochains k) := by
  rw [dgId_linearHomComplex, dgId_linearHomComplex, shiftMap_apply, mul_zero,
    Int.negOnePow_zero, one_smul]
  refine Cochain.ext₀ _ _ fun i ↦ ?_
  simp [Cochain.shift_v']

private theorem shiftMap_dgComp (n : ℤ) {K L M : Cochains k} {p q r : ℤ} (a : DGHom k p K L)
    (b : DGHom k q L M) (h : p + q = r) :
    shiftMap n r (dgComp k a b h) = dgComp k (shiftMap n p a) (shiftMap n q b) h := by
  refine Cochain.ext _ _ fun i j hij ↦ ?_
  rw [dgComp_v k _ _ h i (i + p) j rfl (by omega), shiftMap_apply, shiftMap_apply, shiftMap_apply,
    Cochain.units_smul_v, Cochain.units_smul_v, Cochain.units_smul_v, Cochain.shift_v',
    Cochain.shift_v', Cochain.shift_v',
    dgComp_v k _ _ h (i + n) (i + p + n) (j + n) (by omega) (by omega)]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, ← Int.negOnePow_add, ← h]
  congr 2
  ring

/-- The shift by `n`, as a DG functor on cochain complexes. -/
private def shiftDGFunctor (n : ℤ) : EnrichedFunctor (Cochains k) (Cochains k) (Cochains k) :=
  EnrichedFunctor.ofDGMap (fun K ↦ K⟦n⟧) (shiftMap n) (shiftMap_dgDifferential n) (shiftMap_dgId n)
    (shiftMap_dgComp n)

/-- The shift by `n` of a right DG module. -/
private def shiftModule (M : RightModule k C) (n : ℤ) : RightModule k C :=
  ⟨M.toEnrichedFunctor.comp (Cochains k) (shiftDGFunctor n)⟩

private theorem shiftModule_dgMap (M : RightModule k C) (n : ℤ) {x y : Cᵒᵖ} {p : ℤ}
    (a : DGHom k p x y) :
    (shiftModule M n).toEnrichedFunctor.dgMap p a = shiftMap n p (M.toEnrichedFunctor.dgMap p a) :=
  (EnrichedFunctor.comp_dgMap _ (shiftDGFunctor n) a).trans <|
    EnrichedFunctor.dgMap_ofDGMap _ (shiftMap n) (shiftMap_dgDifferential n) (shiftMap_dgId n)
      (shiftMap_dgComp n) p _

/-- The degree-`n` identification of the shift of a complex by `n` with that complex. -/
private def unshiftCochain (K : Cochains k) (n : ℤ) : DGHom k n (K⟦n⟧ : Cochains k) K :=
  ((Cochain.ofHom (𝟙 (K⟦n⟧ : Cochains k))).rightUnshift n (zero_add n) : Cochain _ _ n)

private theorem unshiftCochain_v (K : Cochains k) (n p q : ℤ) (h : p + n = q) :
    (unshiftCochain K n : Cochain _ _ n).v p q h = (K.shiftFunctorObjXIso n p q h.symm).hom := by
  rw [unshiftCochain, Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p), Cochain.ofHom_v]
  simp

private theorem dgComp_shiftMap_unshiftCochain {K L : Cochains k} (n : ℤ) {p m : ℤ}
    (a : DGHom k p K L) (h : p + n = m) (h' : n + p = m) :
    dgComp k (shiftMap n p a) (unshiftCochain L n) h =
      (p * n).negOnePow • dgComp k (unshiftCochain K n) a h' := by
  refine Cochain.ext _ _ fun i j hij ↦ ?_
  obtain rfl : j = i + p + n := by omega
  rw [Cochain.units_smul_v, dgComp_v k _ _ h i (i + p) _ rfl (by omega),
    dgComp_v k _ _ h' i (i + n) _ rfl (by omega), shiftMap_apply, Cochain.units_smul_v,
    Cochain.shift_v', unshiftCochain_v, unshiftCochain_v]
  simp [mul_comm n p]

/-- The degree-`n` identification of the shift of a DG module by `n` with that module. -/
private def unshift (M : RightModule k C) (n : ℤ) : DGHom k n (shiftModule M n) M :=
  (DGFunctor.dgHomEquiv k (shiftModule M n) M n).symm
    ⟨fun x ↦ unshiftCochain (M.toEnrichedFunctor.obj x) n,
      DGFunctor.mem_natTransSubmodule.2 <| DGFunctor.isNatural_def.2 fun _ _ _ _ a h h' ↦ by
        rw [shiftModule_dgMap]
        exact dgComp_shiftMap_unshiftCochain n (M.toEnrichedFunctor.dgMap _ a) h h'⟩

private theorem dgApp_unshift (M : RightModule k C) (n : ℤ) (x : Cᵒᵖ) :
    DGFunctor.dgApp k n x (unshift M n) = unshiftCochain (M.toEnrichedFunctor.obj x) n :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

private theorem dgDifferential_unshift (M : RightModule k C) (n : ℤ) :
    dgDifferential k n (unshift M n) = 0 := by
  refine DGFunctor.dgHom_ext k fun x ↦ ?_
  rw [DGFunctor.dgApp_dgDifferential, dgApp_unshift, map_zero, dgDifferential_linearHomComplex,
    unshiftCochain, Cochain.δ_rightUnshift _ n (zero_add n) (n + 1) 1 (by omega), δ_ofHom,
    Cochain.rightUnshift_zero, smul_zero]

/-! ### The projection of a cone onto the target -/

section Cone

variable {M N : RightModule k C} (f : M ⟶ N)

/-- The degree-zero projection of the cone of `f : M ⟶ N` onto `N`, with components
`mappingCone.snd`. -/
private def coneSnd : DGHom k 0 (coneModule f) N :=
  (DGFunctor.dgHomEquiv k (coneModule f) N 0).symm
    ⟨fun x ↦ (mappingCone.snd (moduleComponent f x) : DGHom k 0 _ _),
      DGFunctor.mem_natTransSubmodule.2 <| DGFunctor.isNatural_def.2 fun x y p m a h₁ h₂ ↦ by
        obtain rfl : p = m := by omega
        refine Cochain.ext _ _ fun r r' h ↦ ?_
        rw [dgComp_v k _ _ h₁ r r' r' h (add_zero r'), Cochain.units_smul_v,
          dgComp_v k _ _ h₂ r r r' (add_zero r) h, coneModule_dgMap_v, coneAction]
        simp⟩

private theorem dgApp_coneSnd (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (coneSnd f) = mappingCone.snd (moduleComponent f x) :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

private theorem dgApp_coneProjection (x : Cᵒᵖ) :
    DGFunctor.dgApp k 1 x (coneProjection f) = (mappingCone.fst (moduleComponent f x)).val :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

private theorem dgDifferential_coneSnd :
    dgDifferential k 0 (coneSnd f) =
      -dgComp k (coneProjection f) (moduleCycle f) (add_zero 1) := by
  refine DGFunctor.dgHom_ext k fun x ↦ ?_
  rw [DGFunctor.dgApp_dgDifferential, map_neg, DGFunctor.dgApp_dgComp, dgApp_coneSnd,
    dgApp_coneProjection, dgApp_moduleCycle, dgDifferential_linearHomComplex,
    dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
  exact mappingCone.δ_snd _

private theorem moduleComponent_coneInclusion (x : Cᵒᵖ) :
    moduleComponent (coneInclusion f) x = mappingCone.inr (moduleComponent f x) := by
  ext1 i
  rw [moduleComponent_f, coneInclusion, DGNatTrans.dgApp_ofDGApp]
  exact Cochain.ofHom_v _ i

private theorem dgComp_coneInclusion_coneSnd :
    dgComp k (moduleCycle (coneInclusion f)) (coneSnd f) (add_zero 0) = dgId k N := by
  refine DGFunctor.dgHom_ext k fun x ↦ ?_
  rw [DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgId, dgApp_moduleCycle, dgApp_coneSnd,
    moduleComponent_coneInclusion, dgComp_linearHomComplex, dgId_linearHomComplex, mul_zero,
    Int.negOnePow_zero, one_smul]
  exact mappingCone.inr_snd _

private theorem dgComp_coneInclusion_coneProjection :
    dgComp k (moduleCycle (coneInclusion f)) (coneProjection f) (zero_add 1) = 0 := by
  refine DGFunctor.dgHom_ext k fun x ↦ ?_
  rw [DGFunctor.dgApp_dgComp, map_zero, dgApp_moduleCycle, dgApp_coneProjection,
    moduleComponent_coneInclusion, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  exact mappingCone.inr_fst _

end Cone

/-! ### Maps out of cofibrant DG modules -/

private theorem acyclic_mappingCone {K L : Cochains k} (φ : K ⟶ L) (h : QuasiIso φ) :
    (mappingCone φ).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  refine ((HomotopyCategory.subcategoryAcyclic _).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)).1 ?_
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff φ).2 h

private theorem quasiIso_of_homotopy {K L : Cochains k} {φ ψ : K ⟶ L} (h : Homotopy φ ψ)
    [QuasiIso ψ] : QuasiIso φ :=
  ⟨fun i ↦ (quasiIsoAt_iff_isIso_homologyMap φ i).2 (by rw [h.homologyMap_eq]; infer_instance)⟩

/-- The projection onto `A` of the cone of the identity of `A⟦-1⟧`. -/
private def pathProjection (A : RightModule k C) : coneModule (𝟙 (shiftModule A (-1))) ⟶ A :=
  ofCycle (dgComp k (coneProjection _) (unshift A (-1)) (add_neg_cancel 1)) (by
    rw [dgDifferential_dgComp, dgDifferential_coneProjection, dgDifferential_unshift, zero_dgComp,
      dgComp_zero, smul_zero, add_zero])

private theorem moduleCycle_pathProjection_mem_dgBoundaries (A : RightModule k C) :
    moduleCycle (pathProjection A) ∈ dgBoundaries k _ A := by
  refine (mem_dgBoundaries k).2
    ⟨-dgComp k (coneSnd _) (unshift A (-1)) (zero_add (-1)), ?_⟩
  rw [map_neg, dgDifferential_dgComp, dgDifferential_unshift, dgComp_zero, smul_zero, add_zero,
    dgDifferential_coneSnd, moduleCycle_id, dgComp_dgId, neg_dgComp, neg_neg, pathProjection,
    moduleCycle_ofCycle]

private theorem isModuleTrivialFibration_pathProjection {A : RightModule k C}
    (hA : ∀ x : Cᵒᵖ, (A.toEnrichedFunctor.obj x).Acyclic) :
    IsModuleTrivialFibration (pathProjection A) := by
  intro x
  refine ⟨⟨fun i ↦ (quasiIsoAt_iff_exactAt _ i ?_).2 (hA x i)⟩, fun i y ↦ ?_⟩
  · exact acyclic_mappingCone (moduleComponent (𝟙 (shiftModule A (-1))) x)
      (by rw [moduleComponent_id]; infer_instance) i
  · let e : ((shiftModule A (-1)).toEnrichedFunctor.obj x).X (i + 1) ≅
        (A.toEnrichedFunctor.obj x).X i :=
      (A.toEnrichedFunctor.obj x).shiftFunctorObjXIso (-1) (i + 1) i (by omega)
    let j : ((shiftModule A (-1)).toEnrichedFunctor.obj x).X (i + 1) ⟶
        ((coneModule (𝟙 (shiftModule A (-1)))).toEnrichedFunctor.obj x).X i :=
      (mappingCone.inl (moduleComponent (𝟙 (shiftModule A (-1))) x)).v (i + 1) i (by omega)
    have h : (e.inv ≫ j) ≫ (moduleComponent (pathProjection A) x).f i = -𝟙 _ := by
      rw [pathProjection, moduleComponent_ofCycle_f, DGFunctor.dgApp_dgComp, dgApp_coneProjection,
        dgApp_unshift, dgComp_v k _ _ (add_neg_cancel 1) i (i + 1) i rfl (by omega),
        unshiftCochain_v]
      simp [e, j]
    exact ⟨(e.inv ≫ j) (-y), by rw [← ConcreteCategory.comp_apply, h]; simp⟩

/-- A map from a cofibrant DG module to a pointwise acyclic DG module is null-homotopic. -/
private theorem moduleCycle_mem_dgBoundaries_of_acyclic {M A : RightModule k C}
    (hM : IsCofibrantModule M) (hA : ∀ x : Cᵒᵖ, (A.toEnrichedFunctor.obj x).Acyclic) (a : M ⟶ A) :
    moduleCycle a ∈ dgBoundaries k M A := by
  obtain ⟨g, rfl⟩ := hM _ _ _ (isModuleTrivialFibration_pathProjection hA) a
  rw [moduleCycle_comp]
  exact dgCompZero_mem_dgBoundaries_of_right k (moduleCycle_mem g)
    (moduleCycle_pathProjection_mem_dgBoundaries A)

/-- A map out of a cofibrant DG module factors, up to homotopy, through any pointwise
quasi-isomorphism to its target. -/
private theorem exists_comp_sub_mem_dgBoundaries {M X Y : RightModule k C}
    (hM : IsCofibrantModule M) (f : X ⟶ Y) (hf : ∀ x : Cᵒᵖ, QuasiIso (moduleComponent f x))
    (c : M ⟶ Y) :
    ∃ g : M ⟶ X, moduleCycle (g ≫ f) - moduleCycle c ∈ dgBoundaries k M Y := by
  obtain ⟨h, hh⟩ := (mem_dgBoundaries k).1 (moduleCycle_mem_dgBoundaries_of_acyclic hM
    (fun x ↦ acyclic_mappingCone _ (hf x)) (c ≫ coneInclusion f))
  rw [moduleCycle_comp, dgCompZero_def] at hh
  have h₁ : dgDifferential k 0 (-dgComp k h (coneProjection f) (neg_add_cancel 1)) = 0 := by
    rw [map_neg]
    refine neg_eq_zero.2 ((dgDifferential_dgComp k h (coneProjection f) _).trans ?_)
    rw [hh, dgDifferential_coneProjection, dgComp_zero, smul_zero, add_zero,
      dgComp_assoc k _ _ _ (zero_add 0) (zero_add 1) (by omega),
      dgComp_coneInclusion_coneProjection, dgComp_zero]
  refine ⟨ofCycle _ h₁, (mem_dgBoundaries k).2 ⟨-dgComp k h (coneSnd f) (add_zero (-1)), ?_⟩⟩
  rw [map_neg, moduleCycle_comp, moduleCycle_ofCycle]
  refine (congrArg Neg.neg (dgDifferential_dgComp k h (coneSnd f) _)).trans ?_
  rw [hh, dgDifferential_coneSnd, dgCompZero_def,
    dgComp_assoc k _ _ _ (zero_add 0) (add_zero 0) (by omega), dgComp_coneInclusion_coneSnd,
    dgComp_dgId, dgComp_neg, neg_dgComp,
    dgComp_assoc k h _ _ (neg_add_cancel 1) (add_zero 1) (by omega), Int.negOnePow_neg,
    Int.negOnePow_one]
  simp only [Units.neg_smul, one_smul, neg_neg]
  abel

/-- Let `M` and `N` be cofibrant right DG modules over a DG category over a commutative ring, and
let `f : M ⟶ N` be a map of DG modules whose component at every object is a quasi-isomorphism. Then
the class of `f` in the homotopy category of right DG modules is an isomorphism. -/
public theorem isIso_homOf_homEquivDGCycles {M N : RightModule k C} (hM : IsCofibrantModule M)
    (hN : IsCofibrantModule N) (f : M ⟶ N) (hf : ∀ x : Cᵒᵖ, QuasiIso (moduleComponent f x)) :
    IsIso (DGHomotopyCategory.homOf k _ (DGFunctor.homEquivDGCycles k M N f).property) := by
  obtain ⟨g, hg⟩ := exists_comp_sub_mem_dgBoundaries hN f hf (𝟙 N)
  obtain ⟨f', hf'⟩ := exists_comp_sub_mem_dgBoundaries hM g (fun x ↦ by
    obtain ⟨h⟩ := nonempty_homotopy_moduleComponent hg x
    rw [moduleComponent_comp, moduleComponent_id] at h
    have := hf x
    have := quasiIso_of_homotopy h
    exact quasiIso_of_comp_right _ (moduleComponent f x)) (𝟙 M)
  rw [moduleCycle_comp, moduleCycle_id, ← homOf_comp_eq_id_iff k (moduleCycle_mem _)
    (moduleCycle_mem _)] at hg hf'
  have e : DGHomotopyCategory.homOf k _ (moduleCycle_mem f') =
      DGHomotopyCategory.homOf k _ (moduleCycle_mem f) := by
    rw [← Category.comp_id (DGHomotopyCategory.homOf k _ (moduleCycle_mem f')), ← hg,
      ← Category.assoc, hf', Category.id_comp]
  exact ⟨_, e ▸ hf', hg⟩

end MathlibExt.CategoryTheory.DGModuleHomotopyEquivalence
