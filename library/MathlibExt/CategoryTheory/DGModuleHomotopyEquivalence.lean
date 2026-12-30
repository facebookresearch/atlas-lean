/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone
import MathlibExt.CategoryTheory.DGModuleAcyclicHom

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

private theorem dgApp_moduleCycle (f : M ⟶ N) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (moduleCycle f) = Cochain.ofHom (moduleComponent f x) := by
  rw [moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply, ← DGNatTrans.dgApp_eq_dgClosedHom]
  exact Cochain.ext₀ _ _ fun i ↦
    (moduleComponent_f f x i).symm.trans (Cochain.ofHom_v (moduleComponent f x) i).symm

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

/-! ### Maps out of cofibrant DG modules -/

private theorem quasiIso_of_homotopy {K L : Cochains k} {φ ψ : K ⟶ L} (h : Homotopy φ ψ)
    [QuasiIso ψ] : QuasiIso φ :=
  ⟨fun i ↦ (quasiIsoAt_iff_isIso_homologyMap φ i).2 (by rw [h.homologyMap_eq]; infer_instance)⟩

open DGModuleAcyclicHom (acyclic_dgHomComplex acyclic_coneModule dgDifferential_moduleCycle
  ofCycle moduleCycle_ofCycle coneSnd dgDifferential_coneSnd coneInclusion_comp_coneProjection
  coneInclusion_comp_coneSnd) in
/-- A map out of a cofibrant DG module factors, up to homotopy, through any pointwise
quasi-isomorphism to its target. -/
private theorem exists_comp_sub_mem_dgBoundaries {M X Y : RightModule k C}
    (hM : IsCofibrantModule M) (f : X ⟶ Y) (hf : ∀ x : Cᵒᵖ, QuasiIso (moduleComponent f x))
    (c : M ⟶ Y) :
    ∃ g : M ⟶ X, moduleCycle (g ≫ f) - moduleCycle c ∈ dgBoundaries k M Y := by
  obtain ⟨h, hh⟩ := (exactAt_iff_forall_exists_dgDifferential_eq k (p := -1)).mp
    (acyclic_dgHomComplex hM (acyclic_coneModule f hf) 0) _
    (dgDifferential_moduleCycle (c ≫ coneInclusion f))
  rw [moduleCycle_comp, dgCompZero_def] at hh
  have h₁ : dgDifferential k 0 (-dgComp k h (coneProjection f) (neg_add_cancel 1)) = 0 := by
    rw [map_neg]
    refine neg_eq_zero.2 ((dgDifferential_dgComp k h (coneProjection f) _).trans ?_)
    rw [hh, dgDifferential_coneProjection, dgComp_zero, smul_zero, add_zero,
      dgComp_assoc k _ _ _ (zero_add 0) (zero_add 1) (by omega),
      coneInclusion_comp_coneProjection, dgComp_zero]
  refine ⟨ofCycle _ h₁, (mem_dgBoundaries k).2 ⟨-dgComp k h (coneSnd f) (add_zero (-1)), ?_⟩⟩
  rw [map_neg, moduleCycle_comp, moduleCycle_ofCycle]
  refine (congrArg Neg.neg (dgDifferential_dgComp k h (coneSnd f) _)).trans ?_
  rw [hh, dgDifferential_coneSnd, dgCompZero_def,
    dgComp_assoc k _ _ _ (zero_add 0) (add_zero 0) (by omega), coneInclusion_comp_coneSnd,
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
