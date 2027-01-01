/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.Representables
public import MathlibExt.CategoryTheory.DGPerfectExtension.CellRealization
public import MathlibExt.CategoryTheory.DGPerfectExtension.GradedIsomorphism
public import MathlibExt.CategoryTheory.DGModuleCone

/-!
# Representables as one-term cells

The map from a representable to the corresponding native one-term cell is pointwise
invertible. Inverses of its component chain maps are again DG natural.
-/

@[expose] public noncomputable section

open MathlibExt.CategoryTheory
open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open CochainComplex.HomComplex
namespace MathlibExt.DGPerfectExtension
universe u
variable {k : Type u} [CommRing k] {C : DGCat k}

private theorem module_ext {M N : RightModule k C} {a b : M ⟶ N}
    (e : ∀ x, moduleComponent a x = moduleComponent b x) : a = b :=
  DGNatTrans.ext_dgApp fun x => Cochain.ext₀ _ _ fun i => congrArg
      (fun g => HomologicalComplex.Hom.f g i) (e x)

private def inversePoint {M N : RightModule k C} (a : M ⟶ N) (h : ∀ x, IsIso
    (moduleComponent a x)) : N ⟶ M := by
  let eta x := (asIso (moduleComponent a x)).inv
  refine DGNatTrans.ofDGApp (fun x => Cochain.ofHom (eta x)) ?_ ?_
  · intro x
    exact (mem_dgCycles k).mpr ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))
  · intro x y n b
    refine Cochain.ext _ _ fun i j hdeg => ?_
    rw [dgComp_v k _ _ _ i j j hdeg (add_zero j), dgComp_v k _ _ _ i i j (add_zero i) hdeg]
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_v]
    let hx := (HomologicalComplex.eval _ _ i).mapIso (asIso (moduleComponent a x))
    let hy := (HomologicalComplex.eval _ _ j).mapIso (asIso (moduleComponent a y))
    change _ ≫ hy.inv = hx.inv ≫ _
    apply (Iso.comp_inv_eq hy).mpr
    rw [Category.assoc]
    apply (Iso.eq_inv_comp hx).mpr
    exact (DGModuleConeShiftModels.moduleComponent_dgMap a b i j hdeg).symm

private theorem inversePoint_component {M N : RightModule k C} (a : M ⟶ N) (h : ∀ x, IsIso
    (moduleComponent a x))
    (x : Cᵒᵖ) : moduleComponent (inversePoint a h) x = inv (moduleComponent a x) := by
  ext1 i
  change (((inversePoint a h).dgApp x : Cochain _ _ 0).v i i _) = _
  unfold inversePoint
  generalize_proofs
  rw [DGNatTrans.dgApp_ofDGApp] <;> first | assumption | rfl

private def rawIso {M N : RightModule k C} (a : M ⟶ N) (h : ∀ x, IsIso (moduleComponent a x)) :
    M ≅ N where
  hom := a
  inv := inversePoint a h
  hom_inv_id := module_ext fun x => (moduleComponent_comp ..).trans <| by
    rw [inversePoint_component, IsIso.hom_inv_id]; exact ((moduleEvaluationFunctor x).map_id M).symm
  inv_hom_id := module_ext fun x => (moduleComponent_comp ..).trans <| by
    rw [inversePoint_component, IsIso.inv_hom_id]; exact ((moduleEvaluationFunctor x).map_id N).symm

/-- The restricted Yoneda DG functor on all twisted cells. -/
abbrev rawCell (C : DGCat k) := realize (rawCellEmbedding C)
private theorem pointIso (c : C) (x : Cᵒᵖ) : IsIso (moduleComponent (intoCell c) x) := by
  change IsIso (moduleComponent (intoCell c) (op x.unop))
  rw [intoCell_component]
  exact embedding_iso _ _

/-- The Yoneda module is strictly isomorphic to the native one-term cell module. -/
@[no_expose] def generatorIso (c : C) :
    (generator c).obj ≅ (rawCell C).obj ((rawCellEmbedding C).obj c) :=
  rawIso (intoCell c) (pointIso c)

/-- The forward map of the generator comparison is induced by the embedded identity. -/
theorem generatorIso_hom (c : C) : (generatorIso c).hom = intoCell c := by
  unfold generatorIso
  rfl

/-- The two mutually inverse closed homogeneous maps associated to a strict module isomorphism. -/
def grOfIso {M N : RightModule k C} (e : M ≅ N) : GrIso (k := k) M N 0 0 where
  degree := rfl
  hom := (asCycle e.hom).val
  inv := (asCycle e.inv).val
  closed_hom := (mem_dgCycles k).mp (asCycle e.hom).property
  closed_inv := (mem_dgCycles k).mp (asCycle e.inv).property
  hi := (dgCompZero_def k _ _).symm.trans <|
    (DGFunctor.homEquivDGCycles_comp k e.hom e.inv).symm.trans
      ((congrArg (fun a => (asCycle a).val) e.hom_inv_id).trans (DGFunctor.homEquivDGCycles_id ..))
  ih := (dgCompZero_def k _ _).symm.trans <|
    (DGFunctor.homEquivDGCycles_comp k e.inv e.hom).symm.trans
      ((congrArg (fun a => (asCycle a).val) e.inv_hom_id).trans (DGFunctor.homEquivDGCycles_id ..))

/-- The ordinary module map corresponding to a closed degree-zero homogeneous map. -/
def mapOfClosed {M N : RightModule k C} {a : DGHom k 0 M N} (h : dgDifferential k 0 a = 0) :
    M ⟶ N :=
  (DGFunctor.homEquivDGCycles k _ _).symm ⟨a, (mem_dgCycles k).mpr h⟩

/-- Taking the cycle of the ordinary map recovers the original closed homogeneous map. -/
theorem cycle_mapOfClosed {M N : RightModule k C} {a : DGHom k 0 M N} (h :
    dgDifferential k 0 a = 0) :
    (asCycle (mapOfClosed h)).val = a := congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _
        _).apply_symm_apply _)

/-- An inverse pair in degree zero gives a strict module isomorphism. -/
def isoOfGr {M N : RightModule k C} (e : GrIso (k := k) M N 0 0) : M ≅ N where
  hom := mapOfClosed e.closed_hom
  inv := mapOfClosed e.closed_inv
  hom_inv_id := (DGFunctor.homEquivDGCycles k _ _).injective <| Subtype.ext <| by
    rw [DGFunctor.homEquivDGCycles_comp, dgCompZero_def, cycle_mapOfClosed, cycle_mapOfClosed,
        DGFunctor.homEquivDGCycles_id]
    exact e.hi
  inv_hom_id := (DGFunctor.homEquivDGCycles k _ _).injective <| Subtype.ext <| by
    rw [DGFunctor.homEquivDGCycles_comp, dgCompZero_def, cycle_mapOfClosed, cycle_mapOfClosed,
        DGFunctor.homEquivDGCycles_id]
    exact e.ih

end MathlibExt.DGPerfectExtension
