/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleCone

/-!
# Module maps from coefficient chain maps

A chain map at each object defines a map of right DG modules if it commutes with the action of
all homogeneous arrows, in every degree. Its evaluation recovers each specified chain map.
-/

public noncomputable section

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} {M N : RightModule k C}

/-- Evaluation of the identity of a right module is the identity chain map at each object. -/
theorem component_id (A : RightModule k C) (x : Cᵒᵖ) : moduleComponent (𝟙 A) x = 𝟙 _ :=
  (moduleEvaluationFunctor x).map_id A

/-- Compatibility of a family of coefficient maps with the action on homogeneous components. -/
abbrev MapCompatible (M N : RightModule k C) (φ : ∀ x, M.toEnrichedFunctor.obj x ⟶
    N.toEnrichedFunctor.obj x) := ∀ {x y : Cᵒᵖ} (p : ℤ) (a : DGHom k p x y) (i j : ℤ)
      (h : i + p = j), (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h ≫ (φ y).f j =
        (φ x).f i ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h

variable (φ : ∀ x, M.toEnrichedFunctor.obj x ⟶ N.toEnrichedFunctor.obj x) (hφ : MapCompatible M N φ)

private theorem pointwise_closed (x : Cᵒᵖ) : (Cochain.ofHom (φ x) : DGHom k 0
    (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x)) ∈
      dgCycles k (M.toEnrichedFunctor.obj x) (N.toEnrichedFunctor.obj x) :=
  (mem_dgCycles k).2 ((dgDifferential_linearHomComplex k 0 _).trans (δ_ofHom _))

include hφ in
private theorem pointwise_natural {x y : Cᵒᵖ} (p : ℤ) (a : DGHom k p x y) :
    dgComp k (M.toEnrichedFunctor.dgMap p a) (Cochain.ofHom (φ y) : DGHom k 0 _
      (N.toEnrichedFunctor.obj y)) (add_zero p) = dgComp k (Cochain.ofHom (φ x) :
      DGHom k 0 (M.toEnrichedFunctor.obj x) _) (N.toEnrichedFunctor.dgMap p a) (zero_add p) := by
  apply Cochain.ext
  intro i j h
  simpa only [dgComp_linearHomComplex, mul_zero, zero_mul, Int.negOnePow_zero, one_smul,
    Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v] using! hφ p a i j h

/-- Assemble an action-compatible family of chain maps into a closed map of right DG modules. -/
def ofPointwise : M ⟶ N :=
  DGNatTrans.ofDGApp (fun x ↦ Cochain.ofHom (φ x)) (pointwise_closed φ) (pointwise_natural φ hφ)

/-- The closed map has the specified chain map at each point. -/
theorem ofPointwise_component (x : Cᵒᵖ) : moduleComponent (ofPointwise φ hφ) x = φ x := by
  ext1 i
  change ((ofPointwise φ hφ).dgApp x : Cochain _ _ 0).v i i _ = _
  rw [show (ofPointwise φ hφ).dgApp x = Cochain.ofHom (φ x) from
    DGNatTrans.dgApp_ofDGApp _ (pointwise_closed φ) (pointwise_natural φ hφ) _]
  rfl

end MathlibExt.CategoryTheory.DGModuleConeShiftModels
