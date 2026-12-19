/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeComparisonFamilies

/-!
# Reindexing filtered-range diagrams

An actual functor between preorder indexing categories pulls back the
original increasing filtrations. The resulting range and native cokernel
diagrams agree by identity components with precomposition by that functor.
The two projection transformations commute with these canonical identifications.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uI uJ

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) {I : Type uI} [Preorder I] {J : Type uJ} [Preorder J]
  (F : I → Submodule R M) (G : I → Submodule R N)
  (hF : Monotone F) (hG : Monotone G)
  (h : ∀ i, F i ≤ (G i).comap f) (E : J ⥤ I)

include hF in
/-- The original source filtration is increasing after an actual index functor. -/
theorem filteredRange_source_monotone_reindex : Monotone (F ∘ E.obj) :=
  fun i j hij => hF (E.map (homOfLE hij)).le

include hG in
/-- The original target filtration is increasing after an actual index functor. -/
theorem filteredRange_target_monotone_reindex : Monotone (G ∘ E.obj) :=
  fun i j hij => hG (E.map (homOfLE hij)).le

/-- Reindexing retains the original filtered-range diagram with identity components. -/
def filteredRangeDiagramReindexIso :
    E ⋙ f.filteredRangeDiagram G hG ≅
      f.filteredRangeDiagram (G ∘ E.obj)
        (filteredRange_target_monotone_reindex G hG E) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j a
    simp only [Category.id_comp, Category.comp_id]
    rfl)

/-- Reindexing retains the native cokernel diagram with identity components. -/
def filteredRangeCokernelDiagramReindexIso :
    E ⋙ f.filteredRangeCokernelDiagram F G hF hG h ≅
      f.filteredRangeCokernelDiagram (F ∘ E.obj) (G ∘ E.obj)
        (filteredRange_source_monotone_reindex F hF E)
        (filteredRange_target_monotone_reindex G hG E) (fun j => h (E.obj j)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j a
    simp only [Category.id_comp, Category.comp_id]
    rfl)

/-- The range-diagram identification has the original identity at every index. -/
@[simp]
theorem filteredRangeDiagramReindexIso_hom_app (j : J) :
    (f.filteredRangeDiagramReindexIso G hG E).hom.app j = 𝟙 _ := rfl

/-- The cokernel-diagram identification has the original identity at every index. -/
@[simp]
theorem filteredRangeCokernelDiagramReindexIso_hom_app (j : J) :
    (f.filteredRangeCokernelDiagramReindexIso F G hF hG h E).hom.app j = 𝟙 _ := rfl

/-- Original projections commute with the canonical reindexing identifications. -/
theorem filteredRangeProjectionNatTrans_reindex :
    whiskerLeft E (f.filteredRangeProjectionNatTrans F G hF hG h) ≫
        (f.filteredRangeCokernelDiagramReindexIso F G hF hG h E).hom =
      (f.filteredRangeDiagramReindexIso G hG E).hom ≫
        f.filteredRangeProjectionNatTrans (F ∘ E.obj) (G ∘ E.obj)
          (filteredRange_source_monotone_reindex F hF E)
          (filteredRange_target_monotone_reindex G hG E) (fun j => h (E.obj j)) := by
  apply NatTrans.ext
  funext j
  change cokernel.π (ModuleCat.ofHom
      (f.filteredRangeComparison (F (E.obj j)) (G (E.obj j)) (h (E.obj j)))) ≫ 𝟙 _ =
    𝟙 _ ≫ cokernel.π (ModuleCat.ofHom
      (f.filteredRangeComparison (F (E.obj j)) (G (E.obj j)) (h (E.obj j))))
  rw [Category.comp_id, Category.id_comp]

end LinearMap
