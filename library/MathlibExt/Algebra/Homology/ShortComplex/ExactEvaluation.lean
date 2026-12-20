/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Exactness through evaluation of a functor-category short complex

Exactness is checked through the native kernel lift. Its evaluation differs from the
kernel lift of the evaluated row only by the canonical kernel comparison, which is
invertible because evaluation preserves kernels. Thus exactness is equivalent to
exactness at every object, with no bound on the indexing category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vE uE

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : ShortComplex (J ⥤ E))

/-- Evaluation of the global kernel lift is the pointwise lift through its native kernel chart. -/
theorem kernelLift_evaluation_comparison (j : J) :
    (kernel.lift S.g S.f S.zero).app j ≫ kernelComparison S.g ((evaluation J E).obj j) =
      kernel.lift (S.g.app j) (S.f.app j)
        (by simpa only [NatTrans.comp_app, NatTrans.zero_app] using
          congrArg (fun q => q.app j) S.zero) :=
  map_lift_kernelComparison S.g ((evaluation J E).obj j) S.f S.zero

/-- A functor-category short complex is exact exactly when every evaluated row is exact. -/
theorem exact_iff_evaluation :
    S.Exact ↔ ∀ j : J, (S.map ((evaluation J E).obj j)).Exact := by
  rw [S.exact_iff_epi_kernel_lift, NatTrans.epi_iff_epi_app]
  apply forall_congr'
  intro j
  rw [(S.map ((evaluation J E).obj j)).exact_iff_epi_kernel_lift]
  haveI : IsIso (kernelComparison S.g ((evaluation J E).obj j)) := inferInstance
  apply (MorphismProperty.epimorphisms E).arrow_mk_iso_iff
  exact Arrow.isoMk (Iso.refl _)
    (asIso (kernelComparison S.g ((evaluation J E).obj j))) (by
      simpa only [Category.id_comp] using (S.kernelLift_evaluation_comparison j).symm)

end CategoryTheory.ShortComplex
