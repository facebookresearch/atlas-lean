/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupHyperbolic
import MathlibExt.GroupTheory.HyperbolicGroupIsDeltaHyperbolicOfIsHyperbolic
import MathlibExt.GroupTheory.HyperbolicGroupFinitelyPresented

namespace MathlibExtTest.GroupTheory.HyperbolicGroupIsDeltaHyperbolicOfIsHyperbolic

open MathlibExt.GroupTheory.HyperbolicGroupWanted

/-- The free group on two generators is word-hyperbolic, witnessed by its free basis. -/
theorem freeGroup_two_isHyperbolic : Group.IsHyperbolic (FreeGroup (Fin 2)) :=
  ⟨Fin 2, inferInstance, ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩, 0,
    freeGroup_isDeltaHyperbolic_zero (Fin 2)⟩

/-- The redundant generating family `a, b, a * b` of the free group on `a, b`, indexed by
`Option (Fin 2)`; it is not a free basis of the free group. -/
noncomputable def redundant : Group.Generators (FreeGroup (Fin 2)) (Option (Fin 2)) where
  val o := o.elim (FreeGroup.of 0 * FreeGroup.of 1) FreeGroup.of
  closure_eq_top := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of]
    exact Subgroup.closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨some i, rfl⟩)

/-- The free basis `a, a * b` of the free group on `a, b`, indexed by `Bool`; it does not contain
the generator `b` of the basis witnessing hyperbolicity. -/
noncomputable def otherBasis : Group.Generators (FreeGroup (Fin 2)) Bool where
  val b := cond b (FreeGroup.of 0 * FreeGroup.of 1) (FreeGroup.of 0)
  closure_eq_top := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of]
    refine Subgroup.closure_le _ |>.mpr ?_
    have h0 : FreeGroup.of (0 : Fin 2) ∈
        Subgroup.closure (Set.range fun b => cond b (FreeGroup.of 0 * FreeGroup.of 1)
          (FreeGroup.of (0 : Fin 2))) :=
      Subgroup.subset_closure ⟨false, rfl⟩
    have h01 : FreeGroup.of 0 * FreeGroup.of 1 ∈
        Subgroup.closure (Set.range fun b => cond b (FreeGroup.of 0 * FreeGroup.of 1)
          (FreeGroup.of (0 : Fin 2))) :=
      Subgroup.subset_closure ⟨true, rfl⟩
    have h1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ h0) h01
    rw [inv_mul_cancel_left] at h1
    rintro _ ⟨i, rfl⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1

-- A redundant generating family (three generators) of a free group of rank two.
example : ∃ δ : ℝ,
    @Metric.IsDeltaHyperbolic (FreeGroup (Fin 2)) redundant.normedGroup.toPseudoMetricSpace δ :=
  isDeltaHyperbolic_of_isHyperbolic freeGroup_two_isHyperbolic redundant

-- A different free basis, indexed by another type than the witnessing basis.
example : ∃ δ : ℝ,
    @Metric.IsDeltaHyperbolic (FreeGroup (Fin 2)) otherBasis.normedGroup.toPseudoMetricSpace δ :=
  isDeltaHyperbolic_of_isHyperbolic freeGroup_two_isHyperbolic otherBasis

/-- Corollary: in a word-hyperbolic group, the word metric of every finite generating family is
Gromov-hyperbolic. -/
theorem isGromovHyperbolic_of_isHyperbolic {G ι : Type*} [Group G] [Finite ι]
    (h : Group.IsHyperbolic G) (P : Group.Generators G ι) :
    @Metric.IsGromovHyperbolic G P.normedGroup.toPseudoMetricSpace :=
  isDeltaHyperbolic_of_isHyperbolic h P

-- The redundant family again, through the corollary.
example :
    @Metric.IsGromovHyperbolic (FreeGroup (Fin 2)) redundant.normedGroup.toPseudoMetricSpace :=
  isGromovHyperbolic_of_isHyperbolic freeGroup_two_isHyperbolic redundant

end MathlibExtTest.GroupTheory.HyperbolicGroupIsDeltaHyperbolicOfIsHyperbolic
