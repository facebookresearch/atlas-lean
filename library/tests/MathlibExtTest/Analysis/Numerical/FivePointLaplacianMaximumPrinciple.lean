/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.FivePointLaplacianMaximumPrinciple
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.Analysis.Numerical.FivePointLaplacianMaximumPrinciple

open MathlibExt.Analysis.Numerical.FivePointLaplacian

-- Every solution of the discrete Dirichlet problem with zero data vanishes.
example (u : ↥(closedMesh 3) → ℝ)
    (hu : IsDiscreteDirichletSolution 3 (fun _ => 0) (fun _ => 0) u) : u = fun _ => 0 := by
  have hz : IsDiscreteDirichletSolution 3 (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
    refine (isDiscreteDirichletSolution_iff _ _ _ _).mpr ⟨fun p => ?_, fun _ => rfl⟩
    rw [fivePointLaplacian_apply]
    norm_num
  exact ((discrete_maximum_principle 3 (by norm_num)).2.2 _ _).unique hu hz

-- Two closed-mesh functions with the same discrete Laplacian and the same boundary values agree.
example (u u' : ↥(closedMesh 4) → ℝ)
    (hΔ : fivePointLaplacian 4 u = fivePointLaplacian 4 u')
    (hb : ∀ p : ↥(boundaryMesh 4),
      u ⟨p.val, (mem_closedMesh_iff 4 p.val).mpr (.inr p.property)⟩ =
        u' ⟨p.val, (mem_closedMesh_iff 4 p.val).mpr (.inr p.property)⟩) : u = u' :=
  ((discrete_maximum_principle 4 (by norm_num)).2.2 (fivePointLaplacian 4 u')
    (fun p => u' ⟨p.val, (mem_closedMesh_iff 4 p.val).mpr (.inr p.property)⟩)).unique
    ((isDiscreteDirichletSolution_iff _ _ _ _).mpr ⟨fun p => congrFun hΔ p, hb⟩)
    ((isDiscreteDirichletSolution_iff _ _ _ _).mpr ⟨fun _ => rfl, fun _ => rfl⟩)

-- A function with nonnegative discrete Laplacian whose interior and boundary maxima agree is
-- constant, and conversely a constant function has equal maxima.
example (v : ↥(closedMesh 5) → ℝ) (hv : ∀ p, 0 ≤ fivePointLaplacian 5 v p)
    (heq : (⨆ p : ↥(interiorMesh 5),
        v ⟨p.val, (mem_closedMesh_iff 5 p.val).mpr (.inl p.property)⟩) =
      ⨆ q : ↥(boundaryMesh 5),
        v ⟨q.val, (mem_closedMesh_iff 5 q.val).mpr (.inr q.property)⟩) :
    ∃ c, ∀ x, v x = c :=
  (((discrete_maximum_principle 5 (by norm_num)).1 v hv).2).mp heq

example (c : ℝ) :
    (⨅ p : ↥(interiorMesh 2),
        (fun _ : ↥(closedMesh 2) => c)
          ⟨p.val, (mem_closedMesh_iff 2 p.val).mpr (.inl p.property)⟩) =
      ⨅ q : ↥(boundaryMesh 2),
        (fun _ : ↥(closedMesh 2) => c)
          ⟨q.val, (mem_closedMesh_iff 2 q.val).mpr (.inr q.property)⟩ := by
  have h : ∀ p, fivePointLaplacian 2 (fun _ => c) p ≤ 0 := fun p => by
    rw [fivePointLaplacian_apply, show c + c + c + c - 4 * c = 0 by ring, zero_div]
  exact (((discrete_maximum_principle 2 le_rfl).2.1 _ h).2).mpr ⟨c, fun _ => rfl⟩

/--
info: 'MathlibExt.Analysis.Numerical.FivePointLaplacian.discrete_maximum_principle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discrete_maximum_principle

end MathlibExtTest.Analysis.Numerical.FivePointLaplacianMaximumPrinciple
