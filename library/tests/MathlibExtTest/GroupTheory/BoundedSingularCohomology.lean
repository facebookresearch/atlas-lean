/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BoundedSingularCohomology

/-! # Bounded singular cohomology of the empty space and of a point -/

open MathlibExt.GroupTheory.BoundedSingularCohomology

noncomputable section

private abbrev T := boundedSingularCohomology.{0}

-- The least nonnegative bound is zero, even though there are no values to bound.
example (n : ℕ) (c : BoundedCochain Empty n) : ‖c‖ = 0 := by
  rw [T.cochain_norm]
  refine IsLeast.csInf_eq ⟨⟨le_rfl, fun σ => ?_⟩, fun _ h => h.1⟩
  exact (σ (Classical.arbitrary _)).elim

-- Constant one is a cocycle in degree zero, and its class still has norm one.
private def oneCocycle : cocycles Unit (T.complex Unit) 0 := by
  let c : BoundedCochain Unit 0 := BoundedContinuousFunction.const _ 1
  refine ⟨c, ?_⟩
  change (T.complex Unit).d 0 c = 0
  ext σ
  change cochain Unit 1 ((T.complex Unit).d 0 c) σ.ofTopology = 0
  rw [BoundedSingularComplex.cochain_d]
  simp [coboundary, Fin.sum_univ_two, cochain, c]

example : ‖(Submodule.Quotient.mk oneCocycle : Cohomology Unit (T.complex Unit) 0)‖ = 1 := by
  rw [T.quotient_norm]
  have hnorm : ‖oneCocycle.val‖ = 1 := by
    change ‖(BoundedContinuousFunction.const _ (1 : ℝ) : BoundedCochain Unit 0)‖ = 1
    have : Nonempty (WithDiscreteTopology (SingularSimplex Unit 0)) :=
      ⟨WithTopology.toTopology ⊥ (ContinuousMap.const _ ())⟩
    rw [BoundedContinuousFunction.norm_const_eq, norm_one]
  refine IsLeast.csInf_eq ⟨⟨oneCocycle, rfl, hnorm⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have h : c - oneCocycle = 0 := (Submodule.Quotient.eq _).mp hc
  rw [sub_eq_zero.mp h, hnorm]

-- The three faces of a 2-simplex contribute +1, -1, +1, not zero.
example (σ : SingularSimplex Unit 2) :
    cochain Unit 2 ((T.complex Unit).d 1 (BoundedContinuousFunction.const _ 1)) σ = 1 := by
  rw [BoundedSingularComplex.cochain_d]
  simp [coboundary, cochain, Fin.sum_univ_succ]
