/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.ProfiniteGroupCohomology

/-! # Invariants of the coefficients give degree-zero cohomology classes -/

open WantedExt.RepresentationTheory.ProfiniteGroupCohomology

universe u v

-- Non-vacuity: an invariant `a` of the coefficients gives the constant cochain, a cocycle (its
-- coboundary is `a - a`), and Mathlib's degree-zero isomorphism takes its class back to `a`.
example (G : ProfiniteGrp.{u}) (A : DiscreteGModules.ContinuousModule.{0, u, max u v} ℤ G)
    (a : coefficient G A) (ha : ∀ g : G, (coefficient G A).ρ g a = a) :
    ∃ z : LinearMap.ker ((profiniteGroupCohomology G A).differential 0),
      ((ContinuousCohomology.zeroIso (coefficient G A)).hom.hom
        ((profiniteGroupCohomology G A).cohomologyComparison 0 (Submodule.Quotient.mk z))).val =
          a := by
  set M := profiniteGroupCohomology G A
  have hx : ContinuousMap.const (Fin 1 → G) a ∈ (M.action 0).invariants :=
    (M.invariant_iff 0 _).mpr fun g _ => (ha g).symm
  refine ⟨⟨⟨_, hx⟩, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker]
    apply Subtype.ext
    ext t
    rw [M.differential_apply]
    simp [Fin.sum_univ_two]
  · rw [M.zeroComparison_apply]
    rfl
