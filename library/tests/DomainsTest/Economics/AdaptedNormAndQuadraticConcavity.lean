/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.AdaptedNormAndQuadraticConcavity
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# Tests for adapted norms and quadratic concavity
-/

open Economics.BasicEconomy WantedExt.Economics.BasicEconomyWanted

namespace DomainsTest.Economics.AdaptedNormAndQuadraticConcavity

/-- Restricting the derivative domain does not shrink the interval of test bundles. -/
example {m : ℕ} {X : Type*} [Lattice X] [AddCommGroup X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [TopologicalSpace X] [T2Space X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {u : Fin m → X → ℝ} {e : Fin m → X} (hb : (basicEconomyPredicates m X u e).IsBasic)
    {p : Seminorm ℝ X} {U : X → ℝ} {Y Z : Set X} (h : IsAdaptedNormOn hb p U Y)
    (hZY : Z ⊆ Y) : IsAdaptedNormOn hb p U Z := by
  obtain ⟨hp, hτ, D, B, C, hd, hB, hC⟩ := h
  exact ⟨hp, hτ, D, B, C, fun x hx => hd x (hZY hx), fun x hx => hB x (hZY hx),
    fun x hx y hy => hC x (hZY hx) y (hZY hy)⟩

/-- At the cone boundary, a constant utility meets the quadratic bound on a singleton. -/
example : IsQuadraticallyConcaveOn (normSeminorm ℝ ℝ) (fun _ => 0) {0} := by
  refine ⟨fun _ hx => norm_eq_zero.mp hx, concaveOn_const _ (convex_Ici (0 : ℝ)),
    fun _ => 0, 1, one_pos, ?_, ?_⟩
  · rintro x (rfl : x = 0)
    exact ⟨show (0 : ℝ) ≤ 0 from le_rfl,
      fun _ _ => (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt⟩
  · rintro x (rfl : x = 0) y (rfl : y = 0)
    simp

/-- Even for an empty derivative domain, the zero seminorm on the real line is not a norm. -/
example : ¬ IsQuadraticallyConcaveOn (0 : Seminorm ℝ ℝ) (fun _ => 0) ∅ :=
  fun h => one_ne_zero (h.1 1 rfl)

end DomainsTest.Economics.AdaptedNormAndQuadraticConcavity
