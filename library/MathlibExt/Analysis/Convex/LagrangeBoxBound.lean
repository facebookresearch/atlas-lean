/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# A Lagrangian bound for box-constrained weighted sums

For `0 ≤ x v ≤ U v` with `∑ x v ≤ Q` and every multiplier `λ ≥ 0`,
`∑ x v f v ≤ λ Q + ∑ U v (f v - λ)⁺` (`Finset.sum_mul_le_lagrangian`): weak duality for the box
constraints and the capacity constraint, in the form of the Lagrange multiplier method of
H. Everett (*Operations Research*, 1963), formalized here. The general weak duality of
`MathlibExt.Analysis.Convex.LagrangeDuality` does not give this explicit form.
-/

@[expose] public section

namespace Finset

variable {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- If `0 ≤ x v ≤ U v` on `s`, `∑ x ≤ Q` and `0 ≤ λ`, then `∑ x f ≤ λ Q + ∑ U max 0 (f - λ)`. -/
theorem sum_mul_le_lagrangian (s : Finset ι) (x U f : ι → K) (Q lam : K)
    (hlam : 0 ≤ lam) (hx : ∀ v ∈ s, 0 ≤ x v ∧ x v ≤ U v) (hQ : ∑ v ∈ s, x v ≤ Q) :
    ∑ v ∈ s, x v * f v ≤ lam * Q + ∑ v ∈ s, U v * max 0 (f v - lam) := by
  calc ∑ v ∈ s, x v * f v
      = ∑ v ∈ s, (lam * x v + x v * (f v - lam)) :=
        Finset.sum_congr rfl fun v _ => by ring
    _ = lam * ∑ v ∈ s, x v + ∑ v ∈ s, x v * (f v - lam) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ lam * Q + ∑ v ∈ s, U v * max 0 (f v - lam) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hQ hlam) (Finset.sum_le_sum fun v hv => ?_)
        have ⟨hx0, hxU⟩ := hx v hv
        exact le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) hx0)
          (mul_le_mul_of_nonneg_right hxU (le_max_left 0 _))

end Finset
