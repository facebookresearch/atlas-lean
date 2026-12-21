/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPrescribedCycleCount

/-! # Tests for the prescribed-cycle derivative formula -/

open MetaMathlibExt PowerSeries

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianPrescribedCycleCount

-- A fixed point has a singleton orbit, not an empty one.
example {n : ℕ} (i : Fin n) : orbitFinset (1 : Equiv.Perm (Fin n)) i = {i} := by
  ext j
  rw [mem_orbitFinset, Equiv.Perm.sameCycle_one, Finset.mem_singleton, eq_comm]

-- An empty complement contributes no extra cycles.
example (n : ℕ) (p : Equiv.Perm (Fin n)) :
    cycleQuotientCount (spliceBlocks Finset.univ (by simp :
      (Finset.univ : Finset (Fin n)).card = n) (by simp) p (1 : Equiv.Perm (Fin 0))) =
      cycleQuotientCount p := by
  rw [cycleQuotientCount_splice, cycleQuotientCount_eq (1 : Equiv.Perm (Fin 0))]
  simp

variable (x : ℚ) (L : PowerSeries ℚ) (hL0 : constantCoeff L = 0)
  (hL : subst L (exp ℚ) = permExcedanceCycleEGF (fun _ _ => True) x 1)

include hL0 hL

-- With no marks there is no restriction on the length function.
example : permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 0) x 1 = 1 := by
  have h := prescribedCyclePermEGF_cycleCount_iterate_derivative x 0 0 (fun _ => 0)
    (by simp) le_rfl L hL0 hL
  ext n
  have hc := congrArg (coeff n) h
  simp only [Function.iterate_zero_apply, coeff_permExcedanceCycleEGF] at hc ⊢
  simpa [FirstPointsInDistinctCycles] using hc

-- Both cycles are marked transpositions; no logarithmic factor remains.
example : (derivative (R := ℚ))^[2]
    (permExcedanceCycleEGF (fun n σ => (FirstPointsInDistinctCycles 2 n σ ∧
      ∀ i : Fin n, i.val < 2 → (Finset.univ.filter (σ.SameCycle i)).card = 2) ∧
      cycleQuotientCount σ = 2) x 1) = C (x ^ 2) * X ^ 2 := by
  have h := prescribedCyclePermEGF_cycleCount_iterate_derivative x 2 2 (fun _ => 2)
    (by simp) le_rfl L hL0 hL
  simpa [Finset.prod_range_succ, excedanceCount, pow_two] using h

-- With one marked transposition and one free cycle, the latter contributes `L`.
example : derivative (permExcedanceCycleEGF (fun n σ => (FirstPointsInDistinctCycles 1 n σ ∧
      ∀ i : Fin n, i.val < 1 → (Finset.univ.filter (σ.SameCycle i)).card = 2) ∧
      cycleQuotientCount σ = 2) x 1) = C x * X * L := by
  simpa [excedanceCount] using prescribedCyclePermEGF_cycleCount_iterate_derivative x 1 2
    (fun _ => 2) (by simp) (by decide) L hL0 hL

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianPrescribedCycleCount
