/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.PopulationDynamics.FollicleGrowth
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary and indexing tests for the follicle models -/

open OvarianFollicle Set
open scoped NNReal

-- At time zero the reserve has no product factors; the last stage has both 2/4 and 3/5.
example : linearProfile ![2, 3, 0] ![7, 1, 5] 10 0 0 = 10 ∧
    linearProfile ![2, 3, 0] ![7, 1, 5] 10 0 2 = 3 := by
  norm_num [linearProfile, Finset.prod_filter, Fin.prod_univ_two]

-- With no activation the linear profile vanishes beyond the reserve, even at positive times.
example (t : ℝ) : linearProfile ![0, 0] ![1, 2] 5 t 1 = 0 := by
  simp [linearProfile]

-- The reserve stays constant with no outflow, and the empty fast stage stays empty.
example : IsCompartmentSolution ![0, 0] ![0, 3] 0 0 0 0 1 (fun _ => ![5, 0]) := by
  refine ⟨by decide, rfl, fun t _ => ⟨?_, ?_⟩⟩
  · simpa using hasDerivWithinAt_const t (Ici 0) (5 : ℝ)
  · intro j
    fin_cases j
    simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)

-- With unit death in the fast stage and no maturation, both pools can start and stay empty.
example (ε : Ioi (0 : ℝ≥0)) : IsCompartmentSolution ![0, 0] ![0, 1] 0 0 0 0 ε.val 0 := by
  refine ⟨by decide, rfl, fun t _ => ⟨?_, ?_⟩⟩
  · simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  · intro j
    simp
    exact fun _ => hasDerivWithinAt_const t (Ici 0) (0 : ℝ)

-- The corresponding empty count path works for any clocks starting at zero.
example (ε : Ioi (0 : ℝ≥0)) (Y : Fin 2 × Bool → ℝ≥0 → ℕ) (hz : ∀ c, Y c 0 = 0) :
    IsCountPath ![0, 0] ![0, 1] ε Y 0 := by
  refine ⟨by decide, rfl, fun t _ => ⟨fun _ => ?_, ?_⟩⟩
  · simp
  · simp [hz]

-- At ε = 0 the initial data must already balance. Both feedback sums omit the reserve.
example (x : ℝ → Fin 2 → ℝ≥0)
    (h : IsCompartmentSolution ![2, 0] ![0, 4] ![3, 0] ![0, 5] 1 1 0 x) :
    2 / (1 + 3 * (x 0 1 : ℝ)) * (x 0 0 : ℝ) - 4 * (1 + 5 * (x 0 1 : ℝ)) * (x 0 1 : ℝ) = 0 := by
  simpa [Fin.sum_univ_one] using (h.2.2 0 le_rfl).2 0

-- A single transfer enters stage one without clock acceleration; its death clock is accelerated.
example (Y : Fin 2 × Bool → ℝ≥0 → ℕ) (N : ℝ → Fin 2 → ℕ) (ε : Ioi (0 : ℝ≥0))
    (h : IsCountPath ![1, 0] ![0, 1] ε Y N) (hz : ∀ c, Y c 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    N t 1 + Y (1, false) ((∫ s in (0 : ℝ)..t, (N s 1 : ℝ)).toNNReal / ε.val) =
      N 0 1 + Y (0, true) (∫ s in (0 : ℝ)..t, (N s 0 : ℝ)).toNNReal := by
  simpa [hz] using (h.2.2 t ht).2.2 0
