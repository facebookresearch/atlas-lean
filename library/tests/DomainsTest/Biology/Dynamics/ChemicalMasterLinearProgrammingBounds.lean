/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBoundsConvergence

/-!
# Tests for the linear-programming bounds of a chemical master equation
-/

namespace DomainsTest.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds

open Filter Topology
open WantedExt.Biology.ChemicalMasterMomentBoundsWanted (IsStationarySolution)
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open Domains.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds

-- A network with one species and no reactions, on the single state `0`, with the zero weight and
-- the moment bound `c = 0`.
def frozen : StochasticCRN (Fin 1) (Fin 0) where
  network := ⟨Fin.elim0, Fin.elim0⟩
  propensity := Fin.elim0
  propensity_nonneg := fun r => Fin.elim0 r
  propensity_eq_zero := fun r => Fin.elim0 r

-- Its stationary solutions are the point mass at `0`.
theorem isStationarySolution_frozen_iff (π : (Fin 1 → ℕ) → ℝ) :
    IsStationarySolution frozen {0} π ↔ π = Pi.single 0 1 := by
  constructor
  · rintro ⟨-, hS, h1, -⟩
    have h0 : π 0 = 1 :=
      (hasSum_single 0 fun x hx => hS x hx).unique h1
    funext x
    by_cases hx : x = 0
    · subst hx; rw [h0, Pi.single_eq_same]
    · rw [hS x hx, Pi.single_eq_of_ne hx]
  · rintro rfl
    refine ⟨fun x => ?_, fun x hx => Pi.single_eq_of_ne hx _, ?_, fun x _ => by simp⟩
    · by_cases hx : x = 0
      · subst hx; simp
      · simp [Pi.single_eq_of_ne hx]
    · simpa using hasSum_pi_single (0 : Fin 1 → ℕ) (1 : ℝ)

theorem moment_bound_frozen (π : (Fin 1 → ℕ) → ℝ) (_ : IsStationarySolution frozen {0} π) :
    Summable (fun x => ((0 : (Fin 1 → ℕ) → NNReal) x : ℝ) * π x) ∧
      ∑' x, ((0 : (Fin 1 → ℕ) → NNReal) x : ℝ) * π x ≤ 0 := by
  simp

-- Restricting the point mass to the truncation at level `1` gives a point of the polytope, and the
-- linear-programming bounds bracket the value of every `f` at `0`.
example (f : (Fin 1 → ℕ) → ℝ) :
    lpLowerBound frozen {0} 0 0 f 1 ≤ (f 0 : EReal) ∧
      (f 0 : EReal) ≤ lpUpperBound frozen {0} 0 0 f 1 := by
  have hπ := (isStationarySolution_frozen_iff _).2 rfl
  obtain ⟨-, -, hbr⟩ := lp_bounds_of_moment_bound frozen {0} 0 0 moment_bound_frozen hπ one_pos
  have h := hbr f
  have hval : ∑' x, f x * {x | x ∈ ({0} : Set (Fin 1 → ℕ)) ∧
      (((0 : (Fin 1 → ℕ) → NNReal) x : ℝ)) < 1}.indicator (Pi.single 0 1) x = f 0 := by
    rw [tsum_eq_single 0 fun x hx => by simp [Pi.single_eq_of_ne hx]]
    simp
  rw [hval] at h
  exact h.1

-- On a single state, both bounds converge to the value of `f` there, for every `f`.
example (f : (Fin 1 → ℕ) → ℝ) :
    Tendsto (fun r => lpLowerBound frozen {0} 0 0 f r) atTop (𝓝 (f 0 : EReal)) ∧
      Tendsto (fun r => lpUpperBound frozen {0} 0 0 f r) atTop (𝓝 (f 0 : EReal)) := by
  have hπ := (isStationarySolution_frozen_iff _).2 rfl
  have hwfin : ∀ r : ℝ, {x | x ∈ ({0} : Set (Fin 1 → ℕ)) ∧
      (((0 : (Fin 1 → ℕ) → NNReal) x : ℝ)) < r}.Finite := fun r =>
    (Set.finite_singleton 0).subset fun x hx => hx.1
  obtain ⟨-, hcor⟩ := convergence_of_lp_bounds frozen {0} 0 hwfin 0 moment_bound_frozen
  have h := (hcor _ hπ fun π' hπ' => (isStationarySolution_frozen_iff π').1 hπ').1 f
    fun ε _ => ⟨1, fun x _ hx => absurd hx (by simp)⟩
  have hval : ∑' x, f x * (Pi.single 0 1 : (Fin 1 → ℕ) → ℝ) x = f 0 := by
    rw [tsum_eq_single 0 fun x hx => by simp [Pi.single_eq_of_ne hx]]
    simp
  rw [hval] at h
  exact h

end DomainsTest.Biology.Dynamics.ChemicalMasterLinearProgrammingBounds
