/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.AsymmetricESS
import Domains.Biology.Ecology.EvolutionaryFolkTheoremAsymptoticallyStable
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A strict Nash equilibrium of a coordination game

In the two-strategy coordination game whose payoff matrix is the identity, the first pure
strategy is a strict Nash equilibrium, so it is an ESS, Lyapunov stable and locally attracting.
The state `(1/2, 1/2)` is a Nash equilibrium of the same game but not a strict one.
-/

open Matrix Filter Topology
open MathlibExt.Biology.Dynamics.AsymmetricESS (isMixed_single)
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted
open Domains.Biology.Ecology.EvolutionaryFolkTheoremAsymptoticallyStable

namespace DomainsTest.Biology.Ecology.EvolutionaryFolkTheoremAsymptoticallyStable

private def coordination : Matrix (Fin 2) (Fin 2) ℝ := 1
private def first : Fin 2 → ℝ := Pi.single 0 1
private noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- Against the first pure strategy, a state `q` earns `q 0` and the first pure strategy earns `1`.
private theorem first_isStrictNash : IsStrictNash coordination first := by
  refine ⟨isMixed_single (0 : Fin 2), fun q hq hne => ?_⟩
  have hsum : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have hq1 : 0 < q 1 := by
    refine (hq.1 1).lt_of_ne fun h => hne ?_
    funext i
    fin_cases i
    · simp [first]
      linarith
    · simp [first, ← h]
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  simp only [coordination, one_mulVec, dotProduct, Fin.sum_univ_two, first, Pi.single_eq_same,
    Pi.single_eq_of_ne h10]
  linarith

-- A strict Nash equilibrium is an ESS.
example : IsESS coordination first := first_isStrictNash.isESS

-- Folk theorem (b) applies: the first pure strategy is Lyapunov stable on the simplex and
-- attracts every solution that starts in the simplex close enough to it.
example : IsLyapunovStable coordination first ∧ ∃ δ > 0, ∀ x : ℝ → Fin 2 → ℝ,
    IsReplicatorSolution coordination x → x 0 ∈ simplex (Fin 2) → ‖x 0 - first‖ < δ →
      Tendsto x atTop (𝓝 first) :=
  first_isStrictNash.asymptoticallyStable

-- The state `(1/2, 1/2)` is a Nash equilibrium: every pure strategy earns `1/2` against it, as
-- much as the state itself.
private theorem half_isNash : IsNash coordination half := by
  refine isNash_iff_forall_pure_payoff_le.mpr ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i <;> norm_num [half]
  · norm_num [half, Fin.sum_univ_two]
  · fin_cases i <;> norm_num [coordination, half, dotProduct, Fin.sum_univ_two]

-- It is not a strict one: the first pure strategy differs from it and earns as much against it.
example : IsNash coordination half ∧ ¬ IsStrictNash coordination half := by
  refine ⟨half_isNash, fun h => ?_⟩
  have hne : first ≠ half := fun h => by
    have := congrFun h 0
    norm_num [first, half] at this
  have := h.2 first (isMixed_single (0 : Fin 2)) hne
  norm_num [coordination, first, half, dotProduct, Fin.sum_univ_two] at this

end DomainsTest.Biology.Ecology.EvolutionaryFolkTheoremAsymptoticallyStable
