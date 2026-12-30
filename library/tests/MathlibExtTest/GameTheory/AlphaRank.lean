/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AlphaRank
import Mathlib.Tactic

/-!
# Tests for the α-Rank chain of a potential game

* `ρ(0) = 1/m`.
* A 2 × 2 coordination game, in which both players get `1` when their strategies agree and `0`
  otherwise: the common payoff is an exact potential, and its Gibbs law is stationary for the
  chain with `α = 1`, `m = 2` and `η = 1/2`, and it is the only stationary probability vector.
* Matching pennies has no exact potential, so no positive vector satisfies detailed balance for
  its chain.
-/

open MathlibExt.GameTheory MathlibExt.GameTheory.AlphaRank Function Matrix
open MathlibExt.GameTheory.PotentialGame (IsExactPotential)

namespace MathlibExtTest.GameTheory.AlphaRank

/-! ### The function `ρ` at `0` -/

example (α : ℝ) (m : ℕ) : fixation α m 0 = 1 / m := by
  simp [fixation]

/-! ### A coordination game -/

/-- The common payoff of the coordination game: `1` when the two strategies agree. -/
noncomputable def agree (σ : Fin 2 → Fin 2) : ℝ := if σ 0 = σ 1 then 1 else 0

/-- The coordination game: both players get the common payoff `agree`. -/
noncomputable def coordination : StrategicGame (Fin 2) (fun _ ↦ Fin 2) where
  payoff := fun _ σ ↦ agree σ
  strategy_nonempty := fun _ ↦ ⟨0⟩

theorem eta_le : (1 / 2 : ℝ) * ∑ k : Fin 2, ((Fintype.card ((fun _ ↦ Fin 2) k) : ℝ) - 1) ≤ 1 := by
  simp only [Fintype.card_fin, Fin.sum_univ_two]
  norm_num

/-- The Gibbs law of the potential `agree` for `α = 1` and `m = 2`. -/
noncomputable def gibbs (σ : Fin 2 → Fin 2) : ℝ :=
  Real.exp (1 * (((2 : ℕ) : ℝ) - 1) * agree σ) /
    ∑ τ : Fin 2 → Fin 2, Real.exp (1 * (((2 : ℕ) : ℝ) - 1) * agree τ)

-- The common payoff is an exact potential: the Gibbs law is a stationary probability vector,
-- and the only one.
example : (∀ σ, 0 ≤ gibbs σ) ∧ ∑ σ, gibbs σ = 1 ∧
    gibbs ᵥ* alphaRankMatrix coordination 1 2 (1 / 2) = gibbs :=
  ((alphaRankMatrix_spec coordination one_pos le_rfl (by norm_num) eta_le).2.2 agree
    (fun _ _ _ ↦ rfl) gibbs).2 rfl

example (ν : (Fin 2 → Fin 2) → ℝ) (hν0 : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hν : ν ᵥ* alphaRankMatrix coordination 1 2 (1 / 2) = ν) : ν = gibbs :=
  ((alphaRankMatrix_spec coordination one_pos le_rfl (by norm_num) eta_le).2.2 agree
    (fun _ _ _ ↦ rfl) ν).1 ⟨hν0, hν1, hν⟩

/-! ### Matching pennies -/

/-- Matching pennies: the first player wins `1` when the strategies agree and loses `1` when they
differ; the second player gets the opposite. -/
noncomputable def pennies : StrategicGame (Fin 2) (fun _ ↦ Fin 2) where
  payoff := fun i σ ↦ if i = 0 then (if σ 0 = σ 1 then 1 else -1) else
    (if σ 0 = σ 1 then -1 else 1)
  strategy_nonempty := fun _ ↦ ⟨0⟩

-- Around the cycle `(0, 0) → (1, 0) → (1, 1) → (0, 1) → (0, 0)` the deviator's cost rises by `2`
-- at each step, so no exact potential exists.
theorem pennies_not_potential :
    ¬ ∃ Φ, IsExactPotential (fun i s ↦ -pennies.payoff i s) Φ := by
  rintro ⟨Φ, hΦ⟩
  have h1 := hΦ ![0, 0] 0 1
  have h2 := hΦ ![1, 0] 1 1
  have h3 := hΦ ![1, 1] 0 0
  have h4 := hΦ ![0, 1] 1 0
  have e1 : update (![0, 0] : Fin 2 → Fin 2) 0 1 = ![1, 0] := by decide
  have e2 : update (![1, 0] : Fin 2 → Fin 2) 1 1 = ![1, 1] := by decide
  have e3 : update (![1, 1] : Fin 2 → Fin 2) 0 0 = ![0, 1] := by decide
  have e4 : update (![0, 1] : Fin 2 → Fin 2) 1 0 = ![0, 0] := by decide
  simp only [e1, e2, e3, e4] at h1 h2 h3 h4
  simp [pennies] at h1 h2 h3 h4
  linarith

-- So no positive vector satisfies detailed balance for the chain of matching pennies.
example : ¬ ∃ w : (Fin 2 → Fin 2) → ℝ, (∀ σ, 0 < w σ) ∧
    ∀ σ τ, w σ * alphaRankMatrix pennies 1 2 (1 / 2) σ τ =
      w τ * alphaRankMatrix pennies 1 2 (1 / 2) τ σ := fun h ↦
  pennies_not_potential
    ((alphaRankMatrix_spec pennies one_pos le_rfl (by norm_num) eta_le).2.1.2 h)

end MathlibExtTest.GameTheory.AlphaRank
