/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.WageLadder

/-!
# Tests for the wage ladder constructed from the top hiring probability

The top rung has queue length $-\ln(1 - h_M)$ and wage $y - (r + \sigma) C / h_M$, the
applicants' hiring probability vanishes above the top rung, one step down from the top gives the
wage of the recursion, a one-rung ladder is defined exactly when $0 < h_M < 1$, and for a one-rung
ladder the value of unemployment uses the top rung and the equilibrium gap has a single term in
its sum. A top hiring probability above $1 - e^{-\bar a}$ never gives an equilibrium pair.
-/

namespace DomainsTest.Economics.Labor.WageLadder

open Domains.Economics.Labor.WageLadder WantedExt.Economics.UrnBallHiringEmploymentWanted

variable (r σ ℓ₁ ℓ₀ C S y b : ℝ) (hC : 0 < C) (hS : 0 < S) (hM : ℝ)

-- The top rung's queue length and wage.
example (M : ℕ) :
    (constructedLadder r σ ℓ₁ C S y hC hS M hM M).queueLength = -Real.log (1 - hM) := by
  simp [constructedLadder]

example (M : ℕ) :
    (constructedLadder r σ ℓ₁ C S y hC hS M hM M).wage = y - (r + σ) * C / hM := by
  simp [constructedLadder]

-- Above the top rung the applicants' hiring probability is zero: $q_{M+1} = 0$.
example (M : ℕ) :
    (constructedLadder r σ ℓ₁ C S y hC hS M hM (M + 1)).applicantHireProb = 0 := by
  simp [constructedLadder]

-- One step down from the top of a two-rung ladder: the recursion's wage at rung 1.
example : (constructedLadder r σ ℓ₁ C S y hC hS 2 hM 1).wage =
    (y - (r + σ) * C / hM) + ℓ₁ * S
      - ℓ₁ * (hM / -Real.log (1 - hM)) * C
        / (urnBallHiringEmployment C S hC hS).1.offerValue (-Real.log (1 - hM))
      - (r + σ) * C
        * (1 / (urnBallHiringEmployment C S hC hS).1.offerValue (-Real.log (1 - hM))) := by
  simp [constructedLadder]

-- A one-rung ladder takes no step, so it is defined exactly when $0 < h_M < 1$.
example : IsDefinedAt r σ ℓ₁ C S y hC hS 1 hM ↔ 0 < hM ∧ hM < 1 := by
  constructor
  · rintro ⟨-, h0, h1, -⟩
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨le_rfl, h0, h1, fun i hi hi' => absurd hi' (by omega)⟩

-- For a one-rung ladder the sum in the equilibrium gap has the single term $1/f_1$.
example : equilibriumGap r σ ℓ₁ ℓ₀ C S y b hC hS 1 hM =
    ((y - (r + σ) * C / hM) - b + ℓ₀ * S) / (r + σ)
      - C * ℓ₀ * (hM / -Real.log (1 - hM))
        / ((r + σ) * (urnBallHiringEmployment C S hC hS).1.offerValue (-Real.log (1 - hM)))
      - C * (1 / (urnBallHiringEmployment C S hC hS).1.offerValue (-Real.log (1 - hM))) := by
  simp [equilibriumGap, constructedLadder]

-- For a one-rung ladder the value of unemployment uses the top rung: $q_1 = q_M$, $a_1 = a_M$.
example : unemploymentValue r σ ℓ₁ ℓ₀ C S y b hC hS 1 hM =
    1 / r * (b - ℓ₀ * S + ℓ₀ * C * (hM / -Real.log (1 - hM))
      / (urnBallHiringEmployment C S hC hS).1.offerValue (-Real.log (1 - hM))) := by
  simp [unemploymentValue, constructedLadder]

-- A top hiring probability above $1 - e^{-\bar a}$ never gives an equilibrium pair.
example (M : ℕ)
    (h : 1 - Real.exp (-(urnBallHiringEmployment C S hC hS).1.maxQueueLength) < hM) :
    ¬ IsEquilibriumPair r σ ℓ₁ ℓ₀ C S y b hC hS M hM :=
  fun hp => absurd hp.2.1 (not_le.mpr h)

end DomainsTest.Economics.Labor.WageLadder
