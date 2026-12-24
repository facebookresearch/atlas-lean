/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.BlumMansourGameDynamics

namespace Cslib.MachineLearning.BlumMansourHedge

open MathlibExt.GameTheory.Regret

-- Runs exist in every finite game with nonempty strategy sets, for every horizon.
example {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)] (cost : ι → (∀ i, S i) → ℝ) (T : ℕ) :
    ∃ p : Fin T → ∀ i, S i → ℝ, IsGameDynamics cost p :=
  exists_isGameDynamics cost T

-- In the first round no copy has been charged yet, so every copy plays uniformly: with two
-- strategies, whatever the costs, the only stationary distribution is `(1/2, 1/2)`.
example (cost : Fin 2 → (Fin 2 → Fin 2) → ℝ) (T : ℕ) (hT : 0 < T)
    (p : Fin T → Fin 2 → Fin 2 → ℝ) (h : IsGameDynamics cost p) (i b : Fin 2) :
    p ⟨0, hT⟩ i b = 1 / 2 := by
  obtain ⟨-, hs, hst⟩ := (isGameDynamics_iff cost p).1 h i
  have hq : ∀ (η : ℝ) (loss r : Fin T → Fin 2 → ℝ) (a c : Fin 2),
      copiesPlay η loss r ⟨0, hT⟩ a c = 1 / 2 := by
    intro η loss r a c
    simp [copiesPlay, hedgePlay, hedgeWeight, cumLoss_zero]
  have hb := hst ⟨0, hT⟩ b
  obtain ⟨-, hsum⟩ := (isSimplex_iff _).1 (hs ⟨0, hT⟩)
  simp only [Fin.sum_univ_two, hq] at hb hsum
  linarith

-- With a single strategy, every run plays it with probability one in every round.
example (cost : Fin 3 → (Fin 3 → Unit) → ℝ) (T : ℕ) (p : Fin T → Fin 3 → Unit → ℝ)
    (h : IsGameDynamics cost p) (t : Fin T) (i : Fin 3) : p t i () = 1 := by
  obtain ⟨-, hs, -⟩ := (isGameDynamics_iff cost p).1 h i
  obtain ⟨-, hsum⟩ := (isSimplex_iff _).1 (hs t)
  simpa using hsum

-- The plays of a run are probability distributions, and stationary for the copies' plays.
example {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] (cost : ι → (∀ i, S i) → ℝ) (T : ℕ)
    (p : Fin T → ∀ i, S i → ℝ) (h : IsGameDynamics cost p) (t : Fin T) (i : ι) (b : S i) :
    0 ≤ p t i b ∧ p t i b = ∑ a, p t i a *
      copiesPlay (√(Fintype.card (S i) * Real.log (Fintype.card (S i)) / T))
        (fun s ↦ MathlibExt.GameTheory.CorrelatedEquilibrium.pureCost cost (p s) i)
        (fun s ↦ p s i) t a b := by
  obtain ⟨-, hs, hst⟩ := (isGameDynamics_iff cost p).1 h i
  exact ⟨(isSimplex_iff _).1 (hs t) |>.1 b, hst t b⟩

end Cslib.MachineLearning.BlumMansourHedge
