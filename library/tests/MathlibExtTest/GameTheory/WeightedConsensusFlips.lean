/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedConsensusFlips
import Mathlib.Tactic

/-! # Orientation, ties and synchronous moves in weighted consensus

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 4.20–4.21, pp. 97–98 (weighted binary consensus questions). The particular costs, scaling obstruction, tie and periodic examples below are proved here. -/

open MathlibExt.GameTheory.WeightedConsensus MathlibExt.GameTheory.PotentialGame Finset

-- The tail of a directed weight is the paying player. Unequal positive charges on one
-- undirected edge prevent exactness, but the same game does have a scaled potential.
private def scale (i : Fin 2) : ℝ := if i = 0 then 2 else 5
private def rate (i _ : Fin 2) := scale i

example : rectangleSum (loss ⊤ rate) (fun _ => false) 0 1 true true = -6 ∧
    (¬∃ Φ, IsExactPotential (loss ⊤ rate) Φ) ∧ ∃ Φ, IsWeightedPotential (loss ⊤ rate) Φ scale := by
  have hp (i : Fin 2) : 0 < scale i := by fin_cases i <;> norm_num [scale]
  refine ⟨?_, ?_, ?_⟩
  · rw [flip_rectangle _ _ (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)]; norm_num [rate, scale]
  · rw [exact_iff]; intro h; have eq := h 0 1 (by decide); norm_num [rate, scale] at eq
  · apply (scaled_iff _ _ scale hp).mpr
    intro i j _; simp [rate, div_self (hp i).ne', div_self (hp j).ne']

-- A biased triangle can fail to have *any* positive multiplier system. Each clockwise
-- payer coefficient is twice the reverse, making the three required ratios incompatible.
private def bias (i j : Fin 3) : ℝ := if j = i + 1 then 2 else 1

example : ¬∃ (d : Fin 3 → ℝ) (Φ : (Fin 3 → Bool) → ℝ), IsWeightedPotential (loss ⊤ bias) Φ d := by
  rintro ⟨d, Φ, h⟩
  have hp := h.1
  have eq := (scaled_iff _ _ d hp).mp ⟨Φ, h⟩
  have h01 := eq 0 1 (by decide); have h12 := eq 1 2 (by decide); have h20 := eq 2 0 (by decide)
  norm_num [bias] at h01 h12 h20
  field_simp [ne_of_gt (hp 0), ne_of_gt (hp 1), ne_of_gt (hp 2)] at h01 h12 h20
  linarith [hp 0]

-- On two symmetric positive vertices, opposed bits are exchanged with every simultaneous
-- strict update. The period bound cannot be strengthened to convergence to a fixed point.
example : let G : SimpleGraph (Fin 2) := ⊤
    let w := fun _ _ : Fin 2 => (1 : ℝ)
    step G w ![true, false] = ![false, true] ∧ step G w ![false, true] = ![true, false] := by
  dsimp only; constructor <;> funext i <;> fin_cases i <;>
    norm_num [step, loss, Fin.sum_univ_two, SimpleGraph.top_adj] <;> decide

-- In a genuine positive-weight tie one neighbor agrees and one disagrees. The player at
-- vertex 0 retains its false bit; the lone true vertex changes to false.
example : step (⊤ : SimpleGraph (Fin 3)) (fun _ _ => 1) ![false, false, true] =
    (fun _ => false) := by
  funext i; fin_cases i <;>
    norm_num [step, loss, Fin.sum_univ_three, SimpleGraph.top_adj] <;> decide

-- A singleton ignores even a nonzero diagonal weight, and both bit choices are fixed.
example (w : Unit → Unit → ℝ) (s : Unit → Bool) : loss ⊥ w () s = 0 ∧ step ⊥ w s = s := by
  constructor
  · simp [loss]
  · funext i; simp [step, loss]
