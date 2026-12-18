/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RockPaperScissorsClosedOrbits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the closed rock–paper–scissors orbits when `det A = 0`

* Losses and wins `a = b = (1, 1, 1)`: `det A = 0`. At every point `y` of the interior of `S₃`,
  `V(y) = -log 3 - log (y₀ y₁ y₂) / 3`, so the level sets of `V` there are those of the product
  `y₀ y₁ y₂`. The solution starting at `(1/2, 1/4, 1/4)` is periodic, and it is not constant: the
  derivative of its second coordinate at time `0` is `1/16`.
* Losses `a = (1, 2, 3)` and wins `b = (6, 1, 1)`: `b₁ b₂ b₃ = a₁ a₂ a₃ = 6`, so `det A = 0`, and
  the interior rest point is `(1/4, 1/4, 1/2)`. The solution starting at the barycenter is
  periodic, and the derivative of its first coordinate at time `0` is `-5/27`.
* Losses `a = (1, 1, 1)` and wins `b = (2, 2, 2)`: `det A = 7 > 0`, and no solution starting at an
  interior point other than the barycenter, the interior rest point, is periodic: it converges to
  the barycenter (`tendsto_of_det_pos`).
-/

open Matrix Filter Topology
open Domains.Biology.Ecology.RockPaperScissors
open MathlibExt.Biology.Dynamics

namespace DomainsTest.Biology.Ecology.RockPaperScissorsClosedOrbits

private lemma ones_pos : ∀ i, (0 : ℝ) < ![1, 1, 1] i := fun i => by fin_cases i <;> norm_num

/-! ### `a = b = (1, 1, 1)` -/

example : (rpsMatrix ![1, 1, 1] ![1, 1, 1]).det = 0 := by
  rw [det_rpsMatrix]
  norm_num

-- `V` is a function of the product `y₀ y₁ y₂` on the interior of `S₃`.
example (y : Fin 3 → ℝ) (hy : InInterior y) :
    lyapunovFunction ![1, 1, 1] ![1, 1, 1] y = -Real.log 3 - Real.log (y 0 * y 1 * y 2) / 3 := by
  obtain ⟨hpos, hsum⟩ := hy
  rw [Fin.sum_univ_three] at hsum
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have hT : ∀ i, y i / 3 / (y 0 / 3 + y 1 / 3 + y 2 / 3) = y i := fun i => by
    rw [show y 0 / 3 + y 1 / 3 + y 2 / 3 = 1 / 3 by linarith]
    ring
  simp only [lyapunovFunction, Replicator.relEntropy, lyapunovPoint, lyapunovWeight, restWeight,
    Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  norm_num only [hT]
  rw [Real.log_mul (by positivity) h2.ne', Real.log_mul h0.ne' h1.ne', one_div, Real.log_inv]
  ring

example : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![1 / 2, 1 / 4, 1 / 4] ∧
    Replicator.IsSolution (fun y => rpsMatrix ![1, 1, 1] ![1, 1, 1] *ᵥ y) x ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → x (t + T) = x t) ∧
    HasDerivAt (fun s => x s 1) (1 / 16) 0 := by
  obtain ⟨x, hx0, hx⟩ := Replicator.exists_isSolution_mulVec (rpsMatrix ![1, 1, 1] ![1, 1, 1])
    (x₀ := ![1 / 2, 1 / 4, 1 / 4])
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hint : InInterior (x 0) := by
    rw [hx0]
    exact ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  refine ⟨x, hx0, hx, periodic_of_det_eq_zero _ _ ones_pos ones_pos
    (by rw [det_rpsMatrix]; norm_num) x hx hint, ?_⟩
  refine (hx.hasDerivAt 1 0 le_rfl).congr_deriv ?_
  rw [hx0]
  norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

/-! ### `a = (1, 2, 3)` and `b = (6, 1, 1)` -/

example : (rpsMatrix ![1, 2, 3] ![6, 1, 1]).det = 0 := by
  rw [det_rpsMatrix]
  norm_num

example : InInterior ![1 / 4, 1 / 4, 1 / 2] ∧
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 2, 3] ![6, 1, 1] *ᵥ y)
      ![1 / 4, 1 / 4, 1 / 2] := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩, fun i => ?_⟩
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![1 / 3, 1 / 3, 1 / 3] ∧
    Replicator.IsSolution (fun y => rpsMatrix ![1, 2, 3] ![6, 1, 1] *ᵥ y) x ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → x (t + T) = x t) ∧
    HasDerivAt (fun s => x s 0) (-5 / 27) 0 := by
  obtain ⟨x, hx0, hx⟩ := Replicator.exists_isSolution_mulVec (rpsMatrix ![1, 2, 3] ![6, 1, 1])
    (x₀ := ![1 / 3, 1 / 3, 1 / 3])
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hint : InInterior (x 0) := by
    rw [hx0]
    exact ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  refine ⟨x, hx0, hx, periodic_of_det_eq_zero _ _ (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (by rw [det_rpsMatrix]; norm_num) x hx hint, ?_⟩
  refine (hx.hasDerivAt 0 0 le_rfl).congr_deriv ?_
  rw [hx0]
  norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

/-! ### `det A = 7 > 0`: no periodic solution other than the rest point -/

example (x : ℝ → Fin 3 → ℝ)
    (hx : Replicator.IsSolution (fun y => rpsMatrix ![1, 1, 1] ![2, 2, 2] *ᵥ y) x)
    (hx0 : InInterior (x 0)) (hne : x 0 ≠ ![1 / 3, 1 / 3, 1 / 3]) :
    ¬ ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 ≤ t → x (t + T) = x t := by
  rintro ⟨T, hT, hper⟩
  have hrest : Replicator.IsRestPoint (fun y => rpsMatrix ![1, 1, 1] ![2, 2, 2] *ᵥ y)
      ![1 / 3, 1 / 3, 1 / 3] := by
    intro i
    fin_cases i <;>
      norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]
  have hlim := tendsto_of_det_pos ones_pos (fun i => by fin_cases i <;> norm_num)
    (by rw [det_rpsMatrix]; norm_num)
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩ hrest hx hx0
  -- `x (n T) = x 0` for every `n`, while `x (n T)` converges to the barycenter.
  have hn : ∀ n : ℕ, x (n * T) = x 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hper _ (by positivity), ih]
  have hseq : Tendsto (fun n : ℕ => x (n * T)) atTop (𝓝 ![1 / 3, 1 / 3, 1 / 3]) :=
    hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  simp only [hn] at hseq
  exact hne (tendsto_nhds_unique tendsto_const_nhds hseq)

end DomainsTest.Biology.Ecology.RockPaperScissorsClosedOrbits
