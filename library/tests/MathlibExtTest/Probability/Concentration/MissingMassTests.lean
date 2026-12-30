/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.MissingMass
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the missing mass

* No draw: the missing mass is `1`.
* One outcome: the missing mass is `0` after one draw or more.
* An outcome of probability `0` and one of probability `1`: after at least one draw the mean missing
  mass is `0`.
* Two outcomes of probability `1/2` and one draw: the missing mass is `1/2` at every outcome, and
  its variance is `0`.
* Three uniform outcomes and two draws: the mean is `4/9`, which is also the probability that a
  third draw is new, the variance is `2/81`, below the bound `1/(2e)`, the moment bound at
  `λ = 1 = n/2` is `exp (1/(2e))`, and the tail bound at `t = 0` is `1`.
-/

open Finset Real

open MathlibExt.Probability.Concentration.MissingMass

namespace MathlibExtTest.Probability.Concentration.MissingMass

-- No draw: the missing mass is the total mass `1`.
example (p : Fin 3 → ℝ) (hp1 : ∑ i, p i = 1) (x : Fin 0 → Fin 3) : missingMass p x = 1 := by
  simp [missingMass, hp1]

-- One outcome: after one draw or more, nothing is missing.
example (n : ℕ) (x : Fin (n + 1) → Unit) : missingMass (fun _ ↦ (1 : ℝ)) x = 0 := by
  rw [missingMass, sum_eq_zero]
  intro i hi
  simp only [mem_filter] at hi
  exact absurd (Subsingleton.elim _ _) (hi.2 0)

-- An outcome of probability `0` and one of probability `1`: after at least one draw the mean
-- missing mass is `0`.
example (n : ℕ) : drawMean ![1, 0] (n + 1) (missingMass ![1, 0]) = 0 := by
  rw [(drawMean_missingMass (fun i ↦ by fin_cases i <;> norm_num) (by simp) (n + 1)).1]
  simp

/-- The uniform law on three outcomes is a law. -/
private theorem uniform_three : (∀ _i : Fin 3, 0 ≤ (1 / 3 : ℝ)) ∧ ∑ _i : Fin 3, (1 / 3 : ℝ) = 1 :=
  ⟨fun _ ↦ by norm_num, by simp⟩

-- Two outcomes of probability `1/2` and one draw: the missing mass is `1/2` at every outcome.
example (x : Fin 1 → Fin 2) : missingMass (fun _ ↦ (1 / 2 : ℝ)) x = 1 / 2 := by
  have hx : ∀ j, x j = x 0 := fun j ↦ by rw [Subsingleton.elim j 0]
  simp only [missingMass, sum_filter]
  rw [Fin.sum_univ_two]
  simp only [hx]
  rcases Fin.exists_fin_two.1 ⟨x 0, rfl⟩ with h | h <;> simp [h]

-- Two outcomes of probability `1/2` and one draw: the variance of the missing mass is `0`.
example :
    drawMean (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 (fun x ↦ (missingMass (fun _ ↦ (1 / 2 : ℝ)) x -
      drawMean (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 1 (missingMass fun _ ↦ (1 / 2 : ℝ))) ^ 2) = 0 := by
  have h := variance_missingMass_uniform (K := 2) (by norm_num) 1
  norm_num at h
  norm_num [h]

-- Three uniform outcomes and two draws: the mean missing mass is `4/9`.
example : drawMean (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 2 (missingMass fun _ ↦ (1 / 3 : ℝ)) = 4 / 9 := by
  rw [(drawMean_missingMass uniform_three.1 uniform_three.2 2).1]
  simp
  norm_num

-- Three uniform outcomes: a third draw differs from the first two with probability `4/9`.
example : drawMean (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 3 (fun x ↦
      if ∀ j : Fin 2, x j.castSucc ≠ x (Fin.last 2) then 1 else 0) = 4 / 9 := by
  rw [drawMean_new, (drawMean_missingMass uniform_three.1 uniform_three.2 2).1]
  simp
  norm_num

-- Three uniform outcomes and two draws: the variance is `2/81`, below the bound `1/(2e)`.
example :
    drawMean (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 2 (fun x ↦ (missingMass (fun _ ↦ (1 / 3 : ℝ)) x -
      drawMean (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 2 (missingMass fun _ ↦ (1 / 3 : ℝ))) ^ 2) = 2 / 81 ∧
    (2 / 81 : ℝ) ≤ 1 / (exp 1 * 2) := by
  have h := variance_missingMass_uniform (K := 3) (by norm_num) 2
  norm_num at h
  refine ⟨by norm_num [h], ?_⟩
  have he : exp 1 < 3 := exp_one_lt_three
  rw [le_div_iff₀ (by positivity)]
  nlinarith [exp_pos 1]

-- Three uniform outcomes and two draws: the moment bound at `λ = 1 = n/2` is `exp (1/(2e))`.
example : drawMean (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 2 (fun x ↦
      exp (1 * (missingMass (fun _ ↦ (1 / 3 : ℝ)) x -
        drawMean (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 2 (missingMass fun _ ↦ (1 / 3 : ℝ))))) ≤
      exp (1 / (2 * exp 1)) := by
  have h := drawMean_exp_le uniform_three.1 uniform_three.2 (n := 2) (l := 1) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

-- Three uniform outcomes and two draws: at `t = 0` the tail bound is `1`.
example : drawMean (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 2 (fun x ↦
      if drawMean (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) 2 (missingMass fun _ ↦ (1 / 3 : ℝ)) +
        Real.sqrt (2 * 0 / (exp 1 * 2)) + 0 / 2 ≤ missingMass (fun _ ↦ (1 / 3 : ℝ)) x
      then 1 else 0) ≤ 1 := by
  have h := drawMean_tail_le uniform_three.1 uniform_three.2 (n := 2) (by norm_num) (t := 0) le_rfl
  rw [neg_zero, exp_zero] at h
  exact_mod_cast h

end MathlibExtTest.Probability.Concentration.MissingMass
