/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ReshufflingOnQuadratics
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Reshuffling on quadratics tests

The examples are $\frac12 (w - c_k)^2$ with curvature $h = 1$, started at $0$. Every hypothesis
of the theorems is proved in the examples.

* Two examples with centres $-1$ and $1$ (so $n = 2$, centres not all equal, $\bar c = 0$ and
  $s^2 = 1$). With $\eta = 1/2$ ($\eta h < 1$), one epoch of reshuffling has the mean squared error
  $1/16$ and two steps with replacement have $5/16$. With $\eta = 3/2$ ($\eta h > 1$) they have
  $81/16$ and $45/16$. With $\eta = 1$ ($\eta h = 1$) both have $1$. With $\eta = 3/4$, five
  epochs of reshuffling have a smaller mean squared error than ten steps with replacement
  ($n = 2 \ge 2$, $h = 1 \ne 0$, $\eta > 0$, $T = 5 \ge 1$). With $\eta = 1/2$
  ($0 < \eta h < 2$), the two errors tend to $1/15$ and $1/3$, the relation between the limits
  reads $1/15 = \rho(1/2) \cdot 1/3$, and $\rho(1/2) = 1/5$.
* One example with centre $5$ and $\eta = 1/2$: after two epochs reshuffling has the mean squared
  error $(1/2)^4 \cdot 5^2 = 25/16$.
* For two examples ($n = 2 \ge 2$), $\rho(1 - \varepsilon) / \varepsilon^2$ tends to $1/2$ as
  $\varepsilon \to 0^+$.
-/

namespace Cslib.MachineLearning.ReshufflingOnQuadratics

open Finset Filter Topology MeasureTheory
open CSLibExt.MachineLearning.GeneralizationBounds (sgmOutput indexMeasure)

private abbrev centres : Fin 2 → ℝ := ![-1, 1]

private lemma mean_centres : (∑ k, centres k) / ((2 : ℕ) : ℝ) = 0 := by
  simp [centres, Fin.sum_univ_two]

-- The mean squared error of `T` epochs of reshuffling with step `η`, from `0`.
private noncomputable def rr (η : ℝ) (hη : 0 < η) (T : ℕ) : ℝ :=
  ∑' ω, ((randomReshuffling (fun k (y : Fin 1 → ℝ) => 1 / 2 * (y 0 - centres k) ^ 2)
    (differentiable_components 1 centres) η hη (fun _ => 0) T).val.law ω).toReal *
      (ω.2.1 (Fin.last T) 0) ^ 2

-- The mean squared error of `N` steps with replacement with step `η`, from `0`.
private noncomputable def wr (η : ℝ) (N : ℕ) : ℝ :=
  ∫ κ, (sgmOutput (fun w z => 1 / 2 * (w - z) ^ 2) (fun _ => η) 0 centres N κ) ^ 2
    ∂(indexMeasure 2 N)

private lemma rr_eq (η : ℝ) (hη : 0 < η) (T : ℕ) :
    rr η hη T = (1 - η) ^ (4 * T) * 0 + η ^ 2 * 1 *
      ((2 * ((1 : ℝ) + (1 - η) ^ 2) - (1 + (1 - η)) ^ 2) / (2 - 1)) *
        ∑ j ∈ range T, (1 - η) ^ (4 * j) := by
  have h := reshuffling_mean_error (n := 2) 1 hη centres (fun _ => 0) T
  simp only [mean_centres, sub_zero, mul_one] at h
  rw [rr, h]
  simp [centres, Fin.sum_univ_two, sum_range_succ]

private lemma wr_eq (η : ℝ) (N : ℕ) :
    wr η N = (1 - η) ^ (2 * N) * 0 + η ^ 2 * 1 * ∑ j ∈ range N, (1 - η) ^ (2 * j) := by
  have h := replacement_mean_error (n := 2) 1 η centres 0 N
  simp only [mean_centres, sub_zero, mul_one] at h
  rw [wr, h]
  simp [centres, Fin.sum_univ_two]

example : rr (1 / 2) (by norm_num) 1 = 1 / 16 := by
  rw [rr_eq]; norm_num

example : wr (1 / 2) 2 = 5 / 16 := by
  rw [wr_eq]; norm_num [sum_range_succ]

example : rr (3 / 2) (by norm_num) 1 = 81 / 16 := by
  rw [rr_eq]; norm_num

example : wr (3 / 2) 2 = 45 / 16 := by
  rw [wr_eq]; norm_num [sum_range_succ]

example : rr 1 one_pos 1 = 1 ∧ wr 1 2 = 1 := by
  rw [rr_eq, wr_eq]; norm_num [sum_range_succ]

example : rr (3 / 4) (by norm_num) 5 < wr (3 / 4) 10 := by
  have h := (reshuffling_versus_replacement (n := 2) le_rfl one_ne_zero (η := 3 / 4)
    (by norm_num) centres ⟨0, 1, by norm_num [centres]⟩ 0 (T := 5) (by norm_num)).1
  simp only [mean_centres, sub_zero] at h
  exact h.2 (by norm_num)

example : Tendsto (fun T => rr (1 / 2) (by norm_num) T) atTop (𝓝 (1 / 15)) ∧
    Tendsto (fun N => wr (1 / 2) N) atTop (𝓝 (1 / 3)) ∧
    (1 / 15 : ℝ) = ((2 : ℝ) - (1 + 1 / 2) * (1 - (1 / 2) ^ 2) /
      ((1 - 1 / 2) * (1 + (1 / 2) ^ 2))) / (2 - 1) * (1 / 3) ∧
    ((2 : ℝ) - (1 + 1 / 2) * (1 - (1 / 2) ^ 2) / ((1 - 1 / 2) * (1 + (1 / 2) ^ 2))) / (2 - 1) =
      1 / 5 := by
  obtain ⟨h1, h2, h3⟩ := reshuffling_limits (n := 2) (h := 1) (η := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) centres 0
  simp only [mean_centres, sub_zero] at h1 h2 h3
  have e1 : ((1 / 2 * 1) ^ 2 * ((∑ k, centres k ^ 2) / ((2 : ℕ) : ℝ)) *
      ((((2 : ℕ) : ℝ) * ∑ l ∈ range 2, (1 - 1 / 2 * 1) ^ (2 * l) -
        (∑ l ∈ range 2, (1 - 1 / 2 * 1 : ℝ) ^ l) ^ 2) / (((2 : ℕ) : ℝ) - 1)) /
          (1 - (1 - 1 / 2 * 1) ^ (2 * 2)) : ℝ) = 1 / 15 := by
    norm_num [centres, Fin.sum_univ_two, sum_range_succ]
  have e2 : ((1 / 2 * 1) ^ 2 * ((∑ k, centres k ^ 2) / ((2 : ℕ) : ℝ)) /
      (1 - (1 - 1 / 2 * 1) ^ 2) : ℝ) = 1 / 3 := by
    norm_num [centres, Fin.sum_univ_two]
  have h4 := h3 le_rfl
  rw [e1, e2] at h4
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [← e1]; exact h1
  · rw [← e2]; exact h2
  · convert h4 using 3
    norm_num

example : ∑' ω, ((randomReshuffling (fun k (y : Fin 1 → ℝ) => 1 / 2 * (y 0 - ![(5 : ℝ)] k) ^ 2)
    (differentiable_components 1 ![(5 : ℝ)]) (1 / 2) (by norm_num) (fun _ => 0) 2).val.law
      ω).toReal * (ω.2.1 (Fin.last 2) 0 - 5) ^ 2 = 25 / 16 := by
  have h := reshuffling_mean_error (n := 1) 1 (η := 1 / 2) (by norm_num) ![(5 : ℝ)]
    (fun _ => 0) 2
  have hm : (∑ k, ![(5 : ℝ)] k) / ((1 : ℕ) : ℝ) = 5 := by simp
  simp only [hm] at h
  rw [h]
  norm_num

example : Tendsto (fun ε : ℝ => ((2 : ℝ) - (1 + (1 - ε)) * (1 - (1 - ε) ^ 2) /
    ((1 - (1 - ε)) * (1 + (1 - ε) ^ 2))) / ((2 : ℝ) - 1) / ε ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h := reshuffling_small_steps (n := 2) le_rfl
  norm_num at h
  convert h using 2
  norm_num

end Cslib.MachineLearning.ReshufflingOnQuadratics
