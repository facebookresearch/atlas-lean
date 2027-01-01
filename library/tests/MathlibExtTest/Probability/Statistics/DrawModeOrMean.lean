/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.DrawModeOrMean

@[expose] public section

/-!
# Tests for draw, mode or mean

Some tests take the right grade and the draws as hypotheses and use only their means, variances and
covariances.

* The law $(0, 11/20, 9/20)$ on the grades $1, 2, 3$ has a strictly larger mean than
  $(3/10, 3/10, 2/5)$, from the comparison of means and its equality case.
* A law at one point $c$: the variance is $0$, $c$ is the only report with error $0$, and the
  average of $n \ge 1$ draws equal to $c$ has error $0$.
* A right grade with mean $3/2$ and variance $1/4$: the report $3/2$ has error $1/4$, and the
  reports $1$ and $2$ have error $1/2$.
* In the same setting, the average of two draws with the same mean and variance, uncorrelated with
  each other and with the right grade, has error $3/8$.
* One draw with the mean and the variance $v$ of the right grade, uncorrelated with it, has error
  $2v$.
* Six answers with reports among five grades: two answers get the same report.
* For the law $(3/10, 3/10, 2/5)$, $\sum_i p_i^2 \le 2/5$.
-/

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.DrawModeOrMean

namespace MathlibExtTest.Probability.Statistics.DrawModeOrMean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The law $(0, 11/20, 9/20)$ on the grades $1, 2, 3$ has a strictly larger mean than the law
$(3/10, 3/10, 2/5)$. -/
example :
    ∑ i ∈ range 3, ((i : ℝ) + 1) * [3 / 10, 3 / 10, 2 / 5].getD i 0 <
      ∑ i ∈ range 3, ((i : ℝ) + 1) * [0, 11 / 20, 9 / 20].getD i 0 := by
  obtain ⟨-, -, -, -, hdom, -⟩ := mode_can_reverse
  have hsum : ∑ i ∈ range 3, ([3 / 10, 3 / 10, 2 / 5] : List ℝ).getD i 0 =
      ∑ i ∈ range 3, ([0, 11 / 20, 9 / 20] : List ℝ).getD i 0 := by
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  obtain ⟨hle, hiff⟩ := mean_order (x := fun i : ℕ => (i : ℝ) + 1) (k := 3)
    (fun i _ => by simp) hsum hdom
  refine lt_of_le_of_ne hle fun h => ?_
  have := (hiff (fun i _ => by simp) |>.1 h) 0 (by norm_num)
  norm_num at this

/-- For a right grade that is the constant $c$, the variance is $0$, $c$ is the only report with
error $0$, and the average of $n \ge 1$ draws equal to $c$ has error $0$. -/
example (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    variance (fun _ : Ω => c) P = 0 ∧ (∀ r : ℝ, ∫ _ : Ω, (c - r) ^ 2 ∂P = 0 ↔ r = c) ∧
      ∫ _ : Ω, (c - (∑ _ : Fin n, c) / n) ^ 2 ∂P = 0 := by
  have hv : variance (fun _ : Ω => c) P = 0 := by
    rw [variance_eq_integral measurable_const.aemeasurable]
    simp
  have hm : P[fun _ : Ω => c] = c := by simp
  refine ⟨hv, ?_, ?_⟩
  · exact (fixed_report (memLp_const c) hm hv).2.1
  · have := average_of_draws (P := P) hn (Y := fun _ => c) (D := fun _ _ => c)
      (memLp_const c) (fun _ => memLp_const c) (fun _ => covariance_const_right c)
      (fun _ _ _ => covariance_const_right c) hm (fun _ => hm) hv (fun _ => hv)
    rw [this, mul_zero]

/-- For a right grade with mean $3/2$ and variance $1/4$, the report $3/2$ has error $1/4$ and the
reports $1$ and $2$ have error $1/2$. -/
example {Y : Ω → ℝ} (hY : MemLp Y 2 P) (hm : P[Y] = 3 / 2) (hv : variance Y P = 1 / 4) :
    ∫ ω, (Y ω - 3 / 2) ^ 2 ∂P = 1 / 4 ∧ ∫ ω, (Y ω - 1) ^ 2 ∂P = 1 / 2 ∧
      ∫ ω, (Y ω - 2) ^ 2 ∂P = 1 / 2 := by
  obtain ⟨h1, -, -⟩ := fixed_report hY hm hv
  refine ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, by rw [h1]; norm_num⟩

/-- In the same setting, the average of two uncorrelated draws has error $3/8$. -/
example {Y : Ω → ℝ} {D : Fin 2 → Ω → ℝ} (hY : MemLp Y 2 P) (hD : ∀ i, MemLp (D i) 2 P)
    (hYD : ∀ i, cov[Y, D i; P] = 0) (hDD : ∀ i j, i ≠ j → cov[D i, D j; P] = 0)
    (hmY : P[Y] = 3 / 2) (hmD : ∀ i, P[D i] = 3 / 2) (hvY : variance Y P = 1 / 4)
    (hvD : ∀ i, variance (D i) P = 1 / 4) :
    ∫ ω, (Y ω - (∑ i, D i ω) / (2 : ℕ)) ^ 2 ∂P = 3 / 8 := by
  rw [average_of_draws (by norm_num) hY hD hYD hDD hmY hmD hvY hvD]
  norm_num

/-- One draw uncorrelated with the right grade has error $2v$. -/
example {Y : Ω → ℝ} {D : Fin 1 → Ω → ℝ} (hY : MemLp Y 2 P) (hD : ∀ i, MemLp (D i) 2 P)
    (hYD : ∀ i, cov[Y, D i; P] = 0) {μ v : ℝ} (hmY : P[Y] = μ) (hmD : ∀ i, P[D i] = μ)
    (hvY : variance Y P = v) (hvD : ∀ i, variance (D i) P = v) :
    ∫ ω, (Y ω - (∑ i, D i ω) / (1 : ℕ)) ^ 2 ∂P = 2 * v := by
  rw [average_of_draws le_rfl hY hD hYD (fun i j hij => absurd (Subsingleton.elim i j) hij) hmY
    hmD hvY hvD]
  norm_num

/-- Six answers with reports among five grades: two of them get the same report. -/
example (r : Fin 6 → ℕ) (hr : ∀ a, r a < 5) : ∃ a b, a ≠ b ∧ r a = r b := by
  obtain ⟨a, -, b, -, hab, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin 6))) (t := range 5) (f := r) (by simp)
    (fun a _ => Finset.mem_coe.2 (Finset.mem_range.2 (hr a)))
  exact ⟨a, b, hab, h⟩

/-- For the law $(3/10, 3/10, 2/5)$, $\sum_i p_i^2 \le 2/5$. -/
example : ∑ i ∈ range 3, ([3 / 10, 3 / 10, 2 / 5] : List ℝ).getD i 0 ^ 2 ≤ 2 / 5 := by
  have hmax : ∀ i < 3, ([3 / 10, 3 / 10, 2 / 5] : List ℝ).getD i 0 ≤
      ([3 / 10, 3 / 10, 2 / 5] : List ℝ).getD 2 0 := by
    intro i hi
    interval_cases i <;> norm_num
  have hp : ∀ i, 0 ≤ ([3 / 10, 3 / 10, 2 / 5] : List ℝ).getD i 0 := by
    intro i
    rcases lt_or_ge i 3 with h | h
    · interval_cases i <;> norm_num
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      simp
  have hp1 : ∑ i ∈ range 3, ([3 / 10, 3 / 10, 2 / 5] : List ℝ).getD i 0 = 1 := by
    simp only [sum_range_succ, sum_range_zero]
    norm_num
  have h := (chance_of_right_grade (by norm_num : 2 < 3) hmax).2.2 hp hp1
  norm_num at h ⊢
  exact h

end MathlibExtTest.Probability.Statistics.DrawModeOrMean
