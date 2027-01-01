/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.IgnoredRunVariance
import MathlibExt.Probability.Statistics.Measurement.Generalizability

/-!
# Run noise and item noise: examples

Exact cases of the run model and of its error bars:

* `one_pair_of_runs`: $S = 1$, $Q = 4$, $\alpha = \tau^2 = 1$; the variance $5/4$ of the overall
  mean against the mean $1/4$ of the usual error bar;
* `no_run_noise`: $\alpha=0$, $S=1$, $Q\ge2$; the usual error bar has the right mean;
* `two_pairs_one_item`: $S = 2$, $Q = 1$; the variance $(\alpha + \tau^2)/2$ and the error bar from
  the runs;
* `level_at_three_times`: for $\tau^2>0$ and $Q\alpha=3\tau^2$ the argument of the standard normal
  distribution function reduces to $z/2$;
* `two_fair_signs`: two fair signs on a finite space follow the run model;
* `one_item_as_crossed_design`: for $S\ge1$ and $Q=1$ the variance of the overall mean is the
  absolute error variance of a crossed person-by-item design.
-/

namespace MathlibExtTest.Probability.Statistics.IgnoredRunVariance

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.IgnoredRunVariance
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **In the run model with $\alpha = \tau^2 = 1$, one pair of runs and $Q = 4$ items, the overall
mean has the variance $5/4$, while the usual error bar of the pair has the mean $1/4$.** On a
probability space, let $A$ and $E_q$, $q < 4$, follow the run model with the variances $1$ and $1$,
and let $\bar D$ be the mean of the differences $\Delta + A + E_q$. Then $\operatorname{Var}\bar
D=5/4$, and the sample variance of the four differences with denominator $3$, divided by $4$, has
expectation $1/4$. -/
theorem one_pair_of_runs [IsProbabilityMeasure μ] {Δ : ℝ} {A : Fin 1 → Ω → ℝ}
    {E : Fin 1 → Fin 4 → Ω → ℝ} (h : RunModel μ A E 1 1) :
    Var[overallMean Δ A E; μ] = 5 / 4 ∧ μ[itemErrorBar Δ A E 0] = 1 / 4 := by
  obtain ⟨-, -, -, hv, -⟩ := more_items_leave_run_noise (Δ := Δ) h one_pos (by norm_num)
  obtain ⟨hb, -⟩ := item_error_bar_misses_runs (Δ := Δ) h (by norm_num) 0
  refine ⟨?_, ?_⟩
  · rw [hv]
    norm_num
  · rw [hb]
    norm_num

/-- **In the run model with $\alpha = 0$, one pair of runs and $Q \ge 2$ items, the overall mean has
the variance $\tau^2/Q$, the mean of the usual error bar.** On a probability space, let $A$ and
$E_q$, $q < Q$, follow the run model with the variances $0$ and $\tau^2$, and let $\bar D$ be the
mean of the differences $\Delta + A + E_q$. Then $\operatorname{Var}\bar D=\tau^2/Q$, and the usual
error bar has this expectation. -/
theorem no_run_noise [IsProbabilityMeasure μ] {Q : ℕ} (hQ : 2 ≤ Q) {Δ τ2 : ℝ}
    {A : Fin 1 → Ω → ℝ} {E : Fin 1 → Fin Q → Ω → ℝ} (h : RunModel μ A E 0 τ2) :
    Var[overallMean Δ A E; μ] = τ2 / Q ∧ μ[itemErrorBar Δ A E 0] = Var[overallMean Δ A E; μ] := by
  obtain ⟨-, -, -, hv, -⟩ := more_items_leave_run_noise (Δ := Δ) h one_pos (by omega)
  obtain ⟨hb, -⟩ := item_error_bar_misses_runs (Δ := Δ) h hQ 0
  have hv' : Var[overallMean Δ A E; μ] = τ2 / Q := by
    rw [hv]
    simp
  exact ⟨hv', by rw [hb, hv']⟩

/-- **In the run model with two pairs of runs and one item, the overall mean has the variance
$(\alpha + \tau^2)/2$, the mean of the error bar from the two run means.** On a probability space,
let $A_r$ and $E_r$, $r < 2$, follow the run model with the variances $\alpha$ and $\tau^2$, and let
$\bar D$ be the mean of the two differences $\Delta + A_r + E_r$. Then $\operatorname{Var}\bar
D=(\alpha+\tau^2)/2$, and the sample variance of the two run means divided by $2$ has this
expectation. -/
theorem two_pairs_one_item [IsProbabilityMeasure μ] {Δ α τ2 : ℝ} {A : Fin 2 → Ω → ℝ}
    {E : Fin 2 → Fin 1 → Ω → ℝ} (h : RunModel μ A E α τ2) :
    Var[overallMean Δ A E; μ] = (α + τ2) / 2 ∧ μ[runErrorBar Δ A E] = (α + τ2) / 2 := by
  obtain ⟨-, -, -, hv, -⟩ := more_items_leave_run_noise (Δ := Δ) h two_pos one_pos
  have hv' : Var[overallMean Δ A E; μ] = (α + τ2) / 2 := by
    rw [hv]
    push_cast
    ring
  exact ⟨hv', by rw [run_error_bar_is_unbiased h le_rfl one_pos, hv']⟩

/-- **When $Q\alpha=3\tau^2$ with $\tau^2>0$, the expression $2(1-\Phi(z/\sqrt{1+Q\alpha/\tau^2}))$
simplifies to $2(1-\Phi(z/2))$ for every real $z$.** Let $\alpha \ge 0$ and $\tau^2 > 0$ be real
numbers and $Q$ a natural number with $Q\alpha = 3\tau^2$, let $z$ be a real number and $\Phi$ the
distribution function of the standard normal law. Then $2(1 - \Phi(z/\sqrt{1 + Q\alpha/\tau^2})) =
2(1 - \Phi(z/2))$. -/
theorem level_at_three_times {Q : ℕ} {α τ2 : ℝ≥0} (hτ : 0 < τ2) (h3 : (Q : ℝ) * α = 3 * τ2)
    (z : ℝ) : 2 * (1 - cdf (gaussianReal 0 1) (z / √(1 + Q * α / τ2))) =
      2 * (1 - cdf (gaussianReal 0 1) (z / 2)) := by
  have hτ0 : (τ2 : ℝ) ≠ 0 := by exact_mod_cast hτ.ne'
  have : 1 + (Q : ℝ) * α / τ2 = 2 ^ 2 := by
    rw [h3]
    field_simp
    norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

-- The sign `1` or `-1` of a truth value.
private noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1

-- Two independent fair truth values.
private noncomputable abbrev twoCoins : Measure (Bool × Bool) :=
  uniformOn Set.univ

-- An integral under two fair truth values is the average of the values at the 4 outcomes.
private theorem integral_twoCoins (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂twoCoins = (f (true, true) + f (true, false) + f (false, true) +
      f (false, false)) / 4 := by
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, uniformOn_univ, Fintype.sum_prod_type]
  ring

/-- **Two independent fair signs follow the run model with the variances $1$ and $1$ for one pair of
runs and one item, and their sum has the variance $2$.** On the $4$ outcomes of two fair coins, each
with the probability $1/4$, let $A$ be $1$ or $-1$ as the first coin falls and $E$ be $1$ or $-1$ as
the second coin falls. Then $A$ and $E$ follow the run model with the variances $1$ and $1$, and the
overall mean $A + E$ of the one difference for $\Delta = 0$ has the variance $2$. -/
theorem two_fair_signs :
    RunModel twoCoins (fun (_ : Fin 1) ω => sign ω.1) (fun (_ : Fin 1) (_ : Fin 1) ω => sign ω.2)
      1 1 ∧
    Var[overallMean 0 (fun (_ : Fin 1) ω => sign ω.1) (fun (_ : Fin 1) (_ : Fin 1) ω => sign ω.2);
      twoCoins] = 2 := by
  have hmod : RunModel twoCoins (fun (_ : Fin 1) ω => sign ω.1)
      (fun (_ : Fin 1) (_ : Fin 1) ω => sign ω.2) 1 1 :=
    { memLp_run := fun _ => MemLp.of_discrete
      memLp_item := fun _ _ => MemLp.of_discrete
      integral_run := fun _ => by rw [integral_twoCoins]; simp [sign]
      integral_item := fun _ _ => by rw [integral_twoCoins]; simp [sign]
      cov_run := fun r s => by
        rw [Subsingleton.elim r s, ite_eq_left rfl, covariance, integral_twoCoins,
          integral_twoCoins]
        simp [sign]
        norm_num
      cov_item := fun r q s p => by
        rw [Subsingleton.elim r s, Subsingleton.elim q p, ite_eq_left ⟨rfl, rfl⟩, covariance,
          integral_twoCoins, integral_twoCoins]
        simp [sign]
        norm_num
      cov_run_item := fun r s q => by
        rw [covariance, integral_twoCoins, integral_twoCoins, integral_twoCoins]
        simp [sign] }
  refine ⟨hmod, ?_⟩
  obtain ⟨-, -, -, hv, -⟩ := more_items_leave_run_noise (Δ := 0) hmod one_pos one_pos
  rw [hv]
  norm_num

open MathlibExt.Probability.Statistics.Measurement in
/-- **For one item and $S \ge 1$ pairs of runs in the run model, the variance of the overall mean is
the absolute error variance of the crossed person-by-item design with the single item as the person
and the pairs of runs as its items.** On a probability space, let $A_r$ and $E_r$, $r < S$, follow
the run model with the variances $\alpha$ and $\tau^2$, and let $\bar D$ be the mean of the $S$
differences $\Delta + A_r + E_r$. For the scores $X_r=\Delta+A_r+E_r$ of one person with no person
effect, item effects $A_r$ and residuals $E_r$, the variance of the absolute error $\frac1S\sum_r
X_r-\Delta$ equals $\operatorname{Var}\bar D$. -/
theorem one_item_as_crossed_design [IsProbabilityMeasure μ] {n : ℕ} {Δ α τ2 : ℝ}
    {A : Fin (n + 1) → Ω → ℝ} {E : Fin (n + 1) → Fin 1 → Ω → ℝ} (h : RunModel μ A E α τ2) :
    Var[overallMean Δ A E; μ] =
      Var[Delta_p Δ (fun (_ : Unit) r ω => Δ + 0 + A r ω + E r 0 ω) (fun _ _ => 0) (); μ] := by
  have hS : 0 < n + 1 := n.succ_pos
  have hα : 0 ≤ α := by
    have := h.cov_run ⟨0, hS⟩ ⟨0, hS⟩
    rw [ite_eq_left rfl, covariance_self (h.memLp_run _).aemeasurable] at this
    rw [← this]
    exact variance_nonneg _ _
  have hτ : 0 ≤ τ2 := by
    have := h.cov_item ⟨0, hS⟩ 0 ⟨0, hS⟩ 0
    rw [ite_eq_left ⟨rfl, rfl⟩, covariance_self (h.memLp_item _ _).aemeasurable] at this
    rw [← this]
    exact variance_nonneg _ _
  have hmain := (variance_absolute_relative_errors (μ := μ) Δ
    (fun (_ : Unit) r ω => Δ + 0 + A r ω + E r 0 ω) (fun _ _ => 0) A (fun _ r => E r 0) 0 α τ2 ()
    (fun _ _ => rfl) (fun _ => memLp_const 0) h.memLp_run (fun _ r => h.memLp_item r 0)
    (fun _ => by simp) h.integral_run (fun _ r => h.integral_item r 0)
    (fun _ _ => by simp) h.cov_run
    (fun _ r _ s => by rw [h.cov_item]; simp)
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun i _ j => h.cov_run_item i j 0)
    (fun _ i j => by rw [covariance_comm]; exact h.cov_run_item j i 0)
    le_rfl hα hτ (by positivity)).1
  obtain ⟨-, -, -, hv, -⟩ := more_items_leave_run_noise (Δ := Δ) h hS one_pos
  rw [hmain, hv, Fintype.card_fin]
  push_cast
  ring

end MathlibExtTest.Probability.Statistics.IgnoredRunVariance
