/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.OneFactorAtATime
import MathlibExt.Probability.Distributions.CochranIndependence
import Mathlib.Tactic

/-!
# Tests for one component at a time against all at once

* A noise that satisfies every hypothesis: $\sigma$ times independent standard Gaussian
  variables, one per run.
* One component ($K = 1$) and two runs: one at a time with one run of each kind and the balanced
  design with the settings $-1, 1$ both have variance $2\sigma^2$, that is $4\sigma^2/N$ for
  $N = 2$.
* The four sign pairs $(x_{i1},x_{i2})$ used once each, with $x_{i3} = x_{i1} x_{i2}$: every
  component is balanced, every effect is estimated with variance $\sigma^2$, the weights $x_{ij}/2$
  reach the lower bound, and an interaction between the first two components adds $2\gamma$ to the
  mean of the estimate for the third.
* One at a time with an interaction, for two components: the mean $2\beta_1 - 2\gamma$.
* Numbers for the split: $K = 4$ with $n_0 = 2$ and $n_1 = 1$ reaches $(1 + 2)^2 = 9$, against $10$
  for equal counts of one. For $K = 10$ with $6$ default runs and one of each variant the product is
  $56/3 \ge (1 + \sqrt{10})^2$. A design with ten balanced components on $16$ runs exists.
* The degenerate noise $\sigma = 0$.
-/

namespace MathlibExtTest.Probability.Statistics.OneFactorAtATime

open MathlibExt.Probability.Statistics.OneFactorAtATime
open MeasureTheory ProbabilityTheory Finset

/-! ### A noise that satisfies the hypotheses -/

/-- The law of independent standard Gaussian noises, one per run. -/
noncomputable abbrev gaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- The noise $\sigma Z_i$ of a run, $Z_i$ standard Gaussian, has a finite second moment. -/
theorem gauss_memLp {ι : Type*} [Fintype ι] (σ : ℝ) (i : ι) :
    MemLp (fun ω : ι → ℝ => σ * ω i) 2 (gaussPi ι) :=
  ((memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)).const_mul σ

/-- The noises $\sigma Z_i$ of two runs have covariance $\sigma^2$ for the same run and $0$
otherwise. -/
theorem gauss_cov {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ℝ) (i i' : ι) :
    cov[fun ω : ι → ℝ => σ * ω i, fun ω => σ * ω i'; gaussPi ι] =
      if i = i' then σ ^ 2 else 0 := by
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have h := covariance_mulVec_pi_gaussianReal (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) i i'
  simp only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.mul_one, Matrix.one_apply] at h
  rw [h]
  split_ifs <;> ring

/-- The noise $\sigma Z_i$ of a run has mean $0$. -/
theorem gauss_mean {ι : Type*} [Fintype ι] (σ : ℝ) (i : ι) :
    ∫ ω, σ * ω i ∂(gaussPi ι) = 0 := by
  rw [integral_const_mul, integral_eval, integral_id_gaussianReal, mul_zero]

/-! ### One component -/

-- `one_at_a_time` with one default run and one run with the only component on: variance `2σ²`.
example (σ β₀ : ℝ) (β : Fin 1 → ℝ) :
    let est := fun ω : Fin 2 → ℝ =>
      (∑ i ∈ {1}, response β₀ β (fun i _ => if i = 1 then 1 else -1) (fun i => σ * ω i) i) /
          ({1} : Finset (Fin 2)).card -
        (∑ i ∈ {0}, response β₀ β (fun i _ => if i = 1 then 1 else -1) (fun i => σ * ω i) i) /
          ({0} : Finset (Fin 2)).card
    ∫ ω, est ω ∂(gaussPi (Fin 2)) = 2 * β 0 ∧ Var[est; gaussPi (Fin 2)] = 2 * σ ^ 2 := by
  have h := one_at_a_time (fun (i : Fin 2) (_ : Fin 1) => if i = 1 then (1 : ℝ) else -1) 0
    {0} {1} (singleton_nonempty _) (singleton_nonempty _)
    (fun i hi k => by simp at hi; simp [hi])
    (fun i hi k => by simp at hi; simp [hi, Fin.fin_one_eq_zero k])
    σ (gauss_memLp σ) (gauss_cov σ) (gauss_mean σ) β₀ β
  refine ⟨h.1, ?_⟩
  rw [h.2]
  norm_num
  ring

/-- The settings $-1, 1$ of one component on two runs are balanced. -/
theorem two_runs_balanced :
    IsBalancedComponent (fun (i : Fin 2) (_ : Fin 1) => if i = 1 then (1 : ℝ) else -1) 0 := by
  refine ⟨fun i => ?_, ?_, fun k hk => absurd (Fin.fin_one_eq_zero k) hk⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

-- `all_at_once` on these two runs: variance `4σ²/2 = 2σ²`, as for one at a time.
example (σ β₀ : ℝ) (β : Fin 1 → ℝ) :
    Var[fun ω : Fin 2 → ℝ =>
      2 / (Fintype.card (Fin 2) : ℝ) * ∑ i, (if i = 1 then (1 : ℝ) else -1) *
        response β₀ β (fun i _ => if i = 1 then 1 else -1) (fun i => σ * ω i) i;
      gaussPi (Fin 2)] = 2 * σ ^ 2 := by
  have h := all_at_once (μ := gaussPi (Fin 2)) _ 0 two_runs_balanced σ (gauss_memLp σ)
    (gauss_cov σ) (gauss_mean σ) β₀ β
  obtain ⟨-, -, hlin, -, hvar⟩ := h
  rw [funext hlin] at hvar
  rw [hvar]
  norm_num
  ring

/-! ### The four runs with `x₃ = x₁ x₂` -/

/-- The four runs $(-1, -1, 1)$, $(1, -1, -1)$, $(-1, 1, -1)$, $(1, 1, 1)$ of three components,
in which the third setting is the product of the first two. -/
def half : Fin 4 → Fin 3 → ℝ :=
  ![![-1, -1, 1], ![1, -1, -1], ![-1, 1, -1], ![1, 1, 1]]

/-- Every component of the four runs with $x_{i3} = x_{i1} x_{i2}$ is balanced. -/
theorem half_balanced (j : Fin 3) : IsBalancedComponent half j := by
  refine ⟨fun i => ?_, ?_, fun k hk => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [half]
  · fin_cases j <;> simp [half, Fin.sum_univ_four]
  · fin_cases j <;> fin_cases k <;> simp_all [half, Fin.sum_univ_four]

-- `all_at_once` on the half fraction: each effect estimate has variance `4σ²/4 = σ²`.
example (σ β₀ : ℝ) (β : Fin 3 → ℝ) (j : Fin 3) :
    Var[fun ω : Fin 4 → ℝ =>
      2 / (Fintype.card (Fin 4) : ℝ) * ∑ i, half i j * response β₀ β half (fun i => σ * ω i) i;
      gaussPi (Fin 4)] = σ ^ 2 := by
  obtain ⟨-, -, hlin, -, hvar⟩ := all_at_once (μ := gaussPi (Fin 4)) half j (half_balanced j) σ
    (gauss_memLp σ) (gauss_cov σ) (gauss_mean σ) β₀ β
  rw [funext hlin] at hvar
  rw [hvar]
  norm_num

-- `four_sigma_sq_div_card_le_variance`, item 3: for `σ ≠ 0` the weights `x_ij / 2` of the half
-- fraction reach the bound `4σ²/4 = σ²`; their unbiasedness comes from `all_at_once`.
example (σ : ℝ) (hσ : σ ≠ 0) (β₀ : ℝ) (β : Fin 3 → ℝ) (j : Fin 3) :
    Var[fun ω : Fin 4 → ℝ => ∑ i, (half i j / 2) * response β₀ β half (fun i => σ * ω i) i;
      gaussPi (Fin 4)] = σ ^ 2 := by
  have hunb : ∀ (b₀ : ℝ) (b : Fin 3 → ℝ), ∫ ω, ∑ i, (half i j / 2) *
      response b₀ b half (fun i => σ * ω i) i ∂(gaussPi (Fin 4)) = 2 * b j := by
    intro b₀ b
    obtain ⟨-, -, hlin, hmean, -⟩ := all_at_once (μ := gaussPi (Fin 4)) half j (half_balanced j)
      σ (gauss_memLp σ) (gauss_cov σ) (gauss_mean σ) b₀ b
    rw [← hmean]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hlin, Fintype.card_fin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨-, -, heq⟩ := four_sigma_sq_div_card_le_variance (μ := gaussPi (Fin 4)) half
    (fun i k => by fin_cases i <;> fin_cases k <;> simp [half]) j σ (gauss_memLp σ)
    (gauss_cov σ) (gauss_mean σ) _ hunb β₀ β
  have h := (heq hσ).mpr ⟨half_balanced j, fun i => by simp [Fintype.card_fin]; ring⟩
  rw [h]
  norm_num

-- `with_interaction`, item 2: with an interaction `γ` between the first two components, the
-- balanced estimate for the third has mean `2β₃ + 2γ`.
example (σ β₀ γ : ℝ) (β : Fin 3 → ℝ) :
    ∫ ω, 2 / (Fintype.card (Fin 4) : ℝ) * ∑ i, half i 2 *
        (response β₀ β half (fun i => σ * ω i) i + γ * half i 0 * half i 1) ∂(gaussPi (Fin 4)) =
      2 * β 2 + 2 * γ := by
  have hint : ∀ i, Integrable (fun ω : Fin 4 → ℝ => σ * ω i) (gaussPi (Fin 4)) :=
    fun i => (gauss_memLp σ i).integrable one_le_two
  obtain ⟨-, h2, -⟩ := with_interaction (μ := gaussPi (Fin 4)) (0 : Fin 3) 1 (by decide)
    hint (gauss_mean σ) β₀ β γ
  rw [h2 half 2 inferInstance (half_balanced 2)]
  simp [half, Fin.sum_univ_four]
  norm_num

-- `with_interaction`, item 3: the balanced estimate for the first component has mean `2β₁`.
example (σ β₀ γ : ℝ) (β : Fin 3 → ℝ) :
    ∫ ω, 2 / (Fintype.card (Fin 4) : ℝ) * ∑ i, half i 0 *
        (response β₀ β half (fun i => σ * ω i) i + γ * half i 0 * half i 1) ∂(gaussPi (Fin 4)) =
      2 * β 0 := by
  have hint : ∀ i, Integrable (fun ω : Fin 4 → ℝ => σ * ω i) (gaussPi (Fin 4)) :=
    fun i => (gauss_memLp σ i).integrable one_le_two
  obtain ⟨-, -, h3⟩ := with_interaction (μ := gaussPi (Fin 4)) (0 : Fin 3) 1 (by decide)
    hint (gauss_mean σ) β₀ β γ
  exact h3 half inferInstance (half_balanced 0) (half_balanced 1).2.1

/-! ### One at a time with an interaction -/

-- `with_interaction`, item 1, for two components, a default run and a run with the first
-- component on: the mean is `2β₁ - 2γ`.
example (σ β₀ γ : ℝ) (β : Fin 2 → ℝ) :
    let x : Fin 2 → Fin 2 → ℝ := fun i k => if i = 1 ∧ k = 0 then 1 else -1
    ∫ ω, ((∑ i ∈ ({1} : Finset (Fin 2)),
          (response β₀ β x (fun i => σ * ω i) i + γ * x i 0 * x i 1)) / ({1} : Finset _).card -
        (∑ i ∈ ({0} : Finset (Fin 2)),
          (response β₀ β x (fun i => σ * ω i) i + γ * x i 0 * x i 1)) / ({0} : Finset _).card)
        ∂(gaussPi (Fin 2)) = 2 * β 0 - 2 * γ := by
  intro x
  have hint : ∀ i, Integrable (fun ω : Fin 2 → ℝ => σ * ω i) (gaussPi (Fin 2)) :=
    fun i => (gauss_memLp σ i).integrable one_le_two
  obtain ⟨h1, -, -⟩ := with_interaction (μ := gaussPi (Fin 2)) (0 : Fin 2) 1 (by decide)
    hint (gauss_mean σ) β₀ β γ
  exact h1 x {0} {1} (singleton_nonempty _) (singleton_nonempty _)
    (fun i hi k => by simp at hi; simp [x, hi])
    (fun i hi k => by simp at hi; by_cases hk : k = 0 <;> simp [x, hi, hk])

/-! ### Numbers for the split -/

-- `best_split` for `K = 4`: `n₀ = 2 n₁` reaches `(1 + 2)² = 9`; equal numbers give `10`.
example : (1 / (2 : ℝ) + 1 / 1) * (2 + (4 : ℕ) * 1) = (1 + √(4 : ℕ)) ^ 2 ∧
    (1 / (1 : ℝ) + 1 / 1) * (1 + (4 : ℕ) * 1) = 10 := by
  have h := best_split 4 (n₀ := 2) (n₁ := 1) (by norm_num) (by norm_num)
  have hs : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨h.2.1.mpr (by rw [hs]; norm_num), ?_⟩
  rw [(best_split 4 (n₀ := 1) (n₁ := 1) one_pos one_pos).2.2]
  norm_num

-- `best_split` for `K = 10` with `6` default runs and one run of each variant: the product is
-- `(7/6) · 16 = 56/3`, at least `(1 + √10)²`.
example : (1 + √(10 : ℕ)) ^ 2 ≤ (1 / (6 : ℝ) + 1 / 1) * (6 + (10 : ℕ) * 1) ∧
    (1 / (6 : ℝ) + 1 / 1) * (6 + (10 : ℕ) * 1) = 56 / 3 :=
  ⟨(best_split 10 (n₀ := 6) (n₁ := 1) (by norm_num) one_pos).1, by norm_num⟩

-- `exists_balanced_design`: ten balanced components on the `16` on–off patterns of four factors.
example : ∃ x : (Fin 4 → Bool) → Fin 10 → ℝ, ∀ k, IsBalancedComponent x k :=
  exists_balanced_design 4 (by norm_num)

-- `one_at_a_time` with `σ = 0`: the estimate has variance `0`.
example (β₀ : ℝ) (β : Fin 1 → ℝ) :
    Var[fun ω : Fin 2 → ℝ =>
      (∑ i ∈ {1}, response β₀ β (fun i _ => if i = 1 then 1 else -1) (fun i => 0 * ω i) i) /
          ({1} : Finset (Fin 2)).card -
        (∑ i ∈ {0}, response β₀ β (fun i _ => if i = 1 then 1 else -1) (fun i => 0 * ω i) i) /
          ({0} : Finset (Fin 2)).card; gaussPi (Fin 2)] = 0 := by
  have h := one_at_a_time (fun (i : Fin 2) (_ : Fin 1) => if i = 1 then (1 : ℝ) else -1) 0
    {0} {1} (singleton_nonempty _) (singleton_nonempty _)
    (fun i hi k => by simp at hi; simp [hi])
    (fun i hi k => by simp at hi; simp [hi, Fin.fin_one_eq_zero k])
    0 (gauss_memLp 0) (gauss_cov 0) (gauss_mean 0) β₀ β
  rw [h.2]
  norm_num

end MathlibExtTest.Probability.Statistics.OneFactorAtATime
