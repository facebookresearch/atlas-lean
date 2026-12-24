/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cooperation between reactive strategies in the repeated donation game

For two reactive strategies in `[0, 1]²` with reactivities `ρᵢ = pᵢ - qᵢ`, the cooperation
marginals converge from every initial outcome distribution when `|ρ₁ρ₂| < 1`. This gives the
limit of player 1's expected stage payoff for `0 < c < b`, and the self-play rate.

## References

* Josef Tkadlec, Christian Hilbe, and Martin A. Nowak, "Mutation enhances cooperation in direct
  reciprocity", Proc. Natl. Acad. Sci. USA 120 (2023), e2221080120, SI Appendix, Note 2, Lemma 1
  (cooperation and payoff formulas). https://doi.org/10.1073/pnas.2221080120
-/

public section

namespace Domains.Biology.Ecology.ReactiveDonationGame

open Filter Matrix Topology WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open Domains.Biology.Ecology.ZeroDeterminantStrategyMarginals

private theorem tendsto_zero_of_two_step {e : ℕ → ℝ} {r : ℝ} (hr : |r| < 1)
    (step : ∀ n, e (n + 2) = r * e n) : Tendsto e atTop (𝓝 0) := by
  have geom (j n : ℕ) : e (2 * n + j) = e j * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + j = (2 * n + j) + 2 by omega, step, ih, pow_succ]
      ring
  have conv (j : ℕ) : Tendsto (fun n : ℕ => e (2 * n + j)) atTop (𝓝 0) := by
    simpa only [geom, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul (e j)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N₀, h₀⟩ := Metric.tendsto_atTop.mp (conv 0) ε hε
  obtain ⟨N₁, h₁⟩ := Metric.tendsto_atTop.mp (conv 1) ε hε
  refine ⟨2 * max N₀ N₁, fun n hn => ?_⟩
  have hN₀ : N₀ ≤ n / 2 := by have := le_max_left N₀ N₁; omega
  have hN₁ : N₁ ≤ n / 2 := by have := le_max_right N₀ N₁; omega
  by_cases h : n % 2 = 0
  · have he : 2 * (n / 2) + 0 = n := by omega
    simpa only [he] using h₀ (n / 2) hN₀
  · have ho : 2 * (n / 2) + 1 = n := by omega
    simpa only [ho] using h₁ (n / 2) hN₁

/-- If `|r * s| < 1`, `x (t + 1) = a + r * y t` and `y (t + 1) = b + s * x t` for all `t`, then
`x t` tends to `(a + r * b) / (1 - r * s)` as `t → ∞`. -/
private theorem tendsto_of_coupled_affine_step {x y : ℕ → ℝ} {a b r s : ℝ} (hrs : |r * s| < 1)
    (step : ∀ t, x (t + 1) = a + r * y t ∧ y (t + 1) = b + s * x t) :
    Tendsto x atTop (𝓝 ((a + r * b) / (1 - r * s))) := by
  set C := (a + r * b) / (1 - r * s)
  have hC : C * (1 - r * s) = a + r * b := div_mul_cancel₀ _ (sub_pos.mpr (abs_lt.mp hrs).2).ne'
  have he := tendsto_zero_of_two_step (e := fun t => x t - C) hrs fun t => by
    rw [(step (t + 1)).1, (step t).2]
    linear_combination -hC
  simpa only [sub_add_cancel, zero_add] using he.add_const C

/-- **Cooperation rate between reactive strategies.** For each player `i`, let `pᵢ, qᵢ ∈ [0, 1]`
be their probabilities of cooperation after the co-player cooperated or defected, respectively.
Put `ρᵢ = pᵢ - qᵢ` and assume `|ρ₁ρ₂| < 1`. The players move simultaneously, independently
conditional on the preceding outcome. From any initial law `v₀` on `CC, CD, DC, DD` (including
point masses), the outcome law at step `t` is the row vector `v₀ ᵥ* M^t`. Player 1's and player 2's
cooperation probabilities converge to `C₁ = (q₁ + ρ₁ q₂)/(1 - ρ₁ρ₂)` and
`C₂ = (q₂ + ρ₂ q₁)/(1 - ρ₁ρ₂)`, respectively. For any real cost `c` and benefit `b`,
player 1's expected stage payoff, with values `b-c, -c, b, 0` in outcome order, converges to
`b C₂ - c C₁`. For identical strategies `(p, q)`, both limits are `q/(1 - (p - q))` under the
same contraction hypothesis.

Tkadlec, Hilbe, and Nowak (2023), SI Appendix, Note 2, Lemma 1, assume $0 < c < b$; the
statement for arbitrary real $b, c$ is proved here. -/
theorem tendsto_reactive_cooperation_and_payoff_of_abs_mul_lt_one
    (p₁ q₁ p₂ q₂ : Set.Icc (0 : ℝ) 1)
    {b c : ℝ} (h : |(p₁.val - q₁.val) * (p₂.val - q₂.val)| < 1) :
    let ρ₁ := p₁.val - q₁.val
    let ρ₂ := p₂.val - q₂.val
    let M := markovMatrix ![p₁.val, q₁.val, p₁.val, q₁.val] ![p₂.val, q₂.val, p₂.val, q₂.val]
    let C₁ := (q₁.val + ρ₁ * q₂.val) / (1 - ρ₁ * ρ₂)
    let C₂ := (q₂.val + ρ₂ * q₁.val) / (1 - ρ₁ * ρ₂)
    (∀ v₀ : Convexity.StdSimplex ℝ (Fin 4),
      let v (t : ℕ) := v₀.weights ᵥ* M ^ t
      Tendsto (fun t => v t 0 + v t 1) atTop (𝓝 C₁) ∧
      Tendsto (fun t => v t 0 + v t 2) atTop (𝓝 C₂) ∧
      Tendsto (fun t => v t ⬝ᵥ ![b - c, -c, b, 0]) atTop (𝓝 (b * C₂ - c * C₁))) ∧
    (p₁ = p₂ ∧ q₁ = q₂ → C₁ = q₁.val / (1 - ρ₁) ∧ C₂ = q₁.val / (1 - ρ₁)) := by
  intro ρ₁ ρ₂ M C₁ C₂
  have hden : 1 - ρ₁ * ρ₂ ≠ 0 := (sub_pos.mpr (abs_lt.mp h).2).ne'
  constructor
  · intro v₀ v
    let P : Fin 4 → ℝ := ![p₁.val, q₁.val, p₁.val, q₁.val]
    let Q : Fin 4 → ℝ := ![p₂.val, q₂.val, p₂.val, q₂.val]
    have hM : M ∈ rowStochastic ℝ (Fin 4) := by
      change markovMatrix P Q ∈ _
      apply markovMatrix_mem_rowStochastic_of_mem_Icc
      · intro i
        fin_cases i <;> first | exact p₁.property | exact q₁.property
      · intro i
        fin_cases i <;> first | exact p₂.property | exact q₂.property
    let x₁ (t : ℕ) := v t 0 + v t 1
    let x₂ (t : ℕ) := v t 0 + v t 2
    have step (t : ℕ) :
        x₁ (t + 1) = q₁.val + ρ₁ * x₂ t ∧ x₂ (t + 1) = q₂.val + ρ₂ * x₁ t := by
      have hsucc : v (t + 1) = v t ᵥ* M := by simp only [v, pow_succ, vecMul_vecMul]
      have hmass : (v t) ⬝ᵥ 1 = 1 :=
        vecMul_dotProduct_one_eq_one_rowStochastic (pow_mem hM t) (by
          rw [dotProduct_one]
          exact v₀.total_of_fintype)
      have hsum : v t 0 + v t 1 + v t 2 + v t 3 = 1 := by
        simpa only [dotProduct_one, Fin.sum_univ_four] using hmass
      obtain ⟨hm₁, hm₂⟩ := vecMul_markovMatrix_marginals P Q (v t)
      change (v t ᵥ* M) 0 + (v t ᵥ* M) 1 = _ at hm₁
      change (v t ᵥ* M) 0 + (v t ᵥ* M) 2 = _ at hm₂
      dsimp only [x₁, x₂, ρ₁, ρ₂]
      rw [hsucc, hm₁, hm₂]
      simp [dotProduct, Fin.sum_univ_four, P, Q]
      constructor
      · linear_combination q₁.val * hsum
      · linear_combination q₂.val * hsum
    have conv₁ : Tendsto x₁ atTop (𝓝 C₁) := tendsto_of_coupled_affine_step h step
    have conv₂ : Tendsto x₂ atTop (𝓝 C₂) := by
      have h' : |ρ₂ * ρ₁| < 1 := by rwa [mul_comm ρ₂ ρ₁]
      simpa only [mul_comm ρ₂ ρ₁] using tendsto_of_coupled_affine_step h' fun t => (step t).symm
    refine ⟨conv₁, conv₂, ?_⟩
    have payoff (t : ℕ) : v t ⬝ᵥ ![b - c, -c, b, 0] = b * x₂ t - c * x₁ t := by
      simp [dotProduct, Fin.sum_univ_four, x₁, x₂]
      ring
    simpa only [payoff] using (conv₂.const_mul b).sub (conv₁.const_mul c)
  · rintro ⟨rfl, rfl⟩
    have hr : 1 - ρ₁ ≠ 0 := by
      intro he
      have he' : ρ₁ = 1 := by linear_combination -he
      apply hden
      change 1 - ρ₁ * ρ₁ = 0
      rw [he', mul_one, sub_self]
    have hself : (q₁.val + ρ₁ * q₁.val) / (1 - ρ₁ * ρ₁) = q₁.val / (1 - ρ₁) := by
      apply (div_eq_div_iff hden hr).mpr
      ring
    exact ⟨hself, hself⟩

end Domains.Biology.Ecology.ReactiveDonationGame
