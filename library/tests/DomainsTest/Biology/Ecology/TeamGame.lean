/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TeamGame.ConstrainedAdaptiveDynamics
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the constrained adaptive dynamics of the team game

* In the continuous game of two teams, the profile of the constants `1` and `2` is a Nash
  equilibrium, and the admissible strategy `2 - x` is played in no equilibrium.
* The constants are stationary in `L¹` and in `L^∞`, the endpoints of the range of `p`.
* No `λ ≠ 0` is an eigenvalue: `A f = 2 f` forces `f = 0`.
* From an initial value with `w(f₀) > 0` the solution keeps `w` constant.
* With `∫₀¹ f = 0`, the mean competitive ability is read as `0`.
* The payoff is zero-sum: `E[1, x] = -E[x, 1]`, and `E[f, f] = 0`.
* Through the bridge to main's normalized game of Menden-Deuer et al., the constant `1` is an
  equilibrium strategy of main's continuous game of two species.
* The page theorem applies for `p = 2`, where the `L²` norm is conserved.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DomainsTest.Biology.Ecology.TeamGame

open Domains.Biology.Ecology.TeamGame

/-! ### Nash equilibria -/

-- Two teams playing the constants `1` and `2`.
private noncomputable def constantProfile : Fin 2 → {f : ℝ → ℝ // IsContinuousStrategy f} :=
  ![⟨fun _ => 1, isContinuousStrategy_const one_pos⟩,
    ⟨fun _ => 2, isContinuousStrategy_const two_pos⟩]

example : (teamGame IsContinuousStrategy (isContinuousStrategy_const one_pos) (Fin 2)).IsNash
    constantProfile := by
  rw [isNash_continuous_iff]
  intro i
  fin_cases i
  · exact ⟨1, one_pos, fun _ _ => rfl⟩
  · exact ⟨2, two_pos, fun _ _ => rfl⟩

-- `2 - x` is an admissible continuous strategy: `MCA = (2/3) / (3/2) = 4/9 ≤ 1/2`.
private theorem isContinuousStrategy_two_sub : IsContinuousStrategy fun x => 2 - x := by
  have hi : ∫ x in (0 : ℝ)..1, (2 - x) = 3 / 2 := by
    have h1 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id'.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub intervalIntegrable_const h1, integral_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  refine ⟨by fun_prop, fun x hx => by linarith [hx.2], by rw [hi]; norm_num, ?_⟩
  have hx : ∫ x in (0 : ℝ)..1, x * (2 - x) = 2 / 3 := by
    have : (fun x : ℝ => x * (2 - x)) = fun x => 2 * x - x ^ 2 := by funext x; ring
    have h1 : IntervalIntegrable (fun x : ℝ => 2 * x) volume 0 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
      (continuous_pow 2).intervalIntegrable _ _
    rw [this, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  rw [meanAbility, hx, hi]
  norm_num

-- The non-constant admissible strategy `2 - x` is played in no Nash equilibrium.
example (σ : Fin 2 → {f : ℝ → ℝ // IsContinuousStrategy f})
    (hσ : (teamGame IsContinuousStrategy (isContinuousStrategy_const one_pos) (Fin 2)).IsNash σ) :
    (σ 0 : ℝ → ℝ) ≠ fun x => 2 - x := by
  intro h
  obtain ⟨c, -, hc⟩ := (isNash_continuous_iff σ).1 hσ 0
  have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
  rw [h] at h0 h1
  norm_num at h0 h1
  linarith

/-! ### Stationary points and eigenvalues at the endpoints `p = 1` and `p = ∞` -/

example : adaptiveOperator (Lp.const 1 unitMeasure (3 : ℝ)) = 0 := adaptiveOperator_const 3

example : adaptiveOperator (Lp.const ∞ unitMeasure (3 : ℝ)) = 0 := adaptiveOperator_const 3

-- `2` is not an eigenvalue.
example (f : Lp ℝ ∞ unitMeasure) (h : adaptiveOperator f = (2 : ℝ) • f) : f = 0 := by
  by_contra hf
  have := (eq_const_of_adaptiveOperator_eq hf h).1
  norm_num at this

/-! ### The payoff -/

-- The payoff is zero-sum and symmetric.
example : payoff (fun _ => 1) (fun x => x) = -payoff (fun x => x) (fun _ => 1) :=
  payoff_swap (continuous_id.intervalIntegrable _ _) intervalIntegrable_const

-- A team against itself gets `0`.
example (f : ℝ → ℝ) (hf : IntervalIntegrable f MeasureTheory.volume 0 1) : payoff f f = 0 := by
  have := payoff_swap hf hf
  linarith

-- The payoff is additive in the second team.
example (f g : ℝ → ℝ) (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 1) :
    payoff f (fun x => g x + 1) = payoff f g + payoff f (fun _ => 1) :=
  payoff_add_right hf hg intervalIntegrable_const

/-! ### Main's normalized game of Menden-Deuer et al. -/

open Domains.Biology.Dynamics.CompetitiveAbility in
-- The constant `1` is an equilibrium strategy of main's continuous game of two species, as it is
-- of the continuous team game.
example : Continuous.IsEquilibriumStrategy 2 1 :=
  (isEquilibriumStrategy_extend_iff le_rfl 1).1
    ⟨fun _ => ⟨fun _ => 1, isContinuousStrategy_const one_pos⟩,
      (isNash_continuous_iff _).2 fun _ => ⟨1, one_pos, fun _ _ => rfl⟩, 0, rfl⟩

/-! ### Solutions -/

-- Above the constraint surface, the solution keeps `w` constant.
example (f₀ : Lp ℝ 1 unitMeasure) (hw : 0 < mcaFunctional f₀) (t : ℝ) :
    mcaFunctional (adaptiveSolution f₀ t) = mcaFunctional f₀ := by
  simp only [adaptiveSolution, hw.le, ↓reduceIte, mcaFunctional_linearFlow_projectedGradient]

-- With `∫₀¹ f = 0`, the mean competitive ability is read as `0`.
example : meanAbility (fun x => x - 1 / 2) = 0 := by
  have : ∫ x in (0 : ℝ)..1, (x - 1 / 2) = 0 := by
    have h1 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id'.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 intervalIntegrable_const, integral_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [meanAbility, this, div_zero]

-- For `p = 2`, a solution on the surface `MCA = 1/2` keeps its `L²` norm.
example (f₀ : Lp ℝ 2 unitMeasure) (h0 : (∫ x in (0 : ℝ)..1, f₀ x) ≠ 0)
    (hm : meanAbility f₀ = 1 / 2) :
    ∃ α : ℝ → Lp ℝ 2 unitMeasure, IsAdaptiveSolution f₀ α ∧
      ∀ t, 0 ≤ t → eLpNorm (α t) 2 unitMeasure = eLpNorm f₀ 2 unitMeasure := by
  obtain ⟨-, -, -, -, -, -, h⟩ := constrainedAdaptiveDynamics (p := 2) (Fin 2)
  obtain ⟨α, hα, hmca, -, -⟩ := h f₀
  exact ⟨α, hα, fun t ht => (hmca h0 hm t ht).2 le_rfl⟩

end DomainsTest.Biology.Ecology.TeamGame
