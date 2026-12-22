/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PairwiseComparisonRanking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the pairwise comparison process and the abundance ranking

* Step weights in a population of `3`: `T⁺(1) = (1/3)(2/3) f(β Δ 1)`, and both weights vanish at
  the endpoints.
* The fixation formula with the imitation function `g(x) = (1 + x / (1 + |x|)) / 2`, `N = 3`,
  `β = 1` and constant advantage `1`: `g(-1) / g(1) = 1/3`, so `ρ₁₂ = 1 / (1 + 1/3 + 1/9) = 9/13`;
  the other type has `ρ₂₁ = 1 / (1 + 3 + 9) = 1/13`, and `ρ₁₂ / ρ₂₁ = 9 = (g(1) / g(-1))²`, the
  ratio formula.
* The Fermi identity `f(x) / f(-x) = e^x` at `x = 1`; the weak-selection derivative `∑ Δπ / 2`
  of the difference of the two abundances, for `Δπ = 2` in a population of `3`; and the Fermi
  ranking of a pairwise prisoner's dilemma in a population of `3`, `∑_j Δπ(j) = -13/2 < 0`:
  defectors are the more abundant at every `β > 0`.
* Groups of two players play the pairwise game (`groupAdvantage_two`): on a `2 × 2` game in a
  population of `3`, both payoff differences are `-3/2` at `j = 1`, and they agree at `j = 2`.
* Neutral selection: at `β = 0` the fixation formula is `1 / N`, and the uniform distribution is
  stationary for the embedded chain of a `3 × 3` game.
* The softsign example at `β = 1`: `ρ₁₂ / ρ₂₁ = 7/9`, so strategy 2 is the more abundant.
* The hypotheses of every theorem can be met: the Fermi function is positive, at most `1`,
  strictly increasing, with a positive derivative, twice continuously differentiable and with the
  limits `0` and `1`; the softsign function is continuously differentiable with a positive
  derivative; each theorem is applied with `N = 3` or `N = 4` and `μ = 1/2`.
-/

namespace DomainsTest.Biology.Ecology.PairwiseComparisonRanking

open Finset Matrix Filter Topology ProbabilityTheory
open Domains.Biology.Ecology.PairwiseComparisonRanking

-- The imitation function of `rank_change_softsign`.
private noncomputable def gEx (x : ℝ) : ℝ := (1 + x / (1 + |x|)) / 2

private theorem gEx_one : gEx 1 = 3 / 4 := by norm_num [gEx]

private theorem gEx_neg_one : gEx (-1) = 1 / 4 := by norm_num [gEx]

private theorem gEx_pos (x : ℝ) : 0 < gEx x := by
  unfold gEx
  have h : -1 < x / (1 + |x|) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [neg_abs_le x]
  linarith

/-! ### Step weights -/

example (f : ℝ → ℝ) (β : ℝ) (Δ : ℕ → ℝ) : upStep f β 3 Δ 1 = 2 / 9 * f (β * Δ 1) := by
  norm_num [upStep]

example (f : ℝ → ℝ) (β : ℝ) (Δ : ℕ → ℝ) : downStep f β 3 Δ 2 = 2 / 9 * f (-(β * Δ 2)) := by
  norm_num [downStep]

example (f : ℝ → ℝ) (β : ℝ) (Δ : ℕ → ℝ) : upStep f β 3 Δ 0 = 0 ∧ downStep f β 3 Δ 3 = 0 :=
  ⟨upStep_zero, downStep_self⟩

/-! ### Fixation formulas and the ratio formula -/

-- With advantage `1`, the mutant's ratio products are `(1/3)^k`.
example : fixation gEx 1 3 (fun _ => 1) = 9 / 13 := by
  rw [fixation_eq]
  simp only [sum_range_succ, prod_range_succ, range_zero, sum_empty, prod_empty, mul_one,
    gEx_one, gEx_neg_one]
  norm_num

-- The other type's advantage is `-1`, and its ratio products are `3^k`.
example : fixation gEx 1 3 (fun k => -(fun _ => (1 : ℝ)) (3 - k)) = 1 / 13 := by
  rw [fixation_eq]
  simp only [sum_range_succ, prod_range_succ, range_zero, sum_empty, prod_empty, mul_one,
    mul_neg, neg_neg, gEx_one, gEx_neg_one]
  norm_num

-- The ratio formula of `fermi_rank_invariance` gives `ρ₁₂ / ρ₂₁ = (g(1) / g(-1))² = 9`.
example : fixation gEx 1 3 (fun _ => 1) / fixation gEx 1 3 (fun k => -(fun _ => (1 : ℝ)) (3 - k)) =
    9 := by
  rw [((fermi_rank_invariance (N := 3) (by norm_num) (fun _ => 1) (μ := 1 / 2) (by norm_num)
    (by norm_num)).1 gEx gEx_pos 1).1]
  simp only [show Ico 1 3 = {1, 2} by decide, prod_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by
    decide), prod_singleton, mul_one, gEx_one, gEx_neg_one]
  norm_num

/-! ### The Fermi rule -/

example : Real.sigmoid 1 / Real.sigmoid (-1) = Real.exp 1 :=
  (fermi_rank_invariance (N := 3) (by norm_num) (fun _ => 0) (μ := 1 / 2) (by norm_num)
    (by norm_num)).2.1 1

-- The difference of the two abundances under the Fermi rule has derivative `∑ Δπ / 2` at `β = 0`.
example : HasDerivAt (fun β : ℝ => Real.sigmoid (β * ∑ j ∈ Ico 1 3, (fun _ => (2 : ℝ)) j) -
    Real.sigmoid (-(β * ∑ j ∈ Ico 1 3, (fun _ => (2 : ℝ)) j))) 2 0 := by
  have h := (fermi_rank_invariance (N := 3) (by norm_num) (fun _ => (2 : ℝ)) (μ := 1 / 2)
    (by norm_num) (by norm_num)).2.2.1
  convert h using 1
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
  norm_num

-- A pairwise prisoner's dilemma: cooperators get `0` against a defector and `3` against a
-- cooperator, defectors `1` against a defector and `5` against a cooperator.
example : groupAdvantage 3 2 ![0, 3] ![1, 5] 1 = -3 ∧
    groupAdvantage 3 2 ![0, 3] ![1, 5] 2 = -7 / 2 := by
  constructor <;>
  · simp [groupAdvantage, hypergeometricReal, Fin.sum_univ_two, Nat.choose]
    norm_num

example : ∑ j ∈ Ico 1 3, groupAdvantage 3 2 ![0, 3] ![1, 5] j = -13 / 2 := by
  simp only [show Ico 1 3 = {1, 2} by decide, sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by
    decide), sum_singleton]
  simp [groupAdvantage, hypergeometricReal, Fin.sum_univ_two, Nat.choose]
  norm_num

-- Under the Fermi rule, defectors are the more abundant at every positive selection intensity.
example (β : ℝ) (hβ : 0 < β) (x : Fin 2 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1)
    (hx : x ᵥ* embeddedChain (1 / 2)
      (twoStrategyFixation Real.sigmoid β 3 (groupAdvantage 3 2 ![0, 3] ![1, 5])) = x) :
    x 0 < x 1 := by
  have hsum : ∑ j ∈ Ico 1 3, groupAdvantage 3 2 ![0, 3] ![1, 5] j = -13 / 2 := by
    simp only [show Ico 1 3 = {1, 2} by decide, sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by
      decide), sum_singleton]
    simp [groupAdvantage, hypergeometricReal, Fin.sum_univ_two, Nat.choose]
    norm_num
  have h := ((fermi_rank_invariance (N := 3) (by norm_num) (groupAdvantage 3 2 ![0, 3] ![1, 5])
    (μ := 1 / 2) (by norm_num) (by norm_num)).2.2.2 β).2 x hx0 hx1 hx
  rw [h.2.2 hβ |>.2.2, hsum]
  norm_num

/-! ### Groups of two players play the pairwise game -/

-- Computed directly from the definitions, both payoff differences are `-3/2` at `j = 1`.
example : groupAdvantage 3 2 ![2, 1] ![4, 3] 1 = -3 / 2 := by
  simp [groupAdvantage, hypergeometricReal, Fin.sum_univ_two, Nat.choose]
  norm_num

example : matrixAdvantage !![1, 2; 3, 4] 3 0 1 1 = -3 / 2 := by
  simp [matrixAdvantage, Domains.Biology.Ecology.MoranGameGraphShapes.fitA,
    Domains.Biology.Ecology.MoranGameGraphShapes.fitB]
  norm_num

-- `groupAdvantage_two` gives the agreement at `j = 1` and `j = 2`.
example : groupAdvantage 3 2 ![2, 1] ![4, 3] 1 = matrixAdvantage !![1, 2; 3, 4] 3 0 1 1 := by
  rw [groupAdvantage_two (by norm_num) (by norm_num)]
  simp

example : groupAdvantage 3 2 ![2, 1] ![4, 3] 2 = matrixAdvantage !![1, 2; 3, 4] 3 0 1 2 := by
  rw [groupAdvantage_two (by norm_num) (by norm_num)]
  simp

/-! ### Neutral selection -/

example (Δ : ℕ → ℝ) : fixation Real.sigmoid 0 3 Δ = 1 / 3 := by
  rw [fixation_zero (Real.sigmoid_pos 0).ne']
  norm_num

-- At `β = 0` the uniform distribution is stationary for the embedded chain of any `3 × 3` game.
example (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (fun _ => ((Fintype.card (Fin 3) : ℝ))⁻¹) ᵥ*
        embeddedChain (1 / 2) (fun i j => fixation Real.sigmoid 0 3 (matrixAdvantage A 3 i j)) =
      fun _ => ((Fintype.card (Fin 3) : ℝ))⁻¹ :=
  uniform_vecMul_embeddedChain (c := 1 / 3) fun i j _ => by
    rw [fixation_zero (Real.sigmoid_pos 0).ne']
    norm_num

/-! ### The softsign example -/

-- At `β = 1`, `ρ₁₂ / ρ₂₁ = (1 + 6) / (1 + 2)² = 7/9 < 1`.
example : fixation gEx 1 4 (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0]) /
    fixation gEx 1 4 (fun k => -groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] (4 - k)) = 7 / 9 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    rank_change_softsign gEx rfl (μ := 1 / 2) (by norm_num) (by norm_num)
  rw [(h 1 one_pos).1]
  norm_num

example (β : ℝ) (hβ : 0 < β) (hβ2 : β < 1 / 2) :
    0 < Real.log (fixation gEx β 4 (groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0]) /
      fixation gEx β 4 (fun k => -groupAdvantage 4 3 ![-1, -1, 11] ![0, 0, 0] (4 - k))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    rank_change_softsign gEx rfl (μ := 1 / 2) (by norm_num) (by norm_num)
  exact (h β hβ).2.1 hβ2

/-! ### The hypotheses can be met -/

example : (∀ x, 0 < Real.sigmoid x) ∧ (∀ x, Real.sigmoid x ≤ 1) ∧ StrictMono Real.sigmoid ∧
    (∀ x, 0 < deriv Real.sigmoid x) ∧ ContDiff ℝ 2 Real.sigmoid ∧
    Tendsto Real.sigmoid atBot (𝓝 0) ∧ Tendsto Real.sigmoid atTop (𝓝 1) :=
  ⟨Real.sigmoid_pos, Real.sigmoid_le_one, Real.sigmoid_strictMono, fun x => by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos x) (sub_pos.2 (Real.sigmoid_lt_one x)),
    contDiff_sigmoid.of_le le_top, Real.tendsto_sigmoid_atBot, Real.tendsto_sigmoid_atTop⟩

example (β : ℝ) (Δ : ℕ → ℝ) :
    Tendsto (fun n => (Matrix.of (MathlibExt.Probability.BirthDeathChain.prob
      (upStep Real.sigmoid β 3 Δ) (downStep Real.sigmoid β 3 Δ) 3) ^ n) 1 (Fin.last 3)) atTop
      (𝓝 (fixation Real.sigmoid β 3 Δ)) :=
  (tendsto_fixation Real.sigmoid_pos Real.sigmoid_le_one (N := 3) (by norm_num) β Δ).2.2.2

example (β : ℝ) (Δπ : ℕ → ℝ) : ∃! x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
    x ᵥ* embeddedChain (1 / 2) (twoStrategyFixation Real.sigmoid β 3 Δπ) = x :=
  (((fermi_rank_invariance (N := 3) (by norm_num) Δπ (μ := 1 / 2) (by norm_num)
    (by norm_num)).1 Real.sigmoid Real.sigmoid_pos β).2.2.1)

example : ∃! x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
    x ᵥ* embeddedChain (1 / 2) (fun i j : Fin 3 => if i = j then 0 else (1 : ℝ) / 3) = x :=
  (existsUnique_stationary_embeddedChain (by norm_num) (by norm_num) fun i j hij => by
    simp only [hij, ite_false]
    norm_num).2

example (A : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) : ∃! x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧
    ∑ i, x i = 1 ∧
      x ᵥ* embeddedChain (1 / 2) (fun i j => fixation Real.sigmoid β 3 (matrixAdvantage A 3 i j)) =
        x :=
  existsUnique_stationary_matrix_game Real.sigmoid_strictMono Real.tendsto_sigmoid_atBot
    (by norm_num) (by norm_num) (by norm_num) A β

example : StrictMono gEx ∧ (∀ x, 0 < gEx x ∧ gEx x < 1) ∧ (∀ x, 0 < deriv gEx x) ∧
    ContDiff ℝ 1 gEx := by
  obtain ⟨h1, h2, -, -, -, h6, h7, -⟩ :=
    rank_change_softsign gEx rfl (μ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h6, h7⟩

end DomainsTest.Biology.Ecology.PairwiseComparisonRanking
