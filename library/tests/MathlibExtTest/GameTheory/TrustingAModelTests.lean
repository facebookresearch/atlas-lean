/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.TrustingAModel
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for trusting a model of the opponent

* One row: the only strategy is best for every confidence.
* The model is a minimax column strategy: nothing is gained against it, and every maximin
  strategy is best for every confidence in `[0, 1]`.
* Rock–paper–scissors with the model `(1/2, 1/4, 1/4)` at the confidences `1/2`, `3/4` and `1`.
-/

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal (IsMaximinStrategy IsMinimaxStrategy)
open MathlibExt.GameTheory.ZeroSumLP (matrixGameValue rockPaperScissors)
open MathlibExt.GameTheory.TrustingAModel

namespace MathlibExtTest.GameTheory.TrustingAModel

/-! ### One row -/

-- With one row every strategy is the same, so it is best for every confidence.
example {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℝ) (y₀ : StdSimplex ℝ (Fin n)) (c : ℝ)
    (x x' : StdSimplex ℝ (Fin 1)) : trustObjective A y₀ c x' ≤ trustObjective A y₀ c x := by
  have : x' = x := by
    rw [← StdSimplex.weights_inj]
    exact Finsupp.ext fun i ↦ by
      rw [StdSimplex.weights_apply_eq_one x' i, StdSimplex.weights_apply_eq_one x i]
  rw [this]

/-! ### The model is a minimax column strategy -/

-- Against a minimax column strategy no row strategy gets more than the value, and every maximin
-- strategy is best for every confidence in `[0, 1]`.
example {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (y₀ : StdSimplex ℝ (Fin n)) (hy₀ : IsMinimaxStrategy A y₀) (xs : StdSimplex ℝ (Fin m))
    (hxs : IsMaximinStrategy A xs) :
    (∀ x, modelPayoff A y₀ x ≤ matrixGameValue A) ∧
      ∀ c, 0 ≤ c → c ≤ 1 → ∀ x, trustObjective A y₀ c x ≤ trustObjective A y₀ c xs := by
  rw [MathlibExt.GameTheory.ZeroSumLP.isMinimaxStrategy_iff hm hn] at hy₀
  have he : ∀ x : StdSimplex ℝ (Fin m), modelPayoff A y₀ x ≤ matrixGameValue A := by
    intro x
    rw [modelPayoff, dotProduct]
    calc ∑ i, x.weights i * (A *ᵥ y₀.weights) i ≤ ∑ i, x.weights i * matrixGameValue A :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy₀ i) (x.weights_nonneg i)
      _ = matrixGameValue A := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
  -- The guarantee is at most the payoff against the model.
  have hge : ∀ x : StdSimplex ℝ (Fin m), guarantee A x ≤ modelPayoff A y₀ x := fun x ↦
    ciInf_le (MathlibExt.GameTheory.ZeroSumOptimal.bddBelow_payoff_left A x) y₀
  have hv : guarantee A xs = matrixGameValue A := hxs
  refine ⟨he, fun c hc0 hc1 x ↦ ?_⟩
  simp only [trustObjective]
  have h1 := mul_le_mul_of_nonneg_left ((hge x).trans (he x)) (by linarith : (0 : ℝ) ≤ 1 - c)
  have h2 := mul_le_mul_of_nonneg_left (he x) hc0
  have h3 := mul_le_mul_of_nonneg_left (hv ▸ hge xs) hc0
  rw [hv]
  linarith

/-! ### Rock–paper–scissors -/

private noncomputable def law (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![a, b, c] (fun i ↦ by fin_cases i <;> simpa)
    (by simpa [Fin.sum_univ_three] using h)

private theorem law_weights (a b c : ℝ) (ha hb hc h) :
    ⇑(law a b c ha hb hc h).weights = ![a, b, c] :=
  funext fun i ↦ StdSimplex.ofWeights_weights _ _ _ i

-- The model plays rock too often.
private noncomputable def y₀ : StdSimplex ℝ (Fin 3) :=
  law (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private noncomputable def u : StdSimplex ℝ (Fin 3) :=
  law (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private noncomputable def x₂ : StdSimplex ℝ (Fin 3) :=
  law (1 / 3) (2 / 3) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
private noncomputable def paper : StdSimplex ℝ (Fin 3) :=
  law 0 1 0 le_rfl (by norm_num) le_rfl (by norm_num)

-- At confidence `1/2` the uniform strategy is best, at `3/4` the strategy `(1/3, 2/3, 0)`, and
-- at `1` paper; the uniform strategy is not best at `3/4`.
example :
    (∀ x, trustObjective rockPaperScissors y₀ (1 / 2) x ≤
      trustObjective rockPaperScissors y₀ (1 / 2) u) ∧
    (∀ x, trustObjective rockPaperScissors y₀ (3 / 4) x ≤
      trustObjective rockPaperScissors y₀ (3 / 4) x₂) ∧
    (∀ x, trustObjective rockPaperScissors y₀ 1 x ≤ trustObjective rockPaperScissors y₀ 1 paper) ∧
    ¬ ∀ x, trustObjective rockPaperScissors y₀ (3 / 4) x ≤
      trustObjective rockPaperScissors y₀ (3 / 4) u := by
  obtain ⟨-, -, -, -, -, -, h⟩ := rockPaperScissors_trust y₀ u x₂ paper (law_weights ..)
    (law_weights ..) (law_weights ..) (law_weights ..)
  refine ⟨(h (1 / 2) (by norm_num) (by norm_num)).1.2 (by norm_num),
    (h (3 / 4) (by norm_num) (by norm_num)).2.1.2 (by norm_num),
    (h 1 (by norm_num) le_rfl).2.2.2 (by norm_num), fun hu ↦ ?_⟩
  have := ((h (3 / 4) (by norm_num) (by norm_num)).1.1 hu)
  norm_num at this

end MathlibExtTest.GameTheory.TrustingAModel
