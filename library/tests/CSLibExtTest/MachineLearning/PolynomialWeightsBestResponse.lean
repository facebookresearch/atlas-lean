/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PolynomialWeightsBestResponse
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Tests for multiplicative weights against best responses

* Matching pennies, where the row player pays $1$ when the two choices are equal and $0$ otherwise:
  every value of the game is $1/2$.
* With $\varepsilon = 1/4$ and $T = 45 \ge 64 \log 2$ rounds against best responses, which exist
  by `exists_bestResponses`: the average strategy concedes at most $3/4$, the empirical law of
  the best responses secures at least $1/4$, and the average payoff lies between $1/2$ and $3/4$.

The run is given by `exists_bestResponses` and the value by `exists_value`, so every hypothesis
of the theorems is proved; no hypothesis is assumed.
-/

namespace CSLibExtTest.MachineLearning.PolynomialWeightsBestResponse

open Finset Convexity Cslib.MachineLearning.PolynomialWeights

-- Matching pennies: the row player pays `1` when the two choices are equal.
private def M : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

private theorem M_mem (i j : Fin 2) : M i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold M
  split_ifs <;> norm_num

-- Against the uniform strategy every row and every column has the expected entry `1/2`.
private theorem sum_half (i : Fin 2) : ∑ j, (1 / 2 : ℝ) * M i j = 1 / 2 := by
  fin_cases i <;> simp [M]

private theorem sum_half' (j : Fin 2) : ∑ i, (1 / 2 : ℝ) * M i j = 1 / 2 := by
  fin_cases j <;> simp [M]

-- The uniform mixed strategy on two actions.
private noncomputable def u : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by simp)

private theorem u_weights : ⇑u.weights = fun _ => 1 / 2 :=
  funext (StdSimplex.ofWeights_weights _ _ _)

-- Every value of matching pennies is `1/2`.
private theorem value_eq {v : ℝ} (hv : ∀ (p : StdSimplex ℝ (Fin 2)) (q : StdSimplex ℝ (Fin 2)),
    rowValue M q.weights ≤ v ∧ v ≤ colValue M p.weights) : v = 1 / 2 := by
  have h1 := (hv u u).1
  have h2 := (hv u u).2
  rw [u_weights] at h1 h2
  simp only [rowValue, colValue, sum_half, sum_half', inf'_const, sup'_const] at h1 h2
  linarith

-- Matching pennies has a value, and it is `1/2`.
example : ∃ v : ℝ, v = 1 / 2 ∧ ∀ (p : StdSimplex ℝ (Fin 2)) (q : StdSimplex ℝ (Fin 2)),
    rowValue M q.weights ≤ v ∧ v ≤ colValue M p.weights := by
  obtain ⟨v, hv⟩ := exists_value M
  exact ⟨v, value_eq hv, hv⟩

-- With `ε = 1/4` and `T = 45` rounds against best responses: the average strategy concedes at
-- most `3/4`, the empirical law of the best responses secures at least `1/4`, and the average
-- payoff lies between `1/2` and `3/4`.
example : ∃ col : ℕ → Fin 2,
    colValue M (fun i => (∑ t ∈ range 45,
      polynomialWeights (1 / 4 / 2) (fun s i => M i (col s)) t i) / (45 : ℕ)) ≤ 3 / 4 ∧
    1 / 4 ≤ rowValue M (fun j => (#{t ∈ range 45 | col t = j} : ℝ) / (45 : ℕ)) ∧
    1 / 2 ≤ (∑ t ∈ range 45, ∑ i,
      polynomialWeights (1 / 4 / 2) (fun s i => M i (col s)) t i * M i (col t)) / (45 : ℕ) ∧
    (∑ t ∈ range 45, ∑ i,
      polynomialWeights (1 / 4 / 2) (fun s i => M i (col s)) t i * M i (col t)) / (45 : ℕ) ≤
      3 / 4 := by
  obtain ⟨col, hcol⟩ := exists_bestResponses M (1 / 4 / 2)
  obtain ⟨v, hv⟩ := exists_value M
  have hv2 := value_eq hv
  have hT : 4 * Real.log (Fintype.card (Fin 2)) / (1 / 4 : ℝ) ^ 2 ≤ ((45 : ℕ) : ℝ) := by
    have := Real.log_two_lt_d9
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := bestResponse_gap M M_mem (ε := 1 / 4) (by norm_num) (by norm_num)
    (T := 45) (by norm_num) hT _ col (fun t _ => rfl) (fun t _ j => hcol t j) hv
  rw [hv2] at h1 h2 h3 h4
  exact ⟨col, by linarith, by linarith, h3, by linarith⟩

end CSLibExtTest.MachineLearning.PolynomialWeightsBestResponse
