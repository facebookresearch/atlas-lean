/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PatienceThresholds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# When patience pays: exact discount thresholds: tests

The examples check the statements of `CSLibExt.Algorithms.Lean.MDP.PatienceThresholds` on
numbers.

* A wait of one step is optimal exactly when $\gamma \ge 1/2$.
* A wait of two steps is optimal exactly when $\gamma \ge (\sqrt5 - 1)/2$.
* With the thresholds $1/4$, $1/2$ and $3/4$: both paths are optimal at $\gamma = 1/2$, and at
  $\gamma = 3/5$ the second path is optimal and the first is not.
* With the same thresholds, exactly one of them exceeds $3/5$, so the product is not positive.

The examples for an arbitrary discount assume $0 \le \gamma < 1$ and which path the policy picks;
every other hypothesis of the theorems used is proved.
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.PatienceThresholds

namespace CSLibExtTest.Algorithms.Lean.MDP.PatienceThresholds

/-! ### Waiting one and two steps -/

/-- For a wait of one step ($n = 0$), a policy that waits is optimal exactly when
$\gamma \ge 1/2$. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : Option (Bool × Fin 2) → Bool)
    (hσ : σ none = true) :
    policyValue (twoPaths 0 waitRewards waitTails) γ (twoPaths_stochastic 0 _ _) hγ0 hγ1 σ =
        optimalValue (twoPaths 0 waitRewards waitTails) γ (twoPaths_stochastic 0 _ _) hγ0 hγ1 ↔
      1 / 2 ≤ γ := by
  rw [(wait_optimal_iff 0 hγ0 hγ1 σ).1 hσ, zero_add, pow_one]
  constructor <;> intro h <;> linarith

/-- For a wait of two steps ($n = 1$), a policy that waits is optimal exactly when
$\gamma \ge (\sqrt5 - 1)/2$. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : Option (Bool × Fin 3) → Bool)
    (hσ : σ none = true) :
    policyValue (twoPaths 1 waitRewards waitTails) γ (twoPaths_stochastic 1 _ _) hγ0 hγ1 σ =
        optimalValue (twoPaths 1 waitRewards waitTails) γ (twoPaths_stochastic 1 _ _) hγ0 hγ1 ↔
      (Real.sqrt 5 - 1) / 2 ≤ γ := by
  rw [(wait_optimal_iff 1 hγ0 hγ1 σ).1 hσ]
  obtain ⟨g, hg0, -, hg, hiff, -, -⟩ := exists_threshold 2 (by norm_num)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hs := Real.sqrt_nonneg 5
  have hφ : g = (Real.sqrt 5 - 1) / 2 := by
    have h2 : 2 < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [sq_nonneg (g - (Real.sqrt 5 - 1) / 2), sq_nonneg (g + (Real.sqrt 5 + 1) / 2)]
  rw [show 1 + 1 = 2 from rfl, hiff γ hγ0, hφ]

/-! ### Three changes of the better path -/

/-- With the thresholds $1/4$, $1/2$ and $3/4$: at $\gamma = 1/2$ both paths are optimal, and at
$\gamma = 3/5$ the second path is optimal and the first is not. -/
example : ∃ r : Bool → ℕ → ℝ, (∀ b t, 0 ≤ r b t ∧ r b t ≤ 1) ∧
    ∀ (σ τ : Option (Bool × Fin 5) → Bool), σ none = true → τ none = false →
      (policyValue (twoPaths 3 r fun _ => 0) (1 / 2) (twoPaths_stochastic 3 _ _) (by norm_num)
          (by norm_num) σ =
        optimalValue (twoPaths 3 r fun _ => 0) (1 / 2) (twoPaths_stochastic 3 _ _) (by norm_num)
          (by norm_num)) ∧
      (policyValue (twoPaths 3 r fun _ => 0) (1 / 2) (twoPaths_stochastic 3 _ _) (by norm_num)
          (by norm_num) τ =
        optimalValue (twoPaths 3 r fun _ => 0) (1 / 2) (twoPaths_stochastic 3 _ _) (by norm_num)
          (by norm_num)) ∧
      (policyValue (twoPaths 3 r fun _ => 0) (3 / 5) (twoPaths_stochastic 3 _ _) (by norm_num)
          (by norm_num) τ =
        optimalValue (twoPaths 3 r fun _ => 0) (3 / 5) (twoPaths_stochastic 3 _ _) (by norm_num)
          (by norm_num)) ∧
      ¬(policyValue (twoPaths 3 r fun _ => 0) (3 / 5) (twoPaths_stochastic 3 _ _) (by norm_num)
          (by norm_num) σ =
        optimalValue (twoPaths 3 r fun _ => 0) (3 / 5) (twoPaths_stochastic 3 _ _) (by norm_num)
          (by norm_num)) := by
  obtain ⟨r, hr, h⟩ := exists_switching 3 ![1 / 4, 1 / 2, 3 / 4]
  refine ⟨r, hr, fun σ τ hσ hτ => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [(h (by norm_num) (by norm_num) σ).1 hσ]
    norm_num [Fin.prod_univ_three]
  · rw [(h (by norm_num) (by norm_num) τ).2 hτ]
    norm_num [Fin.prod_univ_three]
  · rw [(h (by norm_num) (by norm_num) τ).2 hτ]
    norm_num [Fin.prod_univ_three]
  · rw [(h (by norm_num) (by norm_num) σ).1 hσ]
    norm_num [Fin.prod_univ_three]

/-- With the thresholds $1/4$, $1/2$ and $3/4$ and $\gamma = 3/5$, exactly one threshold exceeds
$\gamma$, so the product $\prod_i (\gamma - \rho_i)$ is not positive. -/
example : ¬ (0 < ∏ i, ((3 / 5 : ℝ) - ![1 / 4, 1 / 2, 3 / 4] i)) := by
  rw [prod_sub_pos_iff _ (fun i => by fin_cases i <;> norm_num)]
  have h : (Finset.univ.filter fun i : Fin 3 => (3 / 5 : ℝ) < ![1 / 4, 1 / 2, 3 / 4] i) = {2} := by
    ext i
    fin_cases i <;> norm_num
  rw [h, Finset.card_singleton]
  decide

end CSLibExtTest.Algorithms.Lean.MDP.PatienceThresholds
