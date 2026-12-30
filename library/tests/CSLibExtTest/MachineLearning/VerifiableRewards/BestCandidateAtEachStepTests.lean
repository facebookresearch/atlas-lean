/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.BestCandidateAtEachStep

/-!
# Tests for keeping the best of K candidates at every step

One candidate: the choice has the success probability of the model alone. One step: the success
probability is exactly $1 - (1 - q)^K$. All solutions right and no solution right. The worst choice
and scores within $1/100$ on a chain of two fair steps. The numbers of the three examples: twenty
steps right with probability $9/10$ and four candidates, the tree with a long and a short branch,
and graded rewards.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.BestCandidateAtEachStep

open Finset Cslib.MachineLearning.TokenLevelKL Cslib.MachineLearning.BestOfN
open Cslib.MachineLearning.VerifiableRewards
open Cslib.MachineLearning.VerifiableRewards.BestCandidateAtEachStep
open scoped unitInterval

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- With one candidate, the best of one draw has the law of the draw. -/
theorem bestOfN_one (μ : PMF V) (r : V → ℝ) : bestOfN μ r 1 = μ := by
  ext y
  have hb : ∀ ω : Fin 1 → V, best r ω = ω 0 := fun ω => by
    obtain ⟨⟨i, hi⟩, -⟩ := best_spec r ω
    rw [← hi, Subsingleton.elim i 0]
  rw [bestOfN, PMF.ofFintype_apply]
  simp only [hb, sum_filter]
  rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
  simp

omit [LinearOrder V] in
/-- The masses of a probability law on a finite set sum to one. -/
theorem sum_toReal_eq_one (μ : PMF V) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top μ a, ← tsum_fintype (L := .unconditional _),
    μ.tsum_coe, ENNReal.toReal_one]

/-- One candidate at every step, $K = 1$: the choice succeeds with probability exactly $v$. -/
example {π : (t : ℕ) → (Fin t → V) → PMF V} {T : ℕ} {v : (t : ℕ) → (Fin t → V) → ℝ}
    (hv : IsContinuationValue π T v) (h01 : ∀ y : Fin T → V, v T y = 0 ∨ v T y = 1) :
    stepwiseValue π (nextValue v) 1 T (v T) = v 0 Fin.elim0 := by
  have hlaw : stepwiseLaw π (nextValue v) 1 T = seqLaw π T := by
    rw [stepwiseLaw]
    congr 1
    funext t h
    exact bestOfN_one _ _
  rw [stepwiseValue, hlaw]
  exact (stepwise_ge_passAtK (K := 1) hv h01).1.symm

/-- One step, $T = 1$, right with probability $q$: with $K \ge 1$ candidates the choice succeeds
with probability exactly $1 - (1 - q)^K$. -/
example (K : ℕ) [NeZero K] (q : I) :
    stepwiseValue (fun _ _ => stepCoin q) (nextValue (chainValue 1 q)) K 1 (chainValue 1 q 1) =
      passAtK K q := by
  have h4 := independent_steps.1 1 K q
  obtain ⟨hv, h01, h0, -⟩ := h4
  rw [(stepwise_ge_passAtK (K := K) hv h01).2.2 rfl, h0, pow_one]

/-- Every solution right, $v = 1$: the choice succeeds with probability $1$, for every law of steps
and every $K \ge 1$. -/
example {π : (t : ℕ) → (Fin t → V) → PMF V} {T K : ℕ} [NeZero K] :
    stepwiseValue π (nextValue fun _ _ => (1 : ℝ)) K T (fun _ => 1) = 1 := by
  have hv : IsContinuationValue π T fun _ _ => (1 : ℝ) := fun t _ h => by
    simp [sum_toReal_eq_one]
  have h1 := (stepwise_ge_passAtK (K := K) hv fun _ => Or.inr rfl).2.1
  have h2 : stepwiseValue π (nextValue fun _ _ => (1 : ℝ)) K T (fun _ => 1) ≤ 1 := by
    simp [stepwiseValue, sum_toReal_eq_one]
  simp only [passAtK, sub_self, zero_pow (NeZero.ne K), sub_zero] at h1
  linarith

/-- No solution right, $v = 0$: the worst choice succeeds with probability $0$, for every law of
steps and every $K \ge 1$. -/
example {π : (t : ℕ) → (Fin t → V) → PMF V} {T K : ℕ} [NeZero K] :
    stepwiseValue π (fun t h a => -nextValue (fun _ _ => (0 : ℝ)) t h a) K T (fun _ => 0) ≤ 0 := by
  have hv : IsContinuationValue π T fun _ _ => (0 : ℝ) := fun t _ h => by simp
  have := stepwise_worst_le (K := K) hv fun _ => Or.inl rfl
  rwa [zero_pow (NeZero.ne K)] at this

/-- The worst choice on a chain of two fair steps with two candidates: at most $(1/4)^2 = 1/16$. -/
example : stepwiseValue (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩)
    (fun t h a => -nextValue (chainValue 2 (1 / 2)) t h a) 2 2 (chainValue 2 (1 / 2) 2) ≤
      1 / 16 := by
  have h4 := independent_steps.1 2 2 ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hv, h01, h0, -⟩ := h4
  have := stepwise_worst_le (K := 2) hv h01
  rw [h0] at this
  norm_num at this
  exact this

/-- Scores shifted by $1/100$ on a chain of two fair steps with two candidates: at least
$1 - (3/4)^2 - 2 \cdot \frac{1}{100} \cdot 2 \cdot 2$. -/
example : passAtK 2 (1 / 4) - 2 * (1 / 100) * 2 * 2 ≤
    stepwiseValue (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩)
      (fun t h a => nextValue (chainValue 2 (1 / 2)) t h a + 1 / 100) 2 2
        (chainValue 2 (1 / 2) 2) := by
  have h4 := independent_steps.1 2 2 ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hv, h01, h0, -⟩ := h4
  have := stepwise_estimates (K := 2) hv h01
    (score := fun t h a => nextValue (chainValue 2 (1 / 2)) t h a + 1 / 100) (ε := 1 / 100)
    fun t _ h a => by norm_num
  rw [h0] at this
  norm_num at this ⊢
  exact this

/-- Twenty steps right with probability $9/10$ and four candidates: at least $99/100$, while four
complete solutions give at most $41/100$. -/
example : (99 / 100 : ℝ) ≤ stepwiseValue (fun _ _ => stepCoin ⟨9 / 10, by norm_num, by norm_num⟩)
      (nextValue (chainValue 20 (9 / 10))) 4 20 (chainValue 20 (9 / 10) 20) ∧
    passAtK 4 ((9 / 10) ^ 20) ≤ 41 / 100 := by
  have h4 := independent_steps.1 20 4 ⟨9 / 10, by norm_num, by norm_num⟩
  obtain ⟨-, -, -, hs⟩ := h4
  refine ⟨?_, independent_steps.2.2⟩
  rw [hs]
  exact independent_steps.2.1

/-- In the tree with a long and a short branch, five candidates do worse than two. -/
example : stepwiseValue twoBranchStep (nextValue twoBranchValue) 5 41 (twoBranchValue 41) <
    stepwiseValue twoBranchStep (nextValue twoBranchValue) 2 41 (twoBranchValue 41) := by
  obtain ⟨-, -, -, -, h2, h5⟩ := more_candidates_worse
  linarith

/-- With graded rewards, two candidates at every step earn less than the larger reward of two
complete solutions. -/
example : stepwiseValue (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩)
      (nextValue gradedValue) 2 2 (gradedValue 2) <
    ∑ y, ∑ z, (seqLaw (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩) 2 y).toReal *
      (seqLaw (fun _ _ => stepCoin ⟨1 / 2, by norm_num, by norm_num⟩) 2 z).toReal *
        max (gradedValue 2 y) (gradedValue 2 z) := by
  obtain ⟨-, -, h1, h2⟩ := graded_rewards
  rw [h1, h2]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.BestCandidateAtEachStep
