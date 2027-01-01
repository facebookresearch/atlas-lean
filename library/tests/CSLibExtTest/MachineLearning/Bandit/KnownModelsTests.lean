/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.KnownModels
import CSLibExt.MachineLearning.Bandit.RewardStack
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for a bandit that is one of finitely many given models

* Three arms and the two models `(1/2, 0, 0)` (the true one) and `(1/2, 1, 0)`: the largest true
  mean is `1/2`, arm `2` is best in no model at least as good as the true one and is never played by
  an mUCB policy with `c ≥ 0` while the true model stays compatible, the model gap of arm `1` is
  `1`, whereas its ordinary gap is `1/2`, and the expression in the regret bound is `1/2 + c`,
  against `1/2 + 4 c` with the ordinary gap.
* One model: an mUCB policy with `c ≥ 0` never plays a suboptimal arm while the true model stays
  compatible.
* For a stochastic bandit with `k ≥ 1` arms and rewards in `[0, 1]`, under the reward-stack law with
  `n ≥ 1` and `0 < δ ≤ 1`, the event of the average bounds for every arm and every `1 ≤ N ≤ n` has
  probability at least `1 - δ`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.KnownModels

open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.KnownModels Finset Real
  MeasureTheory ProbabilityTheory

/-- The mean vectors `(1/2, 0, 0)` and `(1/2, 1, 0)` of two models on three arms. -/
noncomputable def threeArms : Fin 2 → Fin 3 → ℝ := ![![1 / 2, 0, 0], ![1 / 2, 1, 0]]

/-- **For the models $(1/2, 0, 0)$ and $(1/2, 1, 0)$ with the first one true: the largest true mean
is $1/2$, no model at least as good as the true one has arm $2$ as a best arm, only the second model
has arm $1$ as a best arm and the model gap $\Gamma_1$ is $1$, the reduced set of arms is $\{1\}$,
and the expression $\sum_{i \in \mathcal{A}} \Delta_i (1 + 2c/\Gamma_i^2)$ is $1/2 + c$, while
$\Delta_1 (1 + 2c/\Delta_1^2) = 1/2 + 4c$.** -/
theorem three_arms_numbers (c : ℝ) :
    bestMean (threeArms 0) = 1 / 2 ∧ goodBest threeArms 0 2 = ∅ ∧ goodBest threeArms 0 1 = {1} ∧
      modelGap threeArms 0 1 = 1 ∧
      univ.filter (fun i => threeArms 0 i < bestMean (threeArms 0) ∧
        (goodBest threeArms 0 i).Nonempty) = {1} ∧
      ∑ i ∈ univ.filter (fun i => threeArms 0 i < bestMean (threeArms 0) ∧
          (goodBest threeArms 0 i).Nonempty),
        (bestMean (threeArms 0) - threeArms 0 i) * (1 + 2 * c / modelGap threeArms 0 i ^ 2) =
          1 / 2 + c ∧
      (bestMean (threeArms 0) - threeArms 0 1) *
          (1 + 2 * c / (bestMean (threeArms 0) - threeArms 0 1) ^ 2) = 1 / 2 + 4 * c := by
  have h0 : bestMean (threeArms 0) = 1 / 2 := by
    refine le_antisymm (sup'_le _ _ fun j _ => ?_) ?_
    · fin_cases j <;> norm_num [threeArms]
    · exact le_of_eq_of_le (by norm_num [threeArms]) (le_sup' (threeArms 0) (mem_univ 0))
  have h1 : bestMean (threeArms 1) = 1 := by
    refine le_antisymm (sup'_le _ _ fun j _ => ?_) ?_
    · fin_cases j <;> norm_num [threeArms]
    · exact le_of_eq_of_le (by norm_num [threeArms]) (le_sup' (threeArms 1) (mem_univ 1))
  have hmem : ∀ θ i, θ ∈ goodBest threeArms 0 i ↔
      bestMean (threeArms 0) ≤ bestMean (threeArms θ) ∧ threeArms θ i = bestMean (threeArms θ) := by
    intro θ i
    simp only [goodBest, mem_filter, mem_univ, true_and]
  have hg2 : goodBest threeArms 0 2 = ∅ := by
    ext θ
    rw [hmem, h0]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro _
    fin_cases θ
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, h0]; norm_num [threeArms]
    · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, h1]; norm_num [threeArms]
  have hg1 : goodBest threeArms 0 1 = {1} := by
    ext θ
    rw [hmem, h0, mem_singleton]
    fin_cases θ
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, h0]; norm_num [threeArms]
    · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, h1]; norm_num [threeArms]
  have hgap : modelGap threeArms 0 1 = 1 := by
    rw [modelGap, dite_eq_left (by rw [hg1]; exact singleton_nonempty 1)]
    simp only [hg1, inf'_singleton]
    norm_num [threeArms]
  have hA : univ.filter (fun i => threeArms 0 i < bestMean (threeArms 0) ∧
      (goodBest threeArms 0 i).Nonempty) = {1} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, h0]
    fin_cases i
    · norm_num [threeArms]
    · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, hg1]; norm_num [threeArms]
    · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, hg2]; norm_num [threeArms]
  refine ⟨h0, hg2, hg1, hgap, hA, ?_, ?_⟩
  · rw [hA, sum_singleton, hgap, h0]
    norm_num [threeArms]
    ring
  · rw [h0]
    norm_num [threeArms]
    ring

/-- **For the models $(1/2, 0, 0)$ and $(1/2, 1, 0)$ with the first one true, an mUCB policy with
$c \ge 0$ never plays arm $2$ in the first $n$ rounds when the true model stays compatible with the
empirical means in every round $t < n$.** -/
theorem arm_two_never_played {c : ℝ} (hc : 0 ≤ c) {A : ℕ → (ℕ → Fin 3 → ℝ) → Fin 3}
    (hA : IsModelUCB c threeArms A) {x : ℕ → Fin 3 → ℝ} {n : ℕ}
    (hx : ∀ t < n, ∀ i, 1 ≤ plays (fun s => A s x) t i →
      |empMean (fun s => A s x) x t i - threeArms 0 i| ≤
        √(c / (2 * plays (fun s => A s x) t i))) :
    plays (fun s => A s x) n 2 = 0 := by
  obtain ⟨h0, hg2, -⟩ := three_arms_numbers c
  exact (plays_le hc hA hx 2 (by rw [h0]; norm_num [threeArms])).1 hg2

/-- **With a single model, an mUCB policy with $c \ge 0$ never plays a suboptimal arm in the first
$n$ rounds when the model stays compatible with the empirical means in every round $t < n$.** -/
theorem one_model {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : Unit → ι → ℝ}
    {c : ℝ} (hc : 0 ≤ c) {A : ℕ → (ℕ → ι → ℝ) → ι} (hA : IsModelUCB c m A)
    {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ t < n, ∀ i, 1 ≤ plays (fun s => A s x) t i →
      |empMean (fun s => A s x) x t i - m () i| ≤ √(c / (2 * plays (fun s => A s x) t i)))
    (i : ι) (hi : m () i < bestMean (m ())) :
    plays (fun s => A s x) n i = 0 := by
  have hg : goodBest m () i = ∅ := by
    ext θ
    simp only [goodBest, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨-, h⟩
    exact absurd h hi.ne
  exact (plays_le hc hA hx i hi).1 hg

/-- **For a stochastic bandit with $k \ge 1$ arms whose reward laws are supported in $[0, 1]$, with
the law of the reward stacks of the reward-stack model, $n \ge 1$ and $0 < \delta \le 1$, the event
that the average of the first $N$ entries of every stack is within $\sqrt{\log(2kn/\delta)/(2N)}$ of
the mean of its arm for every $1 \le N \le n$ has probability at least $1 - \delta$.** -/
theorem stack_law_event {k : ℕ} [NeZero k] (ν : StochasticBandit k)
    (hsupp : ∀ i, ∀ᵐ r ∂(ν.law i), r ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.infinitePi fun _ : ℕ => Measure.pi ν.law).real
      {x | ∀ i, ∀ N ∈ Icc 1 n, |(∑ s ∈ range N, x s i) / N - ν.mean i| ≤
        √(log (2 * k * n / δ) / (2 * N))} := by
  have hmeas : ∀ s (i : Fin k), Measurable fun x : ℕ → Fin k → ℝ => x s i :=
    fun s i => (measurable_pi_apply i).comp (measurable_pi_apply s)
  have h := (stack_event_prob (X := fun s i (x : ℕ → Fin k → ℝ) => x s i)
    (fun N i => iIndepFun_stack_fin ν N i)
    hmeas (fun s i => ?_) (fun s i => integral_stack_apply ν s i) hn hδ0 hδ1).2
  · simpa [Fintype.card_fin] using h
  · have := hsupp i
    rw [← map_stack_apply ν s i] at this
    exact (ae_map_iff (hmeas s i).aemeasurable measurableSet_Icc).1 this

end CSLibExtTest.MachineLearning.Bandit.KnownModels
