/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ImitationAsAGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for imitating an expert whose reward is unknown, as a game

* One feature: if every policy of the run is within $\varepsilon$ of every stationary policy for
  that reward, the mean of their values is at least the value of every stationary policy minus
  $\varepsilon$.
* An expert that is a mixture of stationary policies: the guarantee holds against the mixture.
* A run of at least one round has a nonnegative error.
* One state, two actions, $\gamma = 0$, the start law the point mass, two features paying $(1, 0)$
  and $(1, 1/2)$ for the actions $0$ and $1$, and the expert that takes action $1$: its values are
  $0$ and $1/2$. The policy that takes action $0$ in every round is a run with $\varepsilon = 0$ for
  $T = 2$ and for $T = 1$. For every law $w$ on the features its mean value is $1$ and the value of
  the expert is $w_2/2$, so the run is strictly better than the expert for every law $w$. Every
  value of action $0$ is at least $1/2$ above that of the expert, and the margin bound gives $1/2 -
  2\sqrt{\log 2/4}$ in every feature.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.ImitationAsAGameTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.ImitationAsAGame
  Finset
open Real (log exp)

/-! ### One feature and an expert that is a mixture -/

/-- **One feature: planning.** Let a finite process have transition probabilities, let
$0 \le \gamma < 1$, let $\nu$ be a start law, let $g$ be a reward with values in $[0, 1]$, let
$T \ge 1$, and let the policies $\pi_0, \dots, \pi_{T-1}$ each have, for the reward $g$, a value
from $\nu$ within $\varepsilon$ of that of every stationary policy. Then the mean of their values
is at least the value of every stationary policy $\pi^E$ minus $\varepsilon$. -/
theorem one_feature {S A : Type*} [Fintype S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ν : S → ℝ} (hν0 : ∀ s, 0 ≤ ν s)
    (hν1 : ∑ s, ν s = 1) {g : S → A → ℝ} (hg : ∀ s a, 0 ≤ g s a ∧ g s a ≤ 1)
    (πE : S → A → ℝ) (hπE : IsRowStochastic πE) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    {π : ℕ → S → A → ℝ} {hπ : ∀ t, IsRowStochastic (π t)}
    (hopt : ∀ t < T, ∀ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
      rewardValue M γ hM hγ0 hγ1 ν g π' hπ' ≤ rewardValue M γ hM hγ0 hγ1 ν g (π t) (hπ t) + ε) :
    rewardValue M γ hM hγ0 hγ1 ν g πE hπE - ε ≤
      (∑ t ∈ range T, rewardValue M γ hM hγ0 hγ1 ν g (π t) (hπ t)) / T := by
  have hrun : IsApprenticeRun M γ hM hγ0 hγ1 ν (fun _ : Fin 1 => g)
      (fun _ => rewardValue M γ hM hγ0 hγ1 ν g πE hπE) T ε π hπ := by
    intro t ht π' hπ' x
    have hx : ∀ i, x i = 1 := fun i => by
      simp only [x, hedgeWeights, Real.softmax, Fin.sum_univ_one, Subsingleton.elim i 0]
      exact div_self (Real.exp_pos _).ne'
    simp only [hx, one_mul, Fin.sum_univ_one]
    exact hopt t ht π' hπ'
  have h := (apprentice_as_good_as_expert hM hγ0 hγ1 hν0 hν1 (fun _ => hg) πE hπE hT hrun
    (fun _ => 1) (fun _ => zero_le_one) (by simp)).1
  simpa using h

/-- **An expert that is a mixture of stationary policies.** Let a finite process have transition
probabilities, let $0 \le \gamma < 1$, let $\nu$ be a start law and let the features $\varphi_i$
have values in $[0, 1]$. Let $\mu^E_i = \sum_j q_j \mu_i(\rho_j)$, which stands for the feature
values of an expert that draws, once at the start, the stationary policy $\rho_j$ with probability
$q_j$. For $T \ge 1$ rounds of the apprentice run against these values and every law $w$ on the
features, the mean of the values of the run for the reward $\sum_i w_i \varphi_i$ is at least
$\sum_j q_j V_w(\rho_j) - \varepsilon - 2 H \sqrt{\log k/(2T)}$, with $H = 1/(1 - \gamma)$. -/
theorem mixture_expert {S A : Type*} [Fintype S] [Fintype A] {k : ℕ} {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ν : S → ℝ} (hν0 : ∀ s, 0 ≤ ν s)
    (hν1 : ∑ s, ν s = 1) {φ : Fin k → S → A → ℝ} (hφ : ∀ i s a, 0 ≤ φ i s a ∧ φ i s a ≤ 1)
    {ι : Type*} [Fintype ι] (ρ : ι → S → A → ℝ) (hρ : ∀ j, IsRowStochastic (ρ j))
    {q : ι → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    {π : ℕ → S → A → ℝ} {hπ : ∀ t, IsRowStochastic (π t)}
    (hrun : IsApprenticeRun M γ hM hγ0 hγ1 ν φ
      (fun i => ∑ j, q j * rewardValue M γ hM hγ0 hγ1 ν (φ i) (ρ j) (hρ j)) T ε π hπ)
    (w : Fin k → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∑ j, q j * rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, w i * φ i s a) (ρ j) (hρ j) - ε -
        2 * (1 - γ)⁻¹ * √(log k / (2 * T)) ≤
      (∑ t ∈ range T,
        rewardValue M γ hM hγ0 hγ1 ν (fun s a => ∑ i, w i * φ i s a) (π t) (hπ t)) / T := by
  classical
  obtain ⟨σ, hσ, -, hval⟩ := mixture_is_stationary hM hγ0 hγ1 hν0 ρ hρ hq0 hq1
  have hμ : (fun i => ∑ j, q j * rewardValue M γ hM hγ0 hγ1 ν (φ i) (ρ j) (hρ j)) =
      fun i => rewardValue M γ hM hγ0 hγ1 ν (φ i) σ hσ := funext fun i => (hval (φ i)).symm
  rw [hμ] at hrun
  have h := (apprentice_as_good_as_expert hM hγ0 hγ1 hν0 hν1 hφ σ hσ hT hrun w hw0 hw1).1
  rwa [hval] at h

/-- **A run of at least one round has a nonnegative error.** For every process with transition
probabilities, $0 \le \gamma < 1$, start weights, features, targets and $T \ge 1$, a run of $T$
rounds with error $\varepsilon$ has $\varepsilon \ge 0$. -/
theorem run_error_nonneg {S A : Type*} [Fintype S] [Fintype A] {k : ℕ} {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ν : S → ℝ) (φ : Fin k → S → A → ℝ)
    (μE : Fin k → ℝ) {T : ℕ} (hT : 0 < T) {ε : ℝ} {π : ℕ → S → A → ℝ}
    {hπ : ∀ t, IsRowStochastic (π t)} (hrun : IsApprenticeRun M γ hM hγ0 hγ1 ν φ μE T ε π hπ) :
    0 ≤ ε := by
  have h := hrun 0 hT (π 0) (hπ 0)
  simp only at h
  linarith

/-! ### One state and two actions -/

/-- **A process with one state and two actions.** Both actions keep the state; the rewards are
$0$ and are not used. -/
noncomputable def oneState : MDP Unit (Fin 2) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

/-- The process with one state has transition probabilities. -/
theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- **Two features.** The first pays $1$ for action $0$ and $0$ for action $1$; the second pays
$1$ for action $0$ and $1/2$ for action $1$. -/
noncomputable def feat : Fin 2 → Unit → Fin 2 → ℝ := ![fun _ => ![1, 0], fun _ => ![1, 1 / 2]]

/-- **The expert:** it takes action $1$. -/
def expert : Unit → Fin 2 → ℝ := detPolicy fun _ => 1

/-- **The learner:** it takes action $0$. -/
def learner : Unit → Fin 2 → ℝ := detPolicy fun _ => 0

-- With `γ = 0` and the point mass at the state, the value is the expected reward of one step.
private theorem rewardValue_oneState (g : Unit → Fin 2 → ℝ) (π : Unit → Fin 2 → ℝ)
    (hπ : IsRowStochastic π) :
    rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1) g π hπ =
      π () 0 * g () 0 + π () 1 * g () 1 := by
  rw [rewardValue_eq_sum, Fintype.sum_unique, stochPolicyValue_eq (M := { oneState with reward := g })
    (by exact oneState_stochastic) le_rfl zero_lt_one hπ]
  simp [qValue, Fin.sum_univ_two]

/-- **The values of the expert** are $0$ and $1/2$. -/
theorem expert_values :
    rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1) (feat 0) expert
        (isRowStochastic_detPolicy _) = 0 ∧
      rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1) (feat 1) expert
        (isRowStochastic_detPolicy _) = 1 / 2 := by
  simp [rewardValue_oneState, expert, detPolicy, feat]

/-- **A run with $\varepsilon = 0$.** In the process with one state, with $\gamma = 0$, the point
mass as start law, the two features and the values of the expert, the policy that takes action
$0$ in every round is an apprentice run for $T = 2$ rounds with $\varepsilon = 0$: for every law
on the features action $0$ has the largest value. -/
theorem learner_is_run (T : ℕ) :
    IsApprenticeRun oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1) feat
      (fun i => rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1)
        (feat i) expert (isRowStochastic_detPolicy _))
      T 0 (fun _ => learner) (fun _ => isRowStochastic_detPolicy _) := by
  intro t _ π' hπ' x
  have hx0 : ∀ i, 0 ≤ x i := fun i =>
    div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hx1 : x 0 + x 1 = 1 := by
    simp only [x, hedgeWeights, Real.softmax, Fin.sum_univ_two, ← add_div]
    exact div_self (by positivity)
  simp only [rewardValue_oneState, learner, detPolicy, Fin.sum_univ_two, feat]
  have h1 := hπ'.2 ()
  rw [Fin.sum_univ_two] at h1
  have h0 := hπ'.1 () 0
  have h0' := hπ'.1 () 1
  norm_num
  nlinarith [hx0 0, hx0 1]

/-- **Strictly better than the expert for every law.** In the process with one state, with
$\gamma = 0$ and the two features, for every law $w$ on the features, the mean over $T = 2$ rounds
of the values of the run that takes action $0$, for the reward $\sum_i w_i \varphi_i$, is $1$, the
value of the expert is $w_2/2$, and $w_2/2 < 1$. -/
theorem learner_strictly_better (w : Fin 2 → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (∑ _t ∈ range 2, rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1)
        (fun s a => ∑ i, w i * feat i s a) learner (isRowStochastic_detPolicy _)) / 2 = 1 ∧
      rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1)
        (fun s a => ∑ i, w i * feat i s a) expert (isRowStochastic_detPolicy _) = w 1 / 2 ∧
      w 1 / 2 < 1 := by
  rw [Fin.sum_univ_two] at hw1
  refine ⟨?_, ?_, by linarith [hw0 0]⟩
  · simp [rewardValue_oneState, learner, detPolicy, feat, Fin.sum_univ_two]
    linarith
  · simp [rewardValue_oneState, expert, detPolicy, feat, Fin.sum_univ_two]
    ring

/-- **The guarantee for the run, with exact numbers.** In the process with one state, with
$\gamma = 0$ and the two features, for the law $(1/2, 1/2)$ on the features, the guarantee for
the run of $T = 2$ rounds that takes action $0$ reads
$1/4 - 2\sqrt{\log 2/4} \le 1$, since the value of the expert is $1/4$ and the mean of the run
is $1$. -/
theorem guarantee_numbers :
    (1 : ℝ) / 4 - 0 - 2 * (1 - 0)⁻¹ * √(log 2 / (2 * 2)) ≤ 1 := by
  have h := (apprentice_as_good_as_expert oneState_stochastic le_rfl zero_lt_one
    (fun _ => zero_le_one) (by simp) (φ := feat)
    (fun i s a => by fin_cases i <;> fin_cases a <;> norm_num [feat]) expert
    (isRowStochastic_detPolicy _) (T := 2) (by norm_num) (learner_is_run 2) ![1 / 2, 1 / 2]
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])).1
  have hl := (learner_strictly_better ![1 / 2, 1 / 2] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])).1
  have he := (learner_strictly_better ![1 / 2, 1 / 2] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])).2.1
  push_cast at h
  rw [hl, he] at h
  norm_num at h ⊢
  linarith

/-- **A positive margin.** In the process with one state, with $\gamma = 0$ and the two features,
every value of action $0$ is at least $1/2$ above that of the expert, and for the run of $T = 2$
rounds that takes action $0$ the margin bound gives, in every feature $i$, a mean at least
$1/2 - 2\sqrt{\log 2/4}$ above the value of the expert. -/
theorem positive_margin (i : Fin 2) :
    1 / 2 - 0 - 2 * (1 - 0)⁻¹ * √(log 2 / (2 * 2)) ≤
      (∑ _t ∈ range 2, rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one
          (fun _ => 1) (feat i) learner (isRowStochastic_detPolicy _)) / 2 -
        rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1) (feat i)
          expert (isRowStochastic_detPolicy _) := by
  have h := (apprentice_margin oneState_stochastic le_rfl zero_lt_one (fun _ => zero_le_one)
    (by simp) (φ := feat) (fun i s a => by fin_cases i <;> fin_cases a <;> norm_num [feat])
    (fun i => ⟨by fin_cases i <;> simp [expert_values], by
      fin_cases i <;> norm_num [expert_values]⟩) (T := 2) (by norm_num) (learner_is_run 2)
    learner (isRowStochastic_detPolicy _) (c := 1 / 2) (fun j => by
      fin_cases j <;> norm_num [rewardValue_oneState, learner, expert, detPolicy, feat])).1 i
  exact_mod_cast h

/-- **One round.** In the process with one state, with $\gamma = 0$ and the two features, the run
of $T = 1$ round that takes action $0$ has, for the law $(1/2, 1/2)$, a value at least that of the
expert minus $2\sqrt{\log 2/2}$. -/
theorem one_round :
    rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1)
        (fun s a => ∑ i, ![1 / 2, 1 / 2] i * feat i s a) expert (isRowStochastic_detPolicy _) -
        0 - 2 * (1 - 0)⁻¹ * √(log 2 / (2 * 1)) ≤
      (∑ _t ∈ range 1, rewardValue oneState 0 oneState_stochastic le_rfl zero_lt_one (fun _ => 1)
        (fun s a => ∑ i, ![1 / 2, 1 / 2] i * feat i s a) learner
        (isRowStochastic_detPolicy _)) / 1 := by
  have h := (apprentice_as_good_as_expert oneState_stochastic le_rfl zero_lt_one
    (fun _ => zero_le_one) (by simp) (φ := feat)
    (fun i s a => by fin_cases i <;> fin_cases a <;> norm_num [feat]) expert
    (isRowStochastic_detPolicy _) (T := 1) (by norm_num) (learner_is_run 1) ![1 / 2, 1 / 2]
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])).1
  exact_mod_cast h

end Cslib.Algorithms.Lean.MarkovDecision.ImitationAsAGameTest
