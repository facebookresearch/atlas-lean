/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SequentialHalving.Policy
import CSLibExtTest.MachineLearning.Bandit.SequentialHalving.ScheduleTests

/-!
# Sequential halving policy tests

The selection rule on tied scores; the survivor sets of a budget $T = 0$ and of a phase of length
$0$; and a complete run with $k = 3$ arms and the budget $T = 12$ on the stacks whose samples are
$0, 0, 1$ for the arms $0, 1, 2$: phase $0$ keeps the arms $0$ and $2$ (arms $0$ and $1$ tie and
the smaller index wins), phase $1$ keeps arm $2$, the recommendation is arm $2$, the history of the
policy recommends arm $2$, and under the bandit whose arms pay $0, 0, 1$ surely, the canonical law
of the recommendation is the point mass at arm $2$.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.SequentialHalving

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.Bandit.SequentialHalving

/-! ### The selection rule -/

/-- Scores $1, 1, 0$: the two tied arms of largest score are kept. -/
example : keep (fun i : Fin 3 ↦ ((![1, 1, 0] i : ℕ) : ℝ)) univ = {0, 1} := by
  simp only [keep, Nat.cast_lt, Nat.cast_inj]
  decide

/-- Scores $0, 1, 1, 1$: three arms tie at the top and the two of smaller index are kept. -/
example : keep (fun i : Fin 4 ↦ ((![0, 1, 1, 1] i : ℕ) : ℝ)) univ = {1, 2} := by
  simp only [keep, Nat.cast_lt, Nat.cast_inj]
  decide

/-- Equal scores on five arms: the three arms of smaller index are kept. -/
example : keep (fun _ : Fin 5 ↦ (0 : ℝ)) univ = {0, 1, 2} := by
  simp only [keep, lt_self_iff_false, true_and, false_or]
  decide

/-- The selection rule keeps $\lceil 5 / 2 \rceil = 3$ of five arms, whatever the scores. -/
example (s : Fin 5 → ℝ) : (keep s univ).card = 3 := by
  simp [card_keep]

/-! ### Zero budgets and phases of length zero -/

/-- With $T = 0$ every phase score is $0$. -/
private theorem phaseScore_zero_budget {k : ℕ} (x : ℕ → Fin k → ℝ) (r : ℕ) :
    phaseScore k 0 x r = fun _ ↦ 0 := by
  funext i
  simp [phaseScore, phaseLength]

/-- With $T = 0$ and three arms, the survivor sets are $\{0, 1\}$ and then $\{0\}$, whatever
the stacks, so the recommendation is arm $0$, and every round, from round $0$ on, pulls it. -/
example (x : ℕ → Fin 3 → ℝ) : survivorSet 3 0 x 1 = {0, 1} ∧ survivorSet 3 0 x 2 = {0} ∧
    stackRecommendation 0 x = 0 ∧ stackArm 0 x 0 = 0 := by
  have h1 : survivorSet 3 0 x 1 = {0, 1} := by
    change keep (phaseScore 3 0 x 0) univ = {0, 1}
    rw [phaseScore_zero_budget]
    simp only [keep, lt_self_iff_false, true_and, false_or]
    decide
  have h2 : survivorSet 3 0 x 2 = {0} := by
    change keep (phaseScore 3 0 x 1) (survivorSet 3 0 x 1) = {0}
    rw [phaseScore_zero_budget, h1]
    simp only [keep, lt_self_iff_false, true_and, false_or]
    decide
  have hrec : stackRecommendation 0 x = 0 := by
    have := survivorSet_numPhases 0 x
    rw [numPhases_three, h2, Finset.singleton_inj] at this
    exact this.symm
  have hb : budgetUsed 3 0 ≤ 0 := budgetUsed_le 3 0
  exact ⟨h1, h2, hrec, (stackArm_of_budgetUsed_le 0 x hb).1.trans hrec⟩

/-- A phase of length $0$: with five arms and $T = 10$, phase $0$ samples nothing and keeps the
three arms of smaller index, whatever the stacks. -/
example (x : ℕ → Fin 5 → ℝ) : survivorSet 5 10 x 1 = {0, 1, 2} := by
  have h : phaseScore 5 10 x 0 = fun _ ↦ 0 := by
    funext i
    simp [phaseScore, phaseLength, numPhases_five, survivorCount]
  change keep (phaseScore 5 10 x 0) univ = {0, 1, 2}
  rw [h]
  simp only [keep, lt_self_iff_false, true_and, false_or]
  decide

/-! ### A complete run: three arms, budget $12$ -/

/-- The samples of the arms $0, 1, 2$: $0, 0, 1$. -/
noncomputable def vEx : Fin 3 → ℝ := fun i ↦ ((![0, 0, 1] i : ℕ) : ℝ)

/-- The stacks whose samples are all $0, 0, 1$ for the arms $0, 1, 2$. -/
noncomputable def xEx : ℕ → Fin 3 → ℝ := fun _ ↦ vEx

/-- On constant stacks, a phase of positive length scores each arm by its sample. -/
private theorem phaseScore_const {k : ℕ} (v : Fin k → ℝ) (T r : ℕ)
    (h : phaseLength k T r ≠ 0) : phaseScore k T (fun _ ↦ v) r = v := by
  funext i
  simp only [phaseScore]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h)]

private theorem phaseLength_zero : phaseLength 3 12 0 = 2 := by
  rw [phaseLength, numPhases_three]
  decide

private theorem phaseLength_one : phaseLength 3 12 1 = 3 := by
  rw [phaseLength, numPhases_three]
  decide

/-- Phase $0$ keeps the arms $0$ and $2$: arms $0$ and $1$ tie and the smaller index wins. -/
theorem survivorSet_xEx_one : survivorSet 3 12 xEx 1 = {0, 2} := by
  change keep (phaseScore 3 12 (fun _ ↦ vEx) 0) univ = {0, 2}
  rw [phaseScore_const vEx 12 0 (by rw [phaseLength_zero]; decide)]
  simp only [keep, vEx, Nat.cast_lt, Nat.cast_inj]
  decide

/-- Phase $1$ keeps arm $2$. -/
theorem survivorSet_xEx_two : survivorSet 3 12 xEx 2 = {2} := by
  change keep (phaseScore 3 12 (fun _ ↦ vEx) 1) (survivorSet 3 12 xEx 1) = {2}
  rw [phaseScore_const vEx 12 1 (by rw [phaseLength_one]; decide), survivorSet_xEx_one]
  simp only [keep, vEx, Nat.cast_lt, Nat.cast_inj]
  decide

/-- The survivor sets have $3$, $2$ and $1$ arms. -/
example : (survivorSet 3 12 xEx 1).card = 2 ∧ (survivorSet 3 12 xEx 2).card = 1 :=
  ⟨(card_survivorSet 3 12 xEx 1).trans rfl, (card_survivorSet 3 12 xEx 2).trans rfl⟩

/-- The recommendation is arm $2$. -/
theorem stackRecommendation_xEx : stackRecommendation 12 xEx = 2 := by
  have := survivorSet_numPhases 12 xEx
  rw [numPhases_three, survivorSet_xEx_two, Finset.singleton_inj] at this
  exact this.symm

/-- Arm $0$ is not recommended: it leaves the survivor sets in some phase $r < 2$. -/
example : ∃ r < numPhases 3, (0 : Fin 3) ∈ survivorSet 3 12 xEx r ∧
    (0 : Fin 3) ∉ survivorSet 3 12 xEx (r + 1) :=
  exists_phase_of_stackRecommendation_ne (by rw [stackRecommendation_xEx]; decide)

/-- Arm $1$ is eliminated in phase $0$: at least $\lceil 3 / 2 \rceil = 2$ other arms score at
least as much as it in phase $0$. -/
example : ∃ W : Finset (Fin 3), 2 ≤ W.card ∧
    ∀ j ∈ W, j ≠ 1 ∧ phaseScore 3 12 xEx 0 1 ≤ phaseScore 3 12 xEx 0 j :=
  exclusion_witness 12 0 xEx 1 (Finset.mem_univ _)
    (show (1 : Fin 3) ∉ survivorSet 3 12 xEx 1 by rw [survivorSet_xEx_one]; decide)

/-- Changing the stacks from sample $b_1 = 2$ on does not change the survivor set of phase $1$. -/
example : survivorSet 3 12 (fun s ↦ if s < 2 then vEx else fun _ ↦ 7) 1 = {0, 2} := by
  have hb : stackOffset 3 12 1 = 2 := by
    simp [stackOffset, phaseLength_zero]
  rw [← survivorSet_xEx_one]
  refine survivorSet_congr fun s hs ↦ ?_
  rw [hb] at hs
  simp [xEx, hs]

/-- Survival of arm $2$ in phase $1$ is a measurable event of the stacks. -/
example : MeasurableSet {x : ℕ → Fin 3 → ℝ | (2 : Fin 3) ∈ survivorSet 3 12 x 1} :=
  measurableSet_mem_survivorSet 12 1 2

/-- The recommendation for three arms and $T = 12$ is measurable in the stacks. -/
example : Measurable (stackRecommendation (k := 3) 12) := measurable_stackRecommendation 12

private theorem phaseStart_one : phaseStart 3 12 1 = 6 := by
  simp [phaseStart, phaseLength_zero, survivorCount]

private theorem stackOffset_one : stackOffset 3 12 1 = 2 := by
  simp [stackOffset, phaseLength_zero]

/-- Round $11 = P_1 + 1 \cdot t_1 + 2$ pulls the larger arm of $S_1 = \{0, 2\}$ and reads its
fresh sample numbered $b_1 + 2 = 4$. -/
example : stackArm 12 xEx 11 = nthSmallest ({0, 2} : Finset (Fin 3)) 1 ∧ stackPos 3 12 11 = 4 := by
  have h := stackArm_block 12 xEx (r := 1) (q := 1) (j := 2) (by rw [numPhases_three]; decide)
    (by decide) (by rw [phaseLength_one]; decide)
  rw [phaseStart_one, phaseLength_one, stackOffset_one, survivorSet_xEx_one] at h
  exact h

/-- Round $12$, after the budget, pulls the recommendation and reads its sample numbered
$b_2 = 5$. -/
example : stackArm 12 xEx 12 = 2 ∧ stackPos 3 12 12 = 5 := by
  have hb : budgetUsed 3 12 ≤ 12 := budgetUsed_le 3 12
  obtain ⟨h1, h2⟩ := stackArm_of_budgetUsed_le 12 xEx hb
  refine ⟨h1.trans stackRecommendation_xEx, h2.trans ?_⟩
  simp only [stackOffset, numPhases_three, phaseLength, sum_range_succ, sum_range_zero,
    budgetUsed, phaseStart]
  decide

/-- The arm of round $5$ is a measurable function of the history of five rounds. -/
example : Measurable (policyArm (k := 3) 12 5) := measurable_policyArm 12 5

/-- The recommendation of a history of $12$ rounds is measurable. -/
example : Measurable (histRecommendation (k := 3) 12 : History 3 12 → Fin 3) :=
  measurable_histRecommendation 12 12

/-- Round $11$ of the run of the policy on these stacks pulls the arm pulled by sequential
halving at round $11$ and reads its sample numbered $4$. -/
example : detRun (policyArm 12) xEx 12 ⟨11, by decide⟩ =
    (stackArm 12 xEx 11, xEx 4 (stackArm 12 xEx 11)) := by
  rw [detRun_policyArm_apply]
  have h := (stackArm_block 12 xEx (r := 1) (q := 1) (j := 2) (by rw [numPhases_three]; decide)
    (by decide) (by rw [phaseLength_one]; decide)).2
  rw [phaseStart_one, phaseLength_one, stackOffset_one] at h
  have h' : stackPos 3 12 11 = 4 := h
  simp only [h']

/-- The history of the policy on these stacks recommends arm $2$. -/
example : histRecommendation 12 (detRun (policyArm 12) xEx 12) = 2 :=
  (histRecommendation_detRun 12 xEx 12 (budgetUsed_le 3 12)).trans stackRecommendation_xEx

/-- The bandit whose arms $0, 1, 2$ pay $0, 0, 1$ surely. -/
noncomputable def lastArmPaysOne : StochasticBandit 3 where
  law i := Measure.dirac (vEx i)
  isProbabilityMeasure_law _ := inferInstance

/-- Under the canonical bandit model of the policy for $12$ rounds on this bandit, the law of
the recommendation of the history is the point mass at arm $2$. -/
example : (canonicalLaw lastArmPaysOne (policy 12) 12).map (histRecommendation 12) =
    Measure.dirac 2 := by
  rw [map_histRecommendation_canonicalLaw lastArmPaysOne 12 (budgetUsed_le 3 12)]
  have hpi : Measure.pi lastArmPaysOne.law = Measure.dirac vEx := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_dirac vEx
  rw [hpi, show (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac vEx) = Measure.dirac xEx from
    Measure.infinitePi_dirac (fun _ : ℕ ↦ vEx),
    Measure.map_dirac' (measurable_stackRecommendation 12), stackRecommendation_xEx]

end CSLibExtTest.MachineLearning.Bandit.SequentialHalving
