/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.CommittingToOneAnswer
import CSLibExt.MachineLearning.Bandit.Trajectory
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for committing to one answer

* A process with the conditional laws of the hypothesis: the law of the infinite trajectory of the
  canonical bandit model, with fixed rewards and the policy that draws each arm from the softmax of
  the logits after the earlier arms; every hypothesis of the theorems is proved for it.
* Two answers with rewards $1$ and $1/2$, no baseline, step $1$ and start logits $0$: with the
  weighted update the first two answers are both the worse one with probability $e/(2(1 + e))$, and
  the worse answer is drawn at every time with probability at least $e^{-q/(1 - q)}/2 > 1/10$,
  where $q = e^{-1/2}$; with a large weighted step the first answer is drawn at every time with
  probability close to $1$; with the plain update each answer is drawn at every time from any time
  on with probability $0$, and with probability one both answers are drawn infinitely often.
* Three answers with rewards $1, 2, 3$ and the baseline $5/2$: each worse answer locks with
  probability $0$, and the best answer locks with probability at least $e^{-2q/(1 - q)}/3$.
* Degenerate cases: one answer, where the lower bound is $1$; rewards $1$ and $0$ with no baseline,
  where a wrong answer changes no logit and locks with probability $0$ while the right answer locks
  with positive probability; the plain update with step $0$.
-/

open MeasureTheory ProbabilityTheory Finset Filter Real
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.CommittingToOneAnswer
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.VerifiableRewards.CommittingToOneAnswer

/-! ### A process that draws its answers from the softmax of its own logits -/

/-- The softmax of the logits `θ`, as a probability mass function on the answers. -/
noncomputable def softmaxPMF {k : ℕ} [NeZero k] (θ : Fin k → ℝ) : PMF (Fin k) :=
  PMF.ofFintype (fun c => ENNReal.ofReal (softmax θ c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => (softmax_pos θ c).le, sum_softmax,
      ENNReal.ofReal_one])

/-- The policy that draws each arm from the softmax of the logits after the earlier arms. -/
noncomputable def softmaxPolicy {k : ℕ} [NeZero k] (step : (Fin k → ℝ) → Fin k → Fin k → ℝ)
    (θ₀ : Fin k → ℝ) : Policy k where
  kernel t :=
    { toFun := fun h => (softmaxPMF ((List.ofFn fun s => (h s).1).foldl step θ₀)).toMeasure
      measurable' := (measurable_of_countable (fun g : Fin t → Fin k =>
          (softmaxPMF ((List.ofFn g).foldl step θ₀)).toMeasure)).comp
        (Measurable.of_eval fun s => (measurable_pi_apply s).fst) }
  isMarkovKernel_kernel t := ⟨fun h => by dsimp; infer_instance⟩

/-- Rewards that are the fixed numbers `r`. -/
noncomputable def fixedRewards {k : ℕ} (r : Fin k → ℝ) : StochasticBandit k :=
  ⟨fun k => Measure.dirac (r k), fun _ => inferInstance⟩

/-- The answers of an infinite trajectory are its arms. -/
def answers {k : ℕ} (t : ℕ) (ω : Trajectory k) : Fin k := (ω t).1

/-- The answers of an infinite trajectory are measurable. -/
theorem measurable_answers {k : ℕ} (t : ℕ) : Measurable (answers (k := k) t) :=
  (measurable_pi_apply t).fst

-- The event that the first arms of a history form a given list is measurable.
private theorem measurableSet_arms {k m : ℕ} (L : List (Fin k)) :
    MeasurableSet {h : History k m | List.ofFn (fun s => (h s).1) = L} :=
  ((Set.to_countable _).measurableSet :
    MeasurableSet {g : Fin m → Fin k | List.ofFn g = L}).preimage
      (Measurable.of_eval fun s => (measurable_pi_apply s).fst)

-- The law of the first arms under the trajectory law is that of the canonical model.
private theorem trajectoryLaw_arms {k : ℕ} (ν : StochasticBandit k) (pol : Policy k) (m : ℕ)
    (L : List (Fin k)) :
    (trajectoryLaw ν pol).real {ω | List.ofFn (fun t : Fin m => answers t ω) = L} =
      (canonicalLaw ν pol m).real {h : History k m | List.ofFn (fun s => (h s).1) = L} := by
  rw [← map_prefix_trajectoryLaw ν pol m, map_measureReal_apply (Trajectory.measurable_prefix m)
    (measurableSet_arms L)]
  rfl

/-- **The canonical model of the softmax policy draws its answers from the softmax of its own
logits.** -/
theorem trajectory_law_draws_from_softmax {k : ℕ} [NeZero k] (ν : StochasticBandit k)
    (step : (Fin k → ℝ) → Fin k → Fin k → ℝ) (θ₀ : Fin k → ℝ) :
    DrawsFromSoftmax (trajectoryLaw ν (softmaxPolicy step θ₀)) answers step θ₀ := by
  intro l c
  set n := l.length
  set pol := softmaxPolicy step θ₀
  rw [trajectoryLaw_arms, trajectoryLaw_arms]
  have hjoint := map_take_action_canonicalLaw ν pol (n := n + 1) (Fin.last n)
  have hpre : {h : History k (n + 1) | List.ofFn (fun s => (h s).1) = l ++ [c]} =
      (fun h : History k (n + 1) => (Fin.take n (Fin.last n).isLt.le h, (h (Fin.last n)).1)) ⁻¹'
        ({h : History k n | List.ofFn (fun s => (h s).1) = l} ×ˢ {c}) := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
    rw [List.ofFn_succ_last]
    constructor
    · intro hh
      obtain ⟨h1, h2⟩ := List.append_inj hh (by simp [n])
      refine ⟨?_, by simpa using h2⟩
      rw [← h1]
      rfl
    · rintro ⟨h1, h2⟩
      rw [← h2, ← h1]
      rfl
  have hmeas : Measurable (fun h : History k (n + 1) =>
      (Fin.take n (Fin.last n).isLt.le h, (h (Fin.last n)).1)) :=
    (History.measurable_take _ _).prodMk (measurable_pi_apply _).fst
  rw [measureReal_def, measureReal_def, hpre, ← Measure.map_apply hmeas
    ((measurableSet_arms l).prod (measurableSet_singleton c))]
  change ((canonicalLaw ν pol (n + 1)).map (fun h : History k (n + 1) =>
      (Fin.take (Fin.last n : ℕ) (Fin.last n).isLt.le h, (h (Fin.last n)).1))
      ({h : History k n | List.ofFn (fun s => (h s).1) = l} ×ˢ {c})).toReal = _
  rw [hjoint]
  change ((canonicalLaw ν pol n ⊗ₘ pol.kernel n)
      ({h : History k n | List.ofFn (fun s => (h s).1) = l} ×ˢ {c})).toReal = _
  rw [Measure.compProd_apply_prod (measurableSet_arms l) (measurableSet_singleton c)]
  have hconst : ∀ h ∈ {h : History k n | List.ofFn (fun s => (h s).1) = l},
      pol.kernel n h {c} = ENNReal.ofReal (softmax (l.foldl step θ₀) c) := by
    intro h hh
    change (softmaxPMF ((List.ofFn fun s => (h s).1).foldl step θ₀)).toMeasure {c} = _
    rw [show List.ofFn (fun s => (h s).1) = l from hh,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
    rfl
  rw [setLIntegral_congr_fun (measurableSet_arms l) hconst, setLIntegral_const,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (softmax_pos _ _).le, mul_comm]

/-! ### Two answers with rewards `1` and `1/2`, no baseline, step `1`, start logits `0` -/

/-- The rewards `1` and `1/2` of two answers. -/
noncomputable def twoRewards : Fin 2 → ℝ := ![1, 1 / 2]

/-- The law of the answers of the weighted update with rewards `1` and `1/2`. -/
noncomputable abbrev weightedTwo : Measure (Trajectory 2) :=
  trajectoryLaw (fixedRewards twoRewards) (softmaxPolicy (weightedStep twoRewards 0 1) 0)

/-- The law of the answers of the plain update with rewards `1` and `1/2`. -/
noncomputable abbrev plainTwo : Measure (Trajectory 2) :=
  trajectoryLaw (fixedRewards twoRewards) (softmaxPolicy (plainStep twoRewards 0 1) 0)

private theorem softmax_zero_two (c : Fin 2) : softmax (0 : Fin 2 → ℝ) c = 1 / 2 := by
  simp [softmax]

/-- **With the weighted update, the first two answers are both the worse one with probability
$e/(2(1 + e))$.** -/
theorem weighted_two_first_answers :
    weightedTwo.real {ω | ∀ t < 2, answers t ω = 1} = exp 1 / (2 * (1 + exp 1)) := by
  rw [(same_answer_probability measurable_answers
    (trajectory_law_draws_from_softmax (fixedRewards twoRewards)
      (weightedStep twoRewards 0 1) 0) 1).1 2]
  have hstep : weightedStep twoRewards 0 1 0 1 = ![0, 1] := by
    funext c
    fin_cases c <;> simp [weightedStep, softmax_zero_two, twoRewards, Function.update]
  simp only [prod_range_succ, range_zero, prod_empty, one_mul, Function.iterate_zero, id_eq,
    Function.iterate_one, hstep, softmax_zero_two]
  simp only [softmax, Fin.sum_univ_two]
  norm_num
  field_simp

-- Numerical facts on `q = e^{-1/2}`.
private theorem q_facts :
    exp (-(1 / 2 : ℝ)) / (1 - exp (-(1 / 2))) ≤ 1.5416 ∧ exp (1.5416 : ℝ) < 5 := by
  have hy := exp_pos (1 / 2 : ℝ)
  have hyy : exp (1 / 2 : ℝ) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have hylo : 1.6487 < exp (1 / 2 : ℝ) := by nlinarith
  have hyhi : exp (1 / 2 : ℝ) < 1.6488 := by nlinarith
  refine ⟨?_, ?_⟩
  · have hx : exp (-(1 / 2 : ℝ)) / (1 - exp (-(1 / 2))) = 1 / (exp (1 / 2) - 1) := by
      rw [exp_neg]
      have : exp (1 / 2 : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hx, div_le_iff₀ (by linarith)]
    nlinarith
  · have hsplit : exp (1.5416 : ℝ) = exp 1 * exp (1 / 2) * exp 0.0416 := by
      rw [← exp_add, ← exp_add]; norm_num
    have h3 := exp_bound_div_one_sub_of_interval' (x := (0.0416 : ℝ)) (by norm_num) (by norm_num)
    rw [hsplit]
    calc exp 1 * exp (1 / 2) * exp 0.0416 < 2.7182818286 * 1.6488 * (1 / (1 - 0.0416)) := by
          gcongr
      _ < 5 := by norm_num

/-- **With the weighted update, rewards $1$ and $1/2$, no baseline, step $1$ and start logits $0$,
the worse answer is drawn at every time with probability at least $e^{-q/(1 - q)}/2 > 1/10$, where
$q = e^{-1/2}$.** -/
theorem worse_answer_forever :
    exp (-(exp (-(1 / 2 : ℝ)) / (1 - exp (-(1 / 2))))) / 2 ≤
        weightedTwo.real {ω | ∀ t, answers t ω = 1} ∧
      1 / 10 < weightedTwo.real {ω | ∀ t, answers t ω = 1} := by
  have h := (weighted_update_commits measurable_answers
    (trajectory_law_draws_from_softmax (fixedRewards twoRewards)
      (weightedStep twoRewards 0 1) 0) one_pos (a := 1)
    (by norm_num [twoRewards])).1
  have hC : ∑ c ∈ univ.erase (1 : Fin 2), exp ((0 : Fin 2 → ℝ) c - (0 : Fin 2 → ℝ) 1) = 1 := by
    simp
  have hr : (1 : ℝ) * (twoRewards 1 - 0) = 1 / 2 := by norm_num [twoRewards]
  rw [hC, hr, softmax_zero_two, one_mul] at h
  have hbound : exp (-(exp (-(1 / 2 : ℝ)) / (1 - exp (-(1 / 2))))) / 2 ≤
      weightedTwo.real {ω | ∀ t, answers t ω = 1} := by
    calc exp (-(exp (-(1 / 2 : ℝ)) / (1 - exp (-(1 / 2))))) / 2
        = 1 / 2 * exp (-(exp (-(1 / 2 : ℝ)) / (1 - exp (-(1 / 2))))) := by ring
      _ ≤ _ := h
  refine ⟨hbound, lt_of_lt_of_le ?_ hbound⟩
  obtain ⟨hx, h5⟩ := q_facts
  have : exp (-(1.5416 : ℝ)) ≤ exp (-(exp (-(1 / 2 : ℝ)) / (1 - exp (-(1 / 2))))) :=
    exp_le_exp.2 (by linarith)
  have h6 : 1 / 5 < exp (-(1.5416 : ℝ)) := by
    rw [exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (exp_pos _) h5
  linarith

/-- **With the plain update and rewards $1$ and $1/2$, each answer is drawn at every time from $T$
on with probability $0$, and with probability one both answers are drawn infinitely often.** -/
theorem plain_two_answers (a : Fin 2) (T : ℕ) :
    plainTwo.real {ω | ∀ t ≥ T, answers t ω = a} = 0 ∧
      ∀ᵐ ω ∂plainTwo, (∃ᶠ t in atTop, answers t ω = 0) ∧ ∃ᶠ t in atTop, answers t ω = 1 := by
  have h := plain_update_never_commits (trajectory_law_draws_from_softmax (fixedRewards twoRewards)
    (plainStep twoRewards 0 1) 0)
  refine ⟨h.1 a T, h.2.mono fun ω ⟨c, d, hcd, hc, hd⟩ => ?_⟩
  fin_cases c <;> fin_cases d
  · exact absurd rfl hcd
  · exact ⟨hc, hd⟩
  · exact ⟨hd, hc⟩
  · exact absurd rfl hcd

/-- **With the weighted update, rewards $1$ and $1/2$ and no baseline, for every $\varepsilon > 0$
there is a step $\eta_0$ such that, for every step $\eta \ge \eta_0$, the first answer is drawn at
every time with probability at least $1 - \varepsilon$.** -/
theorem large_step_first_answer {ε : ℝ} (hε : 0 < ε) : ∃ η₀, ∀ η ≥ η₀,
    1 - ε ≤ (trajectoryLaw (fixedRewards twoRewards)
      (softmaxPolicy (weightedStep twoRewards 0 η) 0)).real
        {ω | ∀ t, answers t ω = answers 0 ω} := by
  obtain ⟨η₀, h⟩ := (weighted_update_large_step (Ω := Trajectory 2) twoRewards 0 0).2
    (fun a => by fin_cases a <;> norm_num [twoRewards]) ε hε
  exact ⟨η₀, fun η hη => h η hη _ _ measurable_answers (trajectory_law_draws_from_softmax _ _ _)⟩

/-! ### Three answers and a baseline between the two best rewards -/

/-- The rewards `1`, `2` and `3` of three answers. -/
noncomputable def threeRewards : Fin 3 → ℝ := ![1, 2, 3]

/-- The law of the answers of the weighted update with rewards `1`, `2`, `3` and baseline `5/2`. -/
noncomputable abbrev weightedThree : Measure (Trajectory 3) :=
  trajectoryLaw (fixedRewards threeRewards) (softmaxPolicy (weightedStep threeRewards (5 / 2) 1) 0)

/-- **With the weighted update, rewards $1, 2, 3$ and the baseline $5/2$ between the two best
rewards, neither of the two worse answers is drawn at every time from $T$ on, except with
probability $0$, while the best answer is drawn at every time with probability at least
$e^{-2q/(1 - q)}/3 > 0$, where $q = e^{-1/2}$.** -/
theorem only_best_answer_locks (T : ℕ) :
    weightedThree.real {ω | ∀ t ≥ T, answers t ω = 0} = 0 ∧
      weightedThree.real {ω | ∀ t ≥ T, answers t ω = 1} = 0 ∧
      exp (-(2 * exp (-(1 / 2 : ℝ)) / (1 - exp (-(1 / 2))))) / 3 ≤
        weightedThree.real {ω | ∀ t, answers t ω = 2} ∧
      0 < weightedThree.real {ω | ∀ t, answers t ω = 2} := by
  have hP := trajectory_law_draws_from_softmax (fixedRewards threeRewards)
    (weightedStep threeRewards (5 / 2) 1) 0
  have h2 := weighted_update_commits measurable_answers hP one_pos (a := 2)
    (by norm_num [threeRewards])
  have hC : ∑ c ∈ univ.erase (2 : Fin 3), exp ((0 : Fin 3 → ℝ) c - (0 : Fin 3 → ℝ) 2) = 2 := by
    simp
  have hr : (1 : ℝ) * (threeRewards 2 - 5 / 2) = 1 / 2 := by norm_num [threeRewards]
  have hs : softmax (0 : Fin 3 → ℝ) 2 = 1 / 3 := by simp [softmax]
  rw [hC, hr, hs] at h2
  refine ⟨weighted_update_below_baseline hP zero_le_one (by norm_num [threeRewards]) T,
    weighted_update_below_baseline hP zero_le_one (by norm_num [threeRewards]) T, ?_, h2.2.1⟩
  have := h2.1
  rw [one_div_mul_eq_div] at this
  exact this

/-! ### Degenerate cases -/

/-- The law of the answers of the weighted update with one answer of reward `1`. -/
noncomputable abbrev weightedOne : Measure (Trajectory 1) :=
  trajectoryLaw (fixedRewards ![1]) (softmaxPolicy (weightedStep ![1] 0 1) 0)

/-- **With one answer of reward $1$, no baseline, step $1$ and start logits $0$, the lower bound of
the weighted update is $1$: the only answer is drawn at every time with probability $1$.** -/
theorem one_answer : weightedOne.real {ω | ∀ t, answers t ω = 0} = 1 := by
  have h := (weighted_update_commits measurable_answers
    (trajectory_law_draws_from_softmax (fixedRewards ![1]) (weightedStep ![1] 0 1) 0) one_pos
    (a := 0) (by norm_num)).1
  have hs : softmax (0 : Fin 1 → ℝ) 0 = 1 := by simp [softmax]
  have hC : ∑ c ∈ univ.erase (0 : Fin 1), exp ((0 : Fin 1 → ℝ) c - (0 : Fin 1 → ℝ) 0) = 0 := by
    simp
  rw [hs, hC] at h
  simp only [zero_mul, zero_div, neg_zero, exp_zero, mul_one] at h
  exact le_antisymm measureReal_le_one h

/-- The rewards `1` (right) and `0` (wrong) of two answers. -/
noncomputable def rightWrong : Fin 2 → ℝ := ![1, 0]

/-- The law of the answers of the weighted update with rewards `1` and `0` and no baseline. -/
noncomputable abbrev weightedRightWrong : Measure (Trajectory 2) :=
  trajectoryLaw (fixedRewards rightWrong) (softmaxPolicy (weightedStep rightWrong 0 1) 0)

/-- **With rewards $1$ (right) and $0$ (wrong), no baseline, step $1$ and start logits $0$, the
weighted update after the wrong answer leaves every logit unchanged, the wrong answer, whose reward
equals the baseline, is drawn at every time from $T$ on with probability $0$, for every $T$, and the
right answer is drawn at every time with positive probability.** -/
theorem right_or_wrong_rewards (T : ℕ) :
    (∀ θ : Fin 2 → ℝ, weightedStep rightWrong 0 1 θ 1 = θ) ∧
      weightedRightWrong.real {ω | ∀ t ≥ T, answers t ω = 1} = 0 ∧
      0 < weightedRightWrong.real {ω | ∀ t, answers t ω = 0} := by
  have hP := trajectory_law_draws_from_softmax (fixedRewards rightWrong)
    (weightedStep rightWrong 0 1) 0
  refine ⟨fun θ => ?_, weighted_update_below_baseline hP zero_le_one
    (by norm_num [rightWrong]) T,
    (weighted_update_commits measurable_answers hP one_pos (a := 0)
      (by norm_num [rightWrong])).2.1⟩
  simp [weightedStep, rightWrong]

/-- The law of the answers of the plain update with step `0`. -/
noncomputable abbrev plainZeroStep : Measure (Trajectory 2) :=
  trajectoryLaw (fixedRewards twoRewards) (softmaxPolicy (plainStep twoRewards 0 0) 0)

/-- **With the plain update of step $0$, which leaves every logit unchanged, each of two answers is
drawn at every time from $T$ on with probability $0$, for every $T$.** -/
theorem plain_zero_step (a : Fin 2) (T : ℕ) :
    (∀ θ : Fin 2 → ℝ, ∀ c, plainStep twoRewards 0 0 θ c = θ) ∧
      plainZeroStep.real {ω | ∀ t ≥ T, answers t ω = a} = 0 := by
  refine ⟨fun θ c => ?_, (plain_update_never_commits (trajectory_law_draws_from_softmax
    (fixedRewards twoRewards) (plainStep twoRewards 0 0) 0)).1 a T⟩
  funext c'
  simp [plainStep]

end CSLibExtTest.MachineLearning.VerifiableRewards.CommittingToOneAnswer
