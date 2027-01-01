/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.SolvedProblemNoise
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for sampled policy gradient on a solved problem

* For two answers with equal logits, drawing the first one moves the logit gap by $\eta (1 - b)$.
* With the baseline $b = 1$ the logits never move.
* A process with every hypothesis: two answers, step $1$, no baseline, initial logits $0$; the
  answer of round $t$ is drawn from the current softmax policy given the past, by the
  Ionescu-Tulcea construction. Almost surely the policy comes arbitrarily close to each answer
  infinitely often.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory Preorder
open Cslib.MachineLearning.VerifiableRewards.SolvedProblemNoise

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SolvedProblemNoise

/-- **One step from equal logits.** With two answers of equal logits, sampling the first one
moves the logit gap from $0$ to $\eta (1 - b)$. -/
theorem one_step_gap (η b : ℝ) :
    logits η b 0 (fun _ => (0 : Fin 2)) 1 0 - logits η b 0 (fun _ => (0 : Fin 2)) 1 1 =
      η * (1 - b) := by
  have h : softmax (0 : Fin 2 → ℝ) 0 = softmax (0 : Fin 2 → ℝ) 1 := by simp [softmax]
  simp only [logits, Pi.zero_apply, zero_add, ↓reduceIte, Fin.isValue, zero_ne_one, h]
  ring

/-- **The baseline equal to the success rate.** With $b = 1$, the logits never move. -/
theorem baseline_one (η : ℝ) (θ₀ : Fin 3 → ℝ) (A : ℕ → Fin 3) (t : ℕ) :
    logits η 1 θ₀ A t = θ₀ :=
  logits_eq_of_step_mul_eq_zero (by simp) θ₀ A t

/-! ### A process with every hypothesis -/

/-- The answers recorded in a history of the first `n` rounds (the coordinate `0` is unused). -/
def histAnswers (n : ℕ) (h : Π _i : Iic n, Fin 2) : ℕ → Fin 2 :=
  fun s => if hs : s + 1 ≤ n then h ⟨s + 1, mem_Iic.2 hs⟩ else 0

/-- The logits only depend on the answers already drawn. -/
theorem logits_congr {η b : ℝ} {θ₀ : Fin 2 → ℝ} {A A' : ℕ → Fin 2} {t : ℕ}
    (h : ∀ s < t, A s = A' s) : logits η b θ₀ A t = logits η b θ₀ A' t := by
  suffices ∀ n ≤ t, logits η b θ₀ A n = logits η b θ₀ A' n from this t le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (by omega)
    funext y
    simp only [logits, e, h n (by omega)]

/-- The softmax law as a probability mass function. -/
noncomputable def softmaxPMF (θ : Fin 2 → ℝ) : PMF (Fin 2) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (softmax θ y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => (softmax_pos θ y).le, sum_softmax,
      ENNReal.ofReal_one])

/-- The law of the next answer given the history: the softmax of the current logits, for step
`1`, no baseline and initial logits `0`. -/
noncomputable def nextAnswer (n : ℕ) :
    Kernel (Π _i : Iic n, Fin 2) (Fin 2) where
  toFun h := (softmaxPMF (logits 1 0 0 (histAnswers n h) n)).toMeasure
  measurable' := measurable_of_countable _

instance (n : ℕ) : IsMarkovKernel (nextAnswer n) :=
  ⟨fun _ => PMF.toMeasure.isProbabilityMeasure _⟩

/-- The law of the whole sequence, from an arbitrary initial coordinate. -/
noncomputable def answerLaw : Measure (ℕ → Fin 2) :=
  Kernel.traj (X := fun _ => Fin 2) nextAnswer 0 (fun _ => 0)

instance : IsProbabilityMeasure answerLaw := by
  unfold answerLaw
  infer_instance

/-- **Sampled policy gradient on a solved problem never settles.** For the process above, almost
surely, for every $\delta > 0$, the probability of the first answer exceeds $1 - \delta$
infinitely often and falls below $\delta$ infinitely often. -/
theorem process_never_settles :
    ∀ᵐ ω ∂answerLaw, ∀ δ > 0,
      (∃ᶠ t in atTop, 1 - δ < softmax (logits 1 0 0 (fun s => ω (s + 1)) t) 0) ∧
      (∃ᶠ t in atTop, softmax (logits 1 0 0 (fun s => ω (s + 1)) t) 0 < δ) := by
  refine two_answers_never_settle (ℱ := Filtration.piLE (X := fun _ => Fin 2))
    (A := fun t ω => ω (t + 1)) (zero_ne_one) (fun y => by fin_cases y <;> simp)
    (by norm_num) (fun t => ?_) (fun t y => ?_)
  · exact (measurable_pi_apply (⟨t + 1, Set.mem_Iic.2 le_rfl⟩ : Set.Iic (t + 1))).comp
      (comap_measurable (restrictLe (t + 1)))
  · have hms : MeasurableSet {ω : ℕ → Fin 2 | ω (t + 1) = y} :=
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    have hint : Integrable (((fun ω : ℕ → Fin 2 => ω (t + 1)) ⁻¹' {y}).indicator
        (1 : (ℕ → Fin 2) → ℝ)) answerLaw := (integrable_const 1).indicator hms
    unfold answerLaw at hint ⊢
    filter_upwards [Kernel.condExp_traj (Nat.zero_le t) hint] with ω hω
    have hmap : (Kernel.traj (X := fun _ => Fin 2) nextAnswer t (frestrictLe t ω)).map
        (fun x => x (t + 1)) = nextAnswer t (frestrictLe t ω) := by
      rw [← Kernel.map_apply _ (measurable_pi_apply _), Kernel.map_traj_succ_self]
    have hms' : MeasurableSet ((fun ω : ℕ → Fin 2 => ω (t + 1)) ⁻¹' {y}) := hms
    have hval : Kernel.traj (X := fun _ => Fin 2) nextAnswer t (frestrictLe t ω)
        ((fun ω : ℕ → Fin 2 => ω (t + 1)) ⁻¹' {y}) = nextAnswer t (frestrictLe t ω) {y} := by
      rw [← hmap]
      exact (Measure.map_apply (measurable_pi_apply (t + 1)) (measurableSet_singleton y)).symm
    rw [hω, integral_indicator_one hms', measureReal_def, hval]
    simp only [nextAnswer, Kernel.coe_mk]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), softmaxPMF,
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (softmax_pos _ _).le]
    rw [logits_congr (A' := fun s => ω (s + 1)) fun s hs => ?_]
    simp only [histAnswers, show s + 1 ≤ t by omega, ↓reduceDIte]
    rfl

end CSLibExtTest.MachineLearning.VerifiableRewards.SolvedProblemNoise
