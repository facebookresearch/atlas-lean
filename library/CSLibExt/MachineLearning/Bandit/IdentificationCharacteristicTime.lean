/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.StoppedChangeOfMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.Real.ENatENNReal
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import MathlibExt.InformationTheory.BinaryTestingSeparation

/-!
# Characteristic time of fixed-confidence best-arm identification

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Theorem 1 (PDF p. 3) and equation (1) (PDF p. 4).
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.InformationTheory (binaryRelativeEntropy binaryRelativeEntropy_le_of_separated)
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- **Characteristic time for identifying a winner.** In a parameterized class of bandits with a
specified unique best arm for each parameter, let $D_a(\mu,\lambda)$ be the divergence for arm
$a$ and let $\operatorname{Alt}(\mu)$ contain exactly the parameters with a different winner.
The characteristic time is the reciprocal of the supremum over probability vectors $w$ on the
arms of the infimum over alternatives of $\sum_a w_a D_a(\mu,\lambda)$. The reciprocal is in
the extended nonnegative reals: an empty set of alternatives has infimum $+\infty$.
This represents the source’s reciprocal information rate for the supplied class and divergence.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
equation (1), p. 4 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
noncomputable def identificationCharacteristicTime {Θ : Type*} (winner : Θ → Fin k)
    (divergence : Θ → Θ → Fin k → ℝ≥0∞) (μ : Θ) : ℝ≥0∞ :=
  (⨆ w : PMF (Fin k), ⨅ l : {l : Θ // winner l ≠ winner μ}, ∑ a, w a * divergence μ l a)⁻¹

private theorem floor_of_all_alternatives {Θ : Type*} (winner : Θ → Fin k)
    (D : Θ → Θ → Fin k → ℝ≥0∞) (μ : Θ) (c : Fin k → ℝ≥0∞) (b T : ℝ≥0∞)
    (hsum : ∑ a, c a = T) (h : ∀ l, winner l ≠ winner μ → b ≤ ∑ a, c a * D μ l a) :
    identificationCharacteristicTime winner D μ * b ≤ T := by
  classical
  let Alt := {l : Θ // winner l ≠ winner μ}
  by_cases ht : T = ∞
  · simp [ht]
  by_cases h0 : T = 0
  · have hc (a) : c a = 0 := nonpos_iff_eq_zero.mp ((single_le_sum (f := c)
        (fun _ _ ↦ bot_le) (mem_univ a)).trans_eq (hsum.trans h0))
    by_cases ha : Nonempty Alt
    · obtain ⟨l⟩ := ha
      have hb : b = 0 := by simpa [hc] using h l.val l.property
      simp [hb]
    · let : IsEmpty Alt := not_nonempty_iff.mp ha
      let : Nonempty (Fin k) := ⟨winner μ⟩
      change (⨆ w : PMF (Fin k), ⨅ l : Alt, ∑ a, w a * D μ l.val a)⁻¹ * b ≤ T
      simp
  let w := PMF.ofFintype (fun a ↦ c a / T) (by
    simp_rw [div_eq_mul_inv, ← sum_mul, hsum, ENNReal.mul_inv_cancel h0 ht])
  let rate := ⨆ v : PMF (Fin k), ⨅ l : Alt, ∑ a, v a * D μ l.val a
  have lower : b / T ≤ rate := by
    refine le_trans (le_iInf fun l : Alt ↦ ?_) (le_iSup (fun v : PMF (Fin k) ↦
      ⨅ l : Alt, ∑ a, v a * D μ l.val a) w)
    refine ENNReal.div_le_of_le_mul' ((h l.val l.property).trans_eq ?_)
    rw [mul_sum]
    apply sum_congr rfl; intro a _
    change c a * _ = T * (c a / T * _)
    rw [← mul_assoc, mul_comm T, ENNReal.div_mul_cancel h0 ht]
  have hb : b ≤ rate * T := (ENNReal.div_le_iff_le_mul (.inl h0) (.inl ht)).1 lower
  change rate⁻¹ * b ≤ T
  simpa [div_eq_mul_inv, mul_comm] using ENNReal.div_le_of_le_mul' hb

/-- **Separated Bernoulli bandit instance.** Each of $k$ arms has an interior Bernoulli success
probability. One specified arm has strictly larger mean than every other arm.
This is the Bernoulli specialization of the parameter class with a unique optimum.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 2.1, p. 3 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
structure BernoulliIdentificationInstance (k : ℕ) where
  /-- The success probability of each arm. -/
  prob : Fin k → unitInterval
  /-- Every success probability lies strictly between zero and one. -/
  interior : ∀ a, 0 < (prob a : ℝ) ∧ (prob a : ℝ) < 1
  /-- Index of the unique arm of largest success probability. -/
  best : Fin k
  /-- All other arms have strictly smaller success probability. -/
  uniqueBest : ∀ a, a ≠ best → prob a < prob best

namespace BernoulliIdentificationInstance

/-- The real-reward bandit for a Bernoulli instance, paying one for success and zero otherwise.
This realizes each success probability as a reward law on the real line.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 2.1, p. 3 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
noncomputable def bandit (μ : BernoulliIdentificationInstance k) : StochasticBandit k where
  law a := bernoulliMeasure 1 0 (μ.prob a)
  isProbabilityMeasure_law _ := inferInstance

/-- **Mean of a Bernoulli reward arm.** On each arm, the expectation of its zero-or-one reward
is its success probability.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 2.1, p. 3 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
lemma mean_bandit (μ : BernoulliIdentificationInstance k) (a : Fin k) :
    μ.bandit.mean a = (μ.prob a : ℝ) := by
  simp [StochasticBandit.mean, bandit, integral_bernoulliMeasure]

/-- **Bernoulli identification characteristic time.** For an instance $\mu$ with success
probabilities $\mu_a$, this is the characteristic time with arm divergence
$D_a(\mu,\lambda)=d(\mu_a,\lambda_a)$, the relative entropy of the Bernoulli law with success
probability $\mu_a$ with respect to the one with success probability $\lambda_a$. The
alternatives $\lambda$ range over all interior Bernoulli instances with a different unique winner.
The sampling weights range over probability vectors on the arms.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
equation (1), p. 4 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
This specializes the arm divergence to Bernoulli laws. -/
noncomputable def characteristicTime (μ : BernoulliIdentificationInstance k) : ℝ≥0∞ :=
  identificationCharacteristicTime best (fun u v a ↦ binaryRelativeEntropy (u.prob a) (v.prob a)) μ

private lemma reward_kl_le (μ alt : BernoulliIdentificationInstance k) (a : Fin k) :
    InformationTheory.klDiv (μ.bandit.law a) (alt.bandit.law a) ≤
      binaryRelativeEntropy (μ.prob a) (alt.prob a) := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  simpa [bandit, f, map_bernoulliMeasure', binaryRelativeEntropy] using
    InformationTheory.klDiv_map_le (bernoulliMeasure true false (μ.prob a))
      (bernoulliMeasure true false (alt.prob a)) (measurable_of_countable f)

end BernoulliIdentificationInstance

/-- **Uniformly correct identification procedure.** At a fixed risk level $\delta$, the same
sampling policy, stopping time and stopped-data-measurable recommendation are used on every
interior Bernoulli instance with a unique best arm. On each such instance the procedure stops
almost surely and recommends a different arm from the best with probability at most $\delta$.
This represents fixed-confidence correctness; the risk and procedure do not depend on the instance.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Section 2.1, p. 3 of the publisher PDF.
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf). -/
structure IsCorrectBernoulliIdentification (π : Policy k) (τ : Trajectory k → WithTop ℕ)
    (recommend : Trajectory k → Fin k) (δ : unitInterval) : Prop where
  /-- The stopping rule observes only the arm–reward history. -/
  stopping : IsStoppingTime (observationFiltration k) τ
  /-- The recommendation is measurable when the rule stops. -/
  observed : Measurable[stopping.measurableSpace] recommend
  /-- The rule stops almost surely on each instance in the parameter class. -/
  finite : ∀ μ : BernoulliIdentificationInstance k, ∀ᵐ ω ∂trajectoryLaw μ.bandit π, τ ω ≠ ⊤
  /-- On every instance the probability of recommending a nonwinner is at most the risk. -/
  error : ∀ μ : BernoulliIdentificationInstance k,
    (trajectoryLaw μ.bandit π).real {ω | recommend ω ≠ μ.best} ≤ (δ : ℝ)

-- The stopped count of an arm is measurable when the stopping rule is a stopping time.
lemma measurable_stoppedPullCount {τ : Trajectory k → WithTop ℕ}
    (hτ : IsStoppingTime (observationFiltration k) τ) (a : Fin k) :
    Measurable (stoppedPullCount τ a) := by
  unfold stoppedPullCount
  have m (j : ℕ) : MeasurableSet {w : Trajectory k | (j : WithTop ℕ) < τ w ∧ (w j).1 = a} :=
    ((observationFiltration k).le j _ (hτ.measurableSet_gt j)).inter
      ((measurable_pi_apply j).fst (measurableSet_singleton a))
  fun_prop (disch := apply m)

-- The expected stopping time is the sum of the expected stopped counts of the arms.
lemma lintegral_eq_sum_stoppedPullCount (ν : StochasticBandit k) (π : Policy k)
    {τ : Trajectory k → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration k) τ)
    (hfin : ∀ᵐ ω ∂trajectoryLaw ν π, τ ω ≠ ⊤) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw ν π =
      ∑ a, ∫⁻ ω, stoppedPullCount τ a ω ∂trajectoryLaw ν π := by
  rw [← lintegral_finsetSum _ (fun a _ ↦ measurable_stoppedPullCount hτ a)]
  refine lintegral_congr_ae ?_
  filter_upwards [hfin] with ω hw
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hw
  simp_rw [stoppedPullCount_of_eq hn.symm]
  rw [← Nat.cast_sum, sum_pullCount, ← hn]
  rfl

/-- **Bernoulli fixed-confidence sample floor.** Let every arm have an interior success
probability and let one arm have strictly largest mean. Suppose the same sampling policy,
stopping rule $\tau$ and recommendation are $\delta$-correct on every such instance, where
$0<\delta<1/2$. Then the expected number of samples on the specified instance $\mu$ is at least
$T^*(\mu)d(\delta,1-\delta)$, with $T^*$ the Bernoulli identification characteristic time and
$d$ binary relative entropy in nats. Infinite expected sample sizes are included.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027,
Theorem 1 (PDF p. 3) and equation (1) (PDF p. 4).
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf).
The source states the bound for $0<\delta<1$ for sampling rules that are functions of past
observations (Section 1, PDF p. 1); this theorem allows randomized policies and is stated for
$0<\delta<1/2$. -/
theorem characteristicTime_mul_binaryRelativeEntropy_le_expectedStop [NeZero k]
    (μ : BernoulliIdentificationInstance k) {π : Policy k} {τ : Trajectory k → WithTop ℕ}
    {recommend : Trajectory k → Fin k} {δ : unitInterval}
    (ok : IsCorrectBernoulliIdentification π τ recommend δ) (h0 : 0 < (δ : ℝ))
    (hhalf : (δ : ℝ) < 1 / 2) :
    μ.characteristicTime * binaryRelativeEntropy δ (unitInterval.symm δ) ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw μ.bandit π := by
  classical
  let P := trajectoryLaw μ.bandit π
  let c (a : Fin k) := ∫⁻ ω, stoppedPullCount τ a ω ∂P
  apply floor_of_all_alternatives _ _ μ c
  · exact (lintegral_eq_sum_stoppedPullCount μ.bandit π ok.stopping (ok.finite μ)).symm
  · intro l hl
    let Q := trajectoryLaw l.bandit π
    let E := {ω | recommend ω ≠ μ.best}
    have mE : MeasurableSet[ok.stopping.measurableSpace] E :=
      (ok.observed (measurableSet_singleton μ.best)).compl
    have hp : (⟨P.real E, by simp [P]⟩ : unitInterval) ≤ δ := ok.error μ
    have hq : unitInterval.symm δ ≤ (⟨Q.real E, by simp [Q]⟩ : unitInterval) := by
      have me : MeasurableSet {ω | recommend ω = l.best} :=
        ok.stopping.measurableSpace_le _ (ok.observed (measurableSet_singleton l.best))
      have e := ok.error l
      have e' : Q.real ({ω | recommend ω = l.best}ᶜ) ≤ (δ : ℝ) := e
      rw [measureReal_compl me] at e'
      have sub : {ω | recommend ω = l.best} ⊆ E := fun w hw eq ↦ hl (hw.symm.trans eq)
      change 1 - (δ : ℝ) ≤ Q.real E
      have hb := measureReal_mono (μ := Q) sub
      simp only [probReal_univ] at e'; linarith
    refine (binaryRelativeEntropy_le_of_separated h0 hhalf hp hq).trans ?_
    refine (binaryRelativeEntropy_le_stoppedPullCount μ.bandit l.bandit π ok.stopping
      (ok.finite μ) (ok.finite l) mE).trans (sum_le_sum fun a _ ↦ ?_)
    exact mul_le_mul_right (μ.reward_kl_le l a) _

end Cslib.MachineLearning.Bandit
