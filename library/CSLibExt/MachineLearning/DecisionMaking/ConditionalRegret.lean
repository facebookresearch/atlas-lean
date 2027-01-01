/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DecisionMaking.StructuredObservations
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Realizable decision making with structured observations

`RealizableProblem.conditionalRegret` is a function of the history sampled under `historyLaw`.
Unlike `regret`, it averages only over the next decision, not over the preceding history.

The constructors below produce the joint reward and observation law of a single decision.
A decision can index an arm, a context-to-action map or a randomized nonstationary policy.
We use measurable families indexed by `D` so that sampling a decision and running it compose
as kernels. The bounded-mean and attainment conditions are imposed on the class of such laws
in `RealizableProblem`, not on the individual draws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.DecisionMaking

/-- **Realizable decision making with structured observations.** A class of probability kernels
from decisions to pairs of real rewards and observations contains a distinguished true kernel.
For each member and decision the reward is integrable with mean in $[0,1]$. Each member has a
chosen decision maximizing its mean reward. The draws themselves need not be bounded.

Source: [D. J. Foster and A. Rakhlin, *Foundations of Reinforcement Learning and Interactive
Decision Making* (§7.1, Assumptions 7.1 and 7.2 and the mean and optimum on p. 123; §7.3.1,
Example 7.4 for unbounded draws)][foster2026foundationsv2]; [D. J. Foster, N. Golowich and
Y. Han, *Tight Guarantees for Interactive Decision Making with the Decision-Estimation Coefficient*
(§1.1, Assumption 1.1 and the optimal decision)][foster2023tight]. The kernel convention makes
the joint law measurable in the decision. -/
structure RealizableProblem (D O : Type*) [MeasurableSpace D] [MeasurableSpace O] where
  /-- The class available to the learner. -/
  models : Set (Model D O)
  /-- The unknown member generating the data. -/
  truth : models
  /-- Every reward has a finite first moment and a mean between zero and one. -/
  bounded : ∀ M : models, M.val.HasBoundedMeans
  /-- A choice of decision for each member. -/
  optimal : models → D
  /-- The chosen decision has maximal mean reward. -/
  isOptimal : ∀ M : models, M.val.IsOptimalDecision (optimal M)

variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- **History-conditional regret.** For a realizable problem with true kernel $M$, mean reward
$f$ and optimal decision $a^*$, consider a history of $T$ rounds. After each prefix of length
$t<T$, the learner draws a decision from its law $p_t$ at that prefix and receives a reward and
observation from $M$ at the decision. Sum the integrals of $f(a^*)-f(a)$ against these $p_t$
over the prefixes, with empty sum zero. This is a function of the history, not its expectation.

Source: [D. J. Foster and A. Rakhlin, *Foundations of Reinforcement Learning and Interactive
Decision Making* (§7.1, Eqs. (7.1) and (7.3))][foster2026foundationsv2]; [D. J. Foster,
N. Golowich and Y. Han, *Tight Guarantees for Interactive Decision Making with the
Decision-Estimation Coefficient* (§1.1, Eq. (1))][foster2023tight]. -/
noncomputable def RealizableProblem.conditionalRegret (P : RealizableProblem D O)
    (p : Learner D O) {T : ℕ} (h : History D O T) : ℝ :=
  ∑ t : Fin T, ∫ a, (P.truth.val.meanReward (P.optimal P.truth) - P.truth.val.meanReward a)
    ∂p.kernel t (fun i => h (i.castLE t.isLt.le))

-- Bounded means and optimality keep each integrand in [0, 1], so there is no reliance on
-- the convention for the Bochner integral of a nonintegrable function.
theorem RealizableProblem.integrable_rewardGap (P : RealizableProblem D O)
    (μ : Measure D) [IsFiniteMeasure μ] :
    Integrable (fun a => P.truth.val.meanReward (P.optimal P.truth) -
      P.truth.val.meanReward a) μ := by
  refine Integrable.of_mem_Icc 0 1 (measurable_const.sub
    P.truth.val.measurable_meanReward).aemeasurable (Filter.Eventually.of_forall fun a => ?_)
  exact ⟨sub_nonneg.mpr (P.isOptimal P.truth a),
    (sub_le_self _ (P.bounded P.truth a).2.1).trans (P.bounded P.truth _).2.2⟩

-- The sum is a random variable under the history law of the true kernel and learner.
theorem RealizableProblem.measurable_conditionalRegret (P : RealizableProblem D O)
    (p : Learner D O) (T : ℕ) : Measurable (P.conditionalRegret p (T := T)) := by
  unfold conditionalRegret
  refine Finset.measurable_fun_sum _ fun t _ => ?_
  have hg : Measurable (fun a => P.truth.val.meanReward (P.optimal P.truth) -
      P.truth.val.meanReward a) := measurable_const.sub P.truth.val.measurable_meanReward
  exact (hg.stronglyMeasurable.integral_kernel (κ := p.kernel t)).measurable.comp
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (i.castLE t.isLt.le))

/-- **Bandit with a reward kernel.** For an arbitrary measurable decision space, pair each
reward drawn at a decision with the sole element of a singleton observation space.

Source: [D. J. Foster and A. Rakhlin, *Foundations of Reinforcement Learning and Interactive
Decision Making* (§7.1, Example 7.1)][foster2026foundationsv2]; [D. J. Foster, N. Golowich and
Y. Han, *Tight Guarantees for Interactive Decision Making with the Decision-Estimation Coefficient*
(§1.1, bandits)][foster2023tight]. -/
noncomputable def ofRewardKernel (R : Kernel D ℝ) [IsMarkovKernel R] : Model D Unit where
  kernel := R.map fun r => (r, ())
  isMarkovKernel_kernel := Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- **Bounded means for Gaussian bandits.** Suppose a reward kernel on a measurable decision
space assigns each decision $a$ a normal distribution with mean parameter $f(a)$ in $[0,1]$
and unit variance. With the singleton observation, the reward is integrable at each decision,
its mean belongs to $[0,1]$, and the mean reward function equals $f$.

Source: [D. J. Foster and A. Rakhlin, *Foundations of Reinforcement Learning and Interactive
Decision Making* (§7.1, after Assumption 7.2, and §7.3.1, Example 7.4)][foster2026foundationsv2]
for finite arms; the kernel version is derived here. -/
theorem ofRewardKernel_gaussian (R : Kernel D ℝ) [IsMarkovKernel R] (f : D → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) (hR : ∀ a, R a = gaussianReal (f a) 1) :
    (ofRewardKernel R).HasBoundedMeans ∧ (ofRewardKernel R).meanReward = f := by
  have hm : Measurable (fun r : ℝ => (r, ())) := by fun_prop
  have hmean : (ofRewardKernel R).meanReward = f := by
    funext a
    simp only [Model.meanReward, ofRewardKernel, Kernel.map_apply _ hm, hR]
    rw [integral_map hm.aemeasurable (by fun_prop)]
    exact integral_id_gaussianReal
  refine ⟨fun a => ⟨?_, by rw [hmean]; exact hf a⟩, hmean⟩
  simp only [ofRewardKernel, Kernel.map_apply _ hm, hR]
  rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
  exact memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- **Contextual bandit with independent identically distributed contexts.** A decision $d$
indexes a map $x \mapsto a(d,x)$ from contexts to actions, jointly measurable in $d,x$.
Draw a fresh context $x$ from the fixed probability law, then a reward $r$ from the reward
kernel at $(x,a(d,x))$. The output is $(r,x)$.

Source: [D. J. Foster and A. Rakhlin, *Foundations of Reinforcement Learning and Interactive
Decision Making* (§7.1, Example 7.2)][foster2026foundationsv2]. Joint measurability is the
convention here for representing the family by a kernel. -/
noncomputable def ofContextualBandit (μ : Measure S) [IsProbabilityMeasure μ]
    (act : D × S → A) (hact : Measurable act) (R : Kernel (S × A) ℝ) [IsMarkovKernel R] :
    Model D S where
  kernel := (Kernel.const D μ ⊗ₖ R.comap (fun q => (q.2, act q))
    (measurable_snd.prodMk hact)).swapRight
  isMarkovKernel_kernel := by infer_instance

variable {H : ℕ}

/-- **Law of an episode prefix and the next state.** In an episodic Markov decision process
of horizon $H$, a decision indexes a policy with an action kernel on decisions and states at
each stage. For $k \le H$, generate the first $k$ state, action and reward triples and retain
the state reached after them. Start with the empty sequence and the initial state law. At each
step sample the action from the policy, then the reward and next state independently given the
state and action, using that step's reward and transition kernels.

Source: construction here for the protocol of [D. J. Foster and A. Rakhlin, *Foundations of
Reinforcement Learning and Interactive Decision Making* (§6.1, pp. 98–99)][foster2026foundationsv2].
The policy is jointly measurable in decision and state; no bound on rewards is needed. -/
noncomputable def episodePrefix (μ : Measure S) [IsProbabilityMeasure μ]
    (π : Fin H → Kernel (D × S) A) [∀ i, IsMarkovKernel (π i)]
    (R : Fin H → Kernel (S × A) ℝ) [∀ i, IsMarkovKernel (R i)]
    (P : Fin H → Kernel (S × A) S) [∀ i, IsMarkovKernel (P i)] :
    (k : ℕ) → k ≤ H → {K : Kernel D ((Fin k → S × A × ℝ) × S) // IsMarkovKernel K}
  | 0, _ => ⟨(Kernel.const D μ).map (fun s => (Fin.elim0, s)),
      Kernel.IsMarkovKernel.map _ (measurable_const.prodMk measurable_id)⟩
  | k + 1, hk => by
    let i : Fin H := ⟨k, hk⟩
    let prev := episodePrefix μ π R P k (Nat.le_of_succ_le hk)
    haveI := prev.property
    let actions := prev.val ⊗ₖ (π i).comap (fun q => (q.1, q.2.2)) (by fun_prop)
    let step := actions ⊗ₖ (R i ×ₖ P i).comap (fun q => (q.2.1.2, q.2.2)) (by fun_prop)
    refine ⟨step.map (fun q => (Fin.snoc q.1.1.1 (q.1.1.2, q.1.2, q.2.1), q.2.2)),
      Kernel.IsMarkovKernel.map _ ?_⟩
    refine Measurable.prodMk (measurable_pi_iff.mpr fun j => ?_) (by fun_prop)
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [Fin.snoc_last]; fun_prop
    · simp only [Fin.snoc_castSucc]; fun_prop

/-- **Episodic reinforcement learning with trajectory feedback.** A decision indexes a randomized
nonstationary Markov policy, given at each stage by an action kernel on decisions and states.
Start with the initial state law. At each of $H$ stages draw an action from the policy, then
independently given the state and action draw the reward and next state from that stage's two
kernels. Return the sum of rewards and the sequence of state, action and reward triples, excluding
the terminal state. For zero stages these are zero and the empty trajectory.

Source: [D. J. Foster and A. Rakhlin, *Foundations of Reinforcement Learning and Interactive
Decision Making* (§6.1, pp. 98–99, and §7.1, Example 7.3)][foster2026foundationsv2]; [D. J.
Foster, N. Golowich and Y. Han, *Tight Guarantees for Interactive Decision Making with the
Decision-Estimation Coefficient* (§1.1, reinforcement learning)][foster2023tight]. Here the
policy family is jointly measurable in decision and state, and the construction does not require
bounded rewards. -/
noncomputable def ofEpisodicMDP (μ : Measure S) [IsProbabilityMeasure μ]
    (π : Fin H → Kernel (D × S) A) [∀ i, IsMarkovKernel (π i)]
    (R : Fin H → Kernel (S × A) ℝ) [∀ i, IsMarkovKernel (R i)]
    (P : Fin H → Kernel (S × A) S) [∀ i, IsMarkovKernel (P i)] :
    Model D (Fin H → S × A × ℝ) := by
  let law := episodePrefix μ π R P H le_rfl
  haveI := law.property
  exact ⟨law.val.map (fun q => (∑ i, (q.1 i).2.2, q.1)), Kernel.IsMarkovKernel.map _ (by fun_prop)⟩

end Cslib.MachineLearning.DecisionMaking
