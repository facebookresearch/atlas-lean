/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bandit policies with shared internal randomness

A seeded policy for `k` arms draws its internal randomness, a seed `r`, once from a probability
law `ξ` on a measurable space `Ω`, and then chooses the arm of each round as a function of the seed
and of the history of the earlier rounds, jointly measurable in both. Given the seed, it is a
deterministic policy of the canonical bandit model (`SeededPolicy.policy`). It is `ρ`-replicable
at horizon `n` on a stochastic bandit `ν` (`SeededPolicy.IsReplicable`) when two executions of `n`
rounds on `ν` that share the seed, and are independent given the seed, pull the same sequence of
arms with probability at least `1 - ρ`. Its expected regret (`SeededPolicy.expectedRegret`) is the
regret of the policy of the seed, averaged over the seed.

## Main definitions

* `SeededPolicy Ω k`: a seed law on `Ω` and arms that are measurable functions of the seed and of
  the history.
* `SeededPolicy.policy π r`: the deterministic policy of the seed `r`.
* `SeededPolicy.IsReplicable π ν n ρ`: `ρ`-replicability at horizon `n` on the bandit `ν`.
* `SeededPolicy.expectedRegret π ν n`: the expected regret at horizon `n` on the bandit `ν`.

## Main statements

* `SeededPolicy.ae_arm_eq`: under the canonical law of the policy of a seed, the arm of each round
  is almost surely the arm that the seeded policy chooses after the earlier rounds.
* `SeededPolicy.isReplicable_zero_of_arm_eq`: a seeded policy whose arms depend only on the seed
  and the round is `0`-replicable on every stochastic bandit, at every horizon.
* `SeededPolicy.regret_policy_of_arm_eq`: the regret of such a policy, for a bandit with finite
  means.
* `SeededPolicy.measurable_regret_policy`, `SeededPolicy.integrable_regret_policy`: the regret of
  the policy of a seed is a measurable function of the seed, and an integrable one for a bandit
  with finite means, so that `SeededPolicy.expectedRegret` is its expectation.

## Conventions

Arms and rounds are counted from `0`, as in `History`: `arm r t h` is the arm of round `t + 1`,
chosen after the history `h` of the first `t` rounds. The seed is drawn once and shared by the two
executions that replicability compares; given the seed, all randomness comes from the rewards, as
in the canonical bandit model. Replicability is stated as in the source, as a lower bound `1 - ρ`
on the probability that the two executions agree;
`Cslib.MachineLearning.PACLearning.SeededSampleAlgorithm.IsReplicable` states the replicability
of algorithms that take a sample instead of interacting, as an upper bound on the probability
that two runs disagree.

## References

* [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
  *Replicable Bandits* (Section 1, pp. 2–3, and Definition 1, p. 2)][esfandiari2023replicable]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit

/-- **Seeded bandit policy.** Fix $k$ arms, numbered $0, \dots, k - 1$, and a measurable space
$\Omega$ of seeds. A seeded policy is a probability measure $\xi$ on $\Omega$, the law of the seed,
together with an arm $A_r(t, h)$ for each seed $r \in \Omega$, each round $t + 1$ and each history
$h$ of the first $t$ rounds (their arms and rewards), such that for every $t$ the map
$(r, h) \mapsto A_r(t, h)$ is measurable for the product σ-algebra on pairs of a seed and a history
of $t$ rounds. An execution draws a seed $r$ from $\xi$ once and then pulls, at round $t + 1$, the
arm $A_r(t, h)$, where $h$ is the history of its first $t$ rounds.

Source: [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
*Replicable Bandits* (Definition 1, p. 2)][esfandiari2023replicable], where the arm of round $t$
is $A(a_1, r_1, \dots, a_{t-1}, r_{t-1}; \xi)$, a function of the earlier arms $a_s$ and rewards
$r_s$ and of the internal randomness, which the source writes $\xi$ and which is the seed here, not
its law. The source puts no σ-algebra on the internal randomness; the joint measurability is added
here. -/
structure SeededPolicy (Ω : Type*) [MeasurableSpace Ω] (k : ℕ) where
  /-- The law `ξ` of the seed. -/
  seedLaw : Measure Ω
  /-- The law of the seed is a probability measure. -/
  isProbabilityMeasure_seedLaw : IsProbabilityMeasure seedLaw
  /-- The arm `arm r t h` pulled at round `t + 1` with the seed `r` after the history `h` of the
  first `t` rounds. -/
  arm : Ω → (t : ℕ) → History k t → Fin k
  /-- The arm of each round is jointly measurable in the seed and the history. -/
  measurable_arm (t : ℕ) : Measurable fun p : Ω × History k t ↦ arm p.1 t p.2

attribute [instance] SeededPolicy.isProbabilityMeasure_seedLaw

namespace SeededPolicy

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (π : SeededPolicy Ω k)

/- For each seed and each round, the arm is a measurable function of the history. -/
theorem measurable_arm_apply (r : Ω) (t : ℕ) : Measurable (π.arm r t) :=
  (π.measurable_arm t).comp measurable_prodMk_left

/-- **The policy of a seed.** For a seeded policy with arms $A_r(t, h)$ and a seed $r$, the
policy of the canonical bandit model whose kernel at round $t + 1$ maps each history $h$ of the
first $t$ rounds to the point mass at the arm $A_r(t, h)$: the deterministic policy that follows
the seed $r$.

Source: derived here. -/
noncomputable def policy (r : Ω) : Policy k where
  kernel t := Kernel.deterministic (π.arm r t) (π.measurable_arm_apply r t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (π.measurable_arm_apply r t)

theorem policy_kernel (r : Ω) (t : ℕ) :
    (π.policy r).kernel t = Kernel.deterministic (π.arm r t) (π.measurable_arm_apply r t) :=
  rfl

/-- **Replicability on a stochastic bandit.** Let $\pi$ be a seeded policy with seed law $\xi$,
let $\nu$ be a stochastic bandit with $k$ arms, let $n$ be a horizon and let $\rho \in \mathbb{R}$.
For a seed $r$, let $\mathbb{P}_r$ be the law of the history of $n$ rounds of the policy of the seed
$r$ on $\nu$, in the canonical bandit model. The policy is $\rho$-replicable at horizon $n$ on $\nu$
when

$$
1 - \rho \le \int (\mathbb{P}_r \otimes \mathbb{P}_r)\bigl\{(h, h') : a_t(h) = a_t(h')
\text{ for } t = 1, \dots, n\bigr\}\, d\xi(r),
$$

where $a_t(h)$ is the arm of round $t$ of a history $h$ and $\mathbb{P}_r \otimes \mathbb{P}_r$ is
the product measure: two executions of $n$ rounds that share the seed $r \sim \xi$, and are
independent given the seed, pull the same sequence of arms with probability at least $1 - \rho$.
The integral is the lower Lebesgue integral of functions with values in $[0, \infty]$, and the left
side is read in $[0, \infty]$ as $\max(1 - \rho, 0)$, which is $0$ for $\rho \ge 1$.

Source: [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
*Replicable Bandits* (Definition 1, p. 2)][esfandiari2023replicable], which asks this, for
$\rho \in [0, 1]$, on every stochastic bandit whose reward laws are supported on $[0, 1]$. -/
def IsReplicable (ν : StochasticBandit k) (n : ℕ) (ρ : ℝ) : Prop :=
  ENNReal.ofReal (1 - ρ) ≤ ∫⁻ r, ((canonicalLaw ν (π.policy r) n).prod
    (canonicalLaw ν (π.policy r) n)) {p | ∀ t, (p.1 t).1 = (p.2 t).1} ∂π.seedLaw

/-- **Expected regret of a seeded policy.** Let $\pi$ be a seeded policy with seed law $\xi$, let
$\nu$ be a stochastic bandit with $k \ge 1$ arms and let $n$ be a horizon. The expected regret of
$\pi$ at horizon $n$ on $\nu$ is

$$
\int R_n(\nu, \pi_r)\, d\xi(r),
$$

the average over the seed $r \sim \xi$ of the regret
$R_n(\nu, \pi_r) = n\mu^* - \mathbb{E}_{\nu, \pi_r}\bigl[\sum_{t \le n} X_t\bigr]$ of the policy
$\pi_r$ of the seed $r$, where $\mu^*$ is the largest mean of the arms and $X_t$ is the reward of
round $t$. The integral over the seed is a Bochner integral, as are the means and the expectation
in the regret.

Source: [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
*Replicable Bandits* (Section 1, pp. 2–3)][esfandiari2023replicable], which writes the expected
regret as $\mathbb{E}[R_T] = T \max_a \mu_a - \mathbb{E}\bigl[\sum_{t=1}^T \mu_{a_t}\bigr]$. -/
noncomputable def expectedRegret [NeZero k] (ν : StochasticBandit k) (n : ℕ) : ℝ :=
  ∫ r, regret ν (π.policy r) n ∂π.seedLaw

/- Under the canonical law of the policy of a seed `r`, the arm of each round is almost surely
the arm that the seeded policy chooses with the seed `r` after the earlier rounds. -/
theorem ae_arm_eq (ν : StochasticBandit k) (r : Ω) (n : ℕ) :
    ∀ᵐ h ∂canonicalLaw ν (π.policy r) n, ∀ t : Fin n,
      (h t).1 = π.arm r t (Fin.take t t.isLt.le h) := by
  rw [ae_all_iff]
  intro t
  have hG : MeasurableSet {q : History k t × Fin k | q.2 = π.arm r t q.1} :=
    measurableSet_eq_fun measurable_snd ((π.measurable_arm_apply r t).comp measurable_fst)
  have key : ∀ᵐ q ∂(canonicalLaw ν (π.policy r) n).map
      (fun h ↦ (Fin.take t t.isLt.le h, (h t).1)), q.2 = π.arm r t q.1 := by
    rw [map_take_action_canonicalLaw, policy_kernel, Measure.compProd_deterministic,
      ae_map_iff (f := fun x ↦ (x, π.arm r t x))
        (measurable_id.prodMk (π.measurable_arm_apply r t)).aemeasurable hG]
    exact ae_of_all _ fun _ ↦ rfl
  exact (ae_map_iff (History.measurable_take_action t).aemeasurable hG).1 key

/- Every seeded policy is `ρ`-replicable for `ρ ≥ 1`. -/
theorem isReplicable_of_one_le (ν : StochasticBandit k) (n : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    π.IsReplicable ν n ρ := by
  rw [IsReplicable, ENNReal.ofReal_of_nonpos (by linarith)]
  exact zero_le

/- Replicability for `ρ` gives replicability for every larger `ρ'`. -/
theorem IsReplicable.mono {π : SeededPolicy Ω k} {ν : StochasticBandit k} {n : ℕ} {ρ ρ' : ℝ}
    (h : π.IsReplicable ν n ρ) (hρ : ρ ≤ ρ') : π.IsReplicable ν n ρ' :=
  (ENNReal.ofReal_le_ofReal (by linarith)).trans h

/-- **Seeded policies whose arms ignore the history are replicable.** Let $\pi$ be a seeded policy
for $k$ arms whose arm at each round depends only on the seed and the round, not on the history:
$A_r(t, h) = A_r(t, h')$ for every seed $r$, round $t + 1$ and histories $h$, $h'$ of the first
$t$ rounds. Then $\pi$ is $0$-replicable at every horizon $n$ on every stochastic bandit $\nu$ with
$k$ arms: two executions that share the seed pull the same sequence of arms almost surely.

Source: [H. Esfandiari, A. Kalavasis, A. Karbasi, A. Krause, V. Mirrokni and G. Velegkas,
*Replicable Bandits* (Section 1, p. 2)][esfandiari2023replicable], which observes that
replicability by itself is easy to obtain: a policy that never changes its arm, or whose arms
follow a schedule fixed in advance by the seed, has it. -/
theorem isReplicable_zero_of_arm_eq
    (hπ : ∀ (r : Ω) (t : ℕ) (h h' : History k t), π.arm r t h = π.arm r t h')
    (ν : StochasticBandit k) (n : ℕ) : π.IsReplicable ν n 0 := by
  have key : ∀ r, 1 ≤ ((canonicalLaw ν (π.policy r) n).prod (canonicalLaw ν (π.policy r) n))
      {p | ∀ t, (p.1 t).1 = (p.2 t).1} := fun r ↦ by
    set P := canonicalLaw ν (π.policy r) n
    set A := {h : History k n | ∀ t : Fin n, (h t).1 = π.arm r t (Fin.take t t.isLt.le h)}
    have hA : P A = 1 := by
      rw [measure_congr (ae_eq_univ.2 (mem_ae_iff.1 (π.ae_arm_eq ν r n))), measure_univ]
    calc (1 : ENNReal) = P A * P A := by rw [hA, one_mul]
      _ = (P.prod P) (A ×ˢ A) := (Measure.prod_prod A A).symm
      _ ≤ (P.prod P) {p | ∀ t, (p.1 t).1 = (p.2 t).1} := measure_mono fun p hp t ↦ by
          rw [hp.1 t, hp.2 t]
          exact hπ _ _ _ _
  rw [IsReplicable]
  calc ENNReal.ofReal (1 - 0) = ∫⁻ _, 1 ∂π.seedLaw := by simp
    _ ≤ _ := lintegral_mono key

/- For a bandit with finite means and a seeded policy whose arm at round `t + 1` is `g r t`, a
function of the seed `r` and the round only, the regret of the policy of the seed `r` at horizon
`n` is `∑_{t < n} (μ* - μ_{g r t})`. -/
theorem regret_policy_of_arm_eq [NeZero k] (ν : StochasticBandit k) (hν : ν.HasFiniteMeans)
    {g : Ω → ℕ → Fin k} (hg : ∀ r t h, π.arm r t h = g r t) (r : Ω) (n : ℕ) :
    regret ν (π.policy r) n = ∑ t : Fin n, (ν.maxMean - ν.mean (g r t)) := by
  have hmean : ∀ t : Fin n, ∫ h, (h t).2 ∂canonicalLaw ν (π.policy r) n = ν.mean (g r t) :=
    fun t ↦ by
      rw [integral_reward ν _ hν t,
        integral_congr_ae ((π.ae_arm_eq ν r n).mono fun h hh ↦ by rw [hh t, hg]),
        integral_const, probReal_univ, one_smul]
  rw [regret, integral_finsetSum _ fun t _ ↦ integrable_reward ν _ hν t]
  simp only [hmean, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/- The history of `n` rounds of the policy of a seed on reward stacks (`detRun`) is jointly
measurable in the seed and the stacks. -/
theorem measurable_detRun_arm (n : ℕ) :
    Measurable fun q : Ω × (ℕ → Fin k → ℝ) ↦ detRun (π.arm q.1) q.2 n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have e : (fun q : Ω × (ℕ → Fin k → ℝ) ↦ detRun (π.arm q.1) q.2 (n + 1)) =
        Prod.snd ∘ (fun p : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
          (p.1.1, (Fin.snoc p.1.2 (p.2, p.1.1 (pullCount p.2 p.1.2) p.2) : History k (n + 1)))) ∘
          fun q ↦ ((q.2, detRun (π.arm q.1) q.2 n), π.arm q.1 n (detRun (π.arm q.1) q.2 n)) := by
      funext q
      rfl
    rw [e]
    exact measurable_snd.comp ((measurable_step n).comp ((measurable_snd.prodMk ih).prodMk
      ((π.measurable_arm n).comp (measurable_fst.prodMk ih))))

/- The regret of the policy of a seed is a measurable function of the seed. -/
theorem measurable_regret_policy [NeZero k] (ν : StochasticBandit k) (n : ℕ) :
    Measurable fun r ↦ regret ν (π.policy r) n := by
  have hsum : Measurable fun h : History k n ↦ ∑ t, (h t).2 :=
    Finset.measurable_sum _ fun t _ ↦ (measurable_pi_apply t).snd
  have heq : (fun r ↦ regret ν (π.policy r) n) = fun r ↦ n * ν.maxMean -
      ∫ x, ∑ t, (detRun (π.arm r) x n t).2 ∂Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law := by
    funext r
    rw [regret, integral_canonicalLaw_eq_integral_detRun ν (π.policy r)
      (π.measurable_arm_apply r) (fun _ ↦ rfl) n hsum]
  rw [heq]
  exact measurable_const.sub
    ((hsum.comp (π.measurable_detRun_arm n)).stronglyMeasurable.integral_prod_right'
      (ν := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law)).measurable

/- For a bandit with finite means, the regret of the policy of a seed is an integrable function of
the seed: it lies between `0` and `n ∑_i (μ* - μ_i)`. -/
theorem integrable_regret_policy [NeZero k] (ν : StochasticBandit k) (hν : ν.HasFiniteMeans)
    (n : ℕ) : Integrable (fun r ↦ regret ν (π.policy r) n) π.seedLaw := by
  refine Integrable.of_bound (π.measurable_regret_policy ν n).aestronglyMeasurable
    (n * ∑ i, (ν.maxMean - ν.mean i)) (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_of_nonneg (regret_nonneg ν _ hν n),
    regret_eq_sum_sub_mul_integral_pullCount ν _ hν n, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_comm (n : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (ν.mean_le_maxMean i))
  calc ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (π.policy r) n
      ≤ ∫ _h, (n : ℝ) ∂canonicalLaw ν (π.policy r) n :=
        integral_mono (integrable_pullCount _ i) (integrable_const _) fun h ↦ by
          exact_mod_cast pullCount_le i h
    _ = n := by simp

end SeededPolicy

end Cslib.MachineLearning.Bandit
