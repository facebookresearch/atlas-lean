/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.RewardStackCanonicalLaw

/-!
# Deterministic policies in the reward-stack model

A deterministic policy chooses the arm of each round as a measurable function of the history:
its kernels are the point masses `π.kernel t = Kernel.deterministic (f t) _`. In the reward-stack
model (`rewardStackLaw`), the history of `n` rounds is then a function of the stacks: the run
`detRun f x n` that plays `f` on the stacks `x`, reading the reward of each round from the next
unused entry of the chosen arm's stack. This module shows that the reward-stack law is the image
of the law of the stacks under `x ↦ (x, detRun f x n)`.

## Main statements

* `detRun f x n`: the history of `n` rounds of the deterministic policy `f` on the stacks `x`.
* `rewardStackLaw_eq_map_detRun`: for a policy whose kernels are the point masses at `f t`, the
  reward-stack law is the image of the law of the stacks under `x ↦ (x, detRun f x n)`.
* `nthReward`, `histMean`: the rewards of an arm read off a history and their means;
  `nthReward_detRun`, `histMean_detRun`: on the stacks, the run of a deterministic policy reads the
  entries of each arm's stack in order; `detRun_apply_fst`: its arm in each round is the policy's
  choice after the earlier rounds.
* `integral_canonicalLaw_eq_integral_detRun`: so the Bochner integral of a measurable real
  function of the history under the canonical law is its Bochner integral on `detRun f x n` under
  the law of the stacks. These are its expectations when it is integrable under the canonical law,
  equivalently when its composition with `detRun f · n` is integrable under the law of the stacks;
  otherwise both integrals are `0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/- The history of `n` rounds of the deterministic policy `f` on the stacks `x`: in round `t + 1`,
the arm `a = f t h` chosen after the history `h` of the first `t` rounds, and the reward
`x (pullCount a h) a`, the next unused entry of `a`'s stack. -/
def detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) : (n : ℕ) → History k n
  | 0 => default
  | n + 1 => Fin.snoc (detRun f x n)
      (f n (detRun f x n), x (pullCount (f n (detRun f x n)) (detRun f x n)) (f n (detRun f x n)))

theorem detRun_succ (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (n : ℕ) :
    detRun f x (n + 1) = Fin.snoc (detRun f x n) (f n (detRun f x n),
      x (pullCount (f n (detRun f x n)) (detRun f x n)) (f n (detRun f x n))) :=
  rfl

theorem measurable_detRun {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t)) :
    ∀ n, Measurable fun x : ℕ → Fin k → ℝ ↦ detRun f x n
  | 0 => measurable_const
  | n + 1 => by
    have h := measurable_detRun hf n
    have e : (fun x : ℕ → Fin k → ℝ ↦ detRun f x (n + 1)) =
        Prod.snd ∘ (fun p : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
          (p.1.1, (Fin.snoc p.1.2 (p.2, p.1.1 (pullCount p.2 p.1.2) p.2) : History k (n + 1)))) ∘
          fun x ↦ ((x, detRun f x n), f n (detRun f x n)) := by
      funext x
      rfl
    rw [e]
    exact measurable_snd.comp ((measurable_step n).comp
      ((measurable_id.prodMk h).prodMk ((hf n).comp h)))

/- The kernel of the stacks and the history that reads only the history, for a deterministic
kernel. -/
theorem prodMkLeft_deterministic {t : ℕ} {g : History k t → Fin k} (hg : Measurable g) :
    Kernel.prodMkLeft (ℕ → Fin k → ℝ) (Kernel.deterministic g hg) =
      Kernel.deterministic (fun p : (ℕ → Fin k → ℝ) × History k t ↦ g p.2)
        (hg.comp measurable_snd) := by
  ext1 p
  rw [Kernel.prodMkLeft_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]

/- For a policy whose kernels are the point masses at the measurable maps `f t`, the reward-stack
law is the image of the law of the stacks under `x ↦ (x, detRun f x n)`. -/
theorem rewardStackLaw_eq_map_detRun (ν : StochasticBandit k) (π : Policy k)
    {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t)) :
    ∀ n, rewardStackLaw ν π n =
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map fun x ↦ (x, detRun f x n)
  | 0 => rfl
  | n + 1 => by
    have h1 : Measurable fun x : ℕ → Fin k → ℝ ↦ (x, detRun f x n) :=
      measurable_id.prodMk (measurable_detRun hf n)
    have h2 : Measurable fun a : (ℕ → Fin k → ℝ) × History k n ↦ (a, f n a.2) :=
      measurable_id.prodMk ((hf n).comp measurable_snd)
    rw [rewardStackLaw_succ, hπ n, prodMkLeft_deterministic, Measure.compProd_deterministic,
      rewardStackLaw_eq_map_detRun ν π hf hπ n, Measure.map_map h2 h1,
      Measure.map_map (measurable_step n) (h2.comp h1)]
    rfl

/- For a policy whose kernels are the point masses at the measurable maps `f t`, the Bochner
integral of a measurable real function `g` of the history under the canonical law is the Bochner
integral of `g (detRun f x n)` under the law of the stacks. These are the expectations of `g` when
it is integrable under the canonical law, equivalently when `x ↦ g (detRun f x n)` is integrable
under the law of the stacks; otherwise both integrals are `0`. -/
theorem integral_canonicalLaw_eq_integral_detRun (ν : StochasticBandit k) (π : Policy k)
    {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t)) (n : ℕ)
    {g : History k n → ℝ} (hg : Measurable g) :
    ∫ h, g h ∂canonicalLaw ν π n =
      ∫ x, g (detRun f x n) ∂Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law := by
  have h1 : Measurable fun x : ℕ → Fin k → ℝ ↦ (x, detRun f x n) :=
    measurable_id.prodMk (measurable_detRun hf n)
  rw [← map_snd_rewardStackLaw, rewardStackLaw_eq_map_detRun ν π hf hπ n,
    Measure.map_map measurable_snd h1,
    integral_map (measurable_snd.comp h1).aemeasurable hg.aestronglyMeasurable]
  rfl

/-! ### Rewards read off a history -/

/-- **Rewards of an arm read off a history.** Let $k$ and $t$ be natural numbers, let
$h = ((a_1, y_1), \dots, (a_t, y_t))$ be a history of $t$ rounds of a $k$-armed bandit, with
arms $a_v \in \{0, \dots, k - 1\}$ and real rewards $y_v$, let $i$ be an arm and let $m \ge 0$.
The value $r_m(i, h)$ is the reward $y_v$ of the round $v$ that is the $(m + 1)$-th round of $h$
in which arm $i$ is played, and $0$ if arm $i$ is played at most $m$ times in $h$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Section 2, p. 362 (writes the reward of time $t$ as $X_t = X_{A_t, N_{A_t}(t)}$, the
$N_{A_t}(t)$-th reward of the action $A_t$ chosen at time $t$, where $N_a(t)$ is the number of
times action $a$ is chosen up to time $t$); the source does not define the value $0$ for a
missing reward. The publisher's copy, the version read:
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf>

In Lean, rounds are counted from `0`: the coordinate `u : Fin t` of `h` holds round $u + 1$, and
it is the $(m + 1)$-th round in which arm `i` is played when `(h u).1 = i` and arm `i` is played
$m$ times in the rounds before it. -/
def nthReward {t : ℕ} (i : Fin k) (h : History k t) (m : ℕ) : ℝ :=
  ∑ u : Fin t, if (h u).1 = i ∧ pullCount i (Fin.take u u.isLt.le h) = m then (h u).2 else 0

private theorem pullCount_take_castSucc_snoc {t : ℕ} (i : Fin k) (h : History k t)
    (p : Fin k × ℝ) (u : Fin t) :
    pullCount i (Fin.take (u.castSucc : ℕ) u.castSucc.isLt.le
      (Fin.snoc h p : History k (t + 1))) = pullCount i (Fin.take u u.isLt.le h) := by
  change pullCount i (Fin.take (u : ℕ) _ (Fin.snoc h p : History k (t + 1))) = _
  rw [← Fin.take_init (u : ℕ) u.isLt.le, Fin.init_snoc]

private theorem pullCount_take_last_snoc {t : ℕ} (i : Fin k) (h : History k t)
    (p : Fin k × ℝ) :
    pullCount i (Fin.take (Fin.last t : ℕ) (Fin.last t).isLt.le
      (Fin.snoc h p : History k (t + 1))) = pullCount i h := by
  change pullCount i (Fin.take t _ (Fin.snoc h p : History k (t + 1))) = _
  rw [← Fin.take_init t le_rfl, Fin.init_snoc, Fin.take_eq_self]

/-- **Rewards read off a history after one more round.** Let $k$ and $t$ be natural numbers, let
$h$ be a history of $t$ rounds of a $k$-armed bandit, and let $h'$ be the history of $t + 1$
rounds that continues $h$ with a round in which arm $a$ is played and the reward
$y \in \mathbb{R}$ is received. For an arm $i$ and $m \ge 0$, let $r_m(i, g)$ be the reward of
the $(m + 1)$-th round of a history $g$ in which arm $i$ is played, and $0$ if there is none
(`nthReward`), and let $N_i(h)$ be the number of rounds of $h$ in which arm $i$ is played
(`pullCount`). Then

$$r_m(i, h') = r_m(i, h) + \mathbf{1}[a = i \text{ and } N_i(h) = m] \, y,$$

where $\mathbf{1}[P]$ is $1$ if $P$ holds and $0$ otherwise.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, §2, p. 362.
The source indexes rewards by the number of pulls of their arm. The identity here concerns
appending one observation to a finite history, with a missing reward read as zero.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem nthReward_snoc {t : ℕ} (i : Fin k) (h : History k t) (a : Fin k) (y : ℝ) (m : ℕ) :
    nthReward i (Fin.snoc h (a, y) : History k (t + 1)) m =
      nthReward i h m + if a = i ∧ pullCount i h = m then y else 0 := by
  rw [nthReward, nthReward, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, pullCount_take_castSucc_snoc,
    pullCount_take_last_snoc]

/-- **Measurability of the rewards read off a history.** Let $k$ and $t$ be natural numbers, let
$i$ be an arm and let $m \ge 0$. The map that sends a history $h$ of $t$ rounds of a $k$-armed
bandit to $r_m(i, h)$, the reward of the $(m + 1)$-th round of $h$ in which arm $i$ is played,
and $0$ if there is none (`nthReward`), is measurable. Histories carry the product
$\sigma$-algebra of the discrete $\sigma$-algebra on the arms and the Borel $\sigma$-algebra on
the rewards.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, §2, p. 362.
The source models rewards by sequences indexed separately for each arm; it does not state
measurability of this finite-history readout.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem measurable_nthReward {t : ℕ} (i : Fin k) (m : ℕ) :
    Measurable fun h : History k t ↦ nthReward i h m :=
  Finset.measurable_sum _ fun u _ ↦ Measurable.ite
    (((measurable_pi_apply u).fst (measurableSet_singleton i)).inter
      (((measurable_pullCount i).comp (History.measurable_take _ _))
        (measurableSet_singleton m)))
    (measurable_pi_apply u).snd measurable_const

/-- **A deterministic policy reads each arm's stack in order.** Let $k$ be a natural number, let
$f = (f_t)_{t \ge 0}$ be a deterministic policy, which plays the arm
$f_t(h) \in \{0, \dots, k - 1\}$ after a history $h$ of $t$ rounds, and let
$x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$ be real reward stacks, $x_{s,j}$ being the entry at
position $s$ of the stack of arm $j$. Let $H_n$ be the history of $n$ rounds that $f$ produces
on $x$ (`detRun`): round $t + 1$ plays the arm $a = f_t(H_t)$ and receives the reward
$x_{N_a(H_t), a}$, where $N_a(h)$ is the number of rounds of $h$ in which arm $a$ is played
(`pullCount`). Then for every arm $i$, every $m \ge 0$ and every $n \ge 0$, the reward
$r_m(i, H_n)$ of the $(m + 1)$-th round of $H_n$ in which arm $i$ is played (`nthReward`) is
$x_{m,i}$ if $m < N_i(H_n)$, and $0$ otherwise.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Section 2, p. 362 (states that the agent, choosing the action $A_t$ from its past observations,
gets the reward $X_t = X_{A_t, N_{A_t}(t)}$, where $(X_{a,s})_{s \ge 1}$ are the rewards of
action $a$ and $N_a(t)$ is the number of times $a$ is chosen up to time $t$); the source lets the
choices use an independent randomization and takes rewards in $[0, 1]$, while here the choices
are the deterministic maps $f_t$, the stacks hold any real numbers and positions are counted
from $0$, so that $x_{m,i}$ stands for $X_{i, m + 1}$. The publisher's copy, the version read:
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem nthReward_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) (i : Fin k)
    (m : ℕ) : ∀ n, nthReward i (detRun f x n) m =
      if m < pullCount i (detRun f x n) then x m i else 0
  | 0 => by simp [nthReward, pullCount]
  | n + 1 => by
    rw [detRun_succ, nthReward_snoc, pullCount_snoc, nthReward_detRun f x i m n]
    by_cases ha : f n (detRun f x n) = i
    · subst ha
      simp only [true_and, ite_true]
      rcases lt_trichotomy m (pullCount (f n (detRun f x n)) (detRun f x n)) with hlt | rfl | hgt
      · have h1 : m < pullCount (f n (detRun f x n)) (detRun f x n) + 1 := by omega
        simp [hlt, h1, hlt.ne']
      · simp
      · have h1 : ¬ m < pullCount (f n (detRun f x n)) (detRun f x n) + 1 := by omega
        simp [hgt.not_gt, hgt.ne, h1]
    · simp [ha]

/-- **Empirical means read off a history.** Let $k$ and $t$ be natural numbers, let $h$ be a
history of $t$ rounds of a $k$-armed bandit, let $i$ be an arm and let $s \ge 0$. For $m \ge 0$
let $r_m(i, h)$ be the reward of the $(m + 1)$-th round of $h$ in which arm $i$ is played, and
$0$ if there is none (`nthReward`). The value is

$$\hat\mu_{i,s}(h) = \frac{1}{s} \sum_{m=0}^{s-1} r_m(i, h)$$

for $s \ge 1$, and $0$ for $s = 0$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3.1, Algorithm 3, p. 1086 (writes $\hat p^t_a$ for the average reward of arm
$a$ by time $t$, when every arm still in play has been sampled $t$ times); the source does not
define the value for a missing reward or for $s = 0$. The publisher's copy, the version read:
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>

In Lean, $r_m(i, h)$ is `nthReward i h m` and the value is
`(∑ m ∈ range s, nthReward i h m) / s`, the division by `0` giving `0`. -/
noncomputable def histMean {t : ℕ} (h : History k t) (s : ℕ) (i : Fin k) : ℝ :=
  (∑ m ∈ range s, nthReward i h m) / s

/-- **Measurability of the empirical means read off a history.** Let $k$ and $t$ be natural
numbers, let $s \ge 0$ and let $i$ be an arm. The map that sends a history $h$ of $t$ rounds of a
$k$-armed bandit to the mean $\hat\mu_{i,s}(h)$ of the first $s$ rewards of arm $i$ read off $h$
(`histMean`), a missing reward counting as $0$ and the mean being $0$ for $s = 0$, is measurable.
Histories carry the product $\sigma$-algebra of the discrete $\sigma$-algebra on the arms and the
Borel $\sigma$-algebra on the rewards.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*,
Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376, §2, p. 362.
The source uses the empirical mean of each arm’s observed rewards. The result here concerns
measurability of a fixed-prefix average read from a finite history, with missing entries zero.
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem measurable_histMean {t : ℕ} (s : ℕ) (i : Fin k) :
    Measurable fun h : History k t ↦ histMean h s i :=
  (Finset.measurable_sum _ fun m _ ↦ measurable_nthReward i m).div_const _

/-- **Empirical means of a deterministic run.** Let $k$ be a natural number, let
$f = (f_t)_{t \ge 0}$ be a deterministic policy, which plays the arm
$f_t(h) \in \{0, \dots, k - 1\}$ after a history $h$ of $t$ rounds, let
$x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$ be real reward stacks, and let $H_n$ be the history
of $n$ rounds that $f$ produces on $x$ (`detRun`): round $t + 1$ plays the arm $a = f_t(H_t)$ and
receives the entry $x_{N_a(H_t), a}$ of the stack of arm $a$, where $N_a(h)$ is the number of
rounds of $h$ in which arm $a$ is played (`pullCount`). For every arm $i$ and every $s \ge 0$
with $s \le N_i(H_n)$, the mean $\hat\mu_{i,s}(H_n)$ of the first $s$ rewards of arm $i$ read off
$H_n$ (`histMean`) is the mean of the first $s$ entries of the stack of arm $i$:

$$\hat\mu_{i,s}(H_n) = \frac{1}{s} \sum_{m=0}^{s-1} x_{m,i},$$

both sides being $0$ for $s = 0$.

Source: A. Garivier and O. Cappé, *The KL-UCB Algorithm for Bounded Stochastic Bandits and
Beyond*, Proceedings of the 24th Annual Conference on Learning Theory, PMLR 19 (2011), 359–376,
Section 2, p. 362 (states
$S_a(t) = \sum_{s \le t} \mathbf{1}\{A_s = a\} X_s = \sum_{s=1}^{N_a(t)} X_{a,s}$: the rewards
collected from action $a$ up to time $t$ are its first $N_a(t)$ rewards); the source states it
for the sum of all of them, while here it is the mean of the first $s \le N_i(H_n)$ of them for
a deterministic policy, with positions counted from $0$. The publisher's copy, the version read:
<https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf> -/
theorem histMean_detRun (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) {n s : ℕ}
    {i : Fin k} (hs : s ≤ pullCount i (detRun f x n)) :
    histMean (detRun f x n) s i = (∑ m ∈ range s, x m i) / s := by
  unfold histMean
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  rw [nthReward_detRun, ite_eq_left ((mem_range.1 hm).trans_le hs)]

/-- **Arms of a deterministic run.** Let $k$ be a natural number, let $f = (f_t)_{t \ge 0}$ be a
deterministic policy, which plays the arm $f_t(h) \in \{0, \dots, k - 1\}$ after a history $h$ of
$t$ rounds, let $x$ be real reward stacks and let $H_n$ be the history of $n$ rounds that $f$
produces on $x$ (`detRun`): round $t + 1$ plays the arm $a = f_t(H_t)$ and receives the entry
$x_{N_a(H_t), a}$ of the stack of arm $a$, where $N_a(h)$ is the number of rounds of $h$ in which
arm $a$ is played. Then for every $n$ and every $u < n$, the arm played in round $u + 1$ of $H_n$
is $f_u(H_u)$, the choice of $f$ after the first $u$ rounds.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 2.1, p. 1082 (states that an algorithm samples at each time step $t$ an arm
$a_t$, and that its selection may depend on the history, the actions and rewards up to time
$t - 1$); here the selection in round $u + 1$ is the deterministic function $f_u$ of the history
of the first $u$ rounds. The publisher's copy, the version read:
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>

In Lean, round $u + 1$ is the coordinate `u : Fin n` of the history. -/
theorem detRun_apply_fst (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ) :
    ∀ (n : ℕ) (u : Fin n), (detRun f x n u).1 = f u (detRun f x u)
  | 0, u => u.elim0
  | n + 1, u => by
    induction u using Fin.lastCases with
    | last => rw [detRun_succ, Fin.snoc_last]; rfl
    | cast u => rw [detRun_succ, Fin.snoc_castSucc]; exact detRun_apply_fst f x n u

end Cslib.MachineLearning.Bandit
