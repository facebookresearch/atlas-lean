/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.UCB.Basic
public import MathlibExt.Probability.HoeffdingBounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A bandit that is one of finitely many given models

Suppose the true bandit is one of finitely many given models. How much
exploration is still needed, and which arms are ever worth a try?

**Setting.** $\iota$ is a finite nonempty set of $K$ arms and $\Theta$ a finite set of models, each
with a vector of means $m_\theta : \iota \to \mathbb{R}$; $\theta^*$ is the true model, $\mu =
m_{\theta^*}$, $\mu^* = \max_j \mu_j$ and $\Delta_i = \mu^* - \mu_i$. The rewards follow the
reward-stack model: arm $i$ has a stack $x_0(i), x_1(i), \dots$, and the $(s + 1)$-th play of arm
$i$ receives $x_s(i)$, whenever it happens. After $N_i(t)$ plays of arm $i$ before round $t$, with
empirical mean $\hat\mu_i(t)$, a model $\theta$ is compatible if $|m_\theta(i) - \hat\mu_i(t)| \le
\sqrt{c/(2 N_i(t))}$ for every arm with $N_i(t) \ge 1$. An mUCB policy is any map from rounds and
stacks to arms that, whenever some model is compatible, plays a best arm of a compatible model with
the largest best mean (ties by any rule). For a suboptimal arm $i$, consider the models $\theta$
with $\max_j m_\theta(j) \ge \mu^*$ and $m_\theta(i) = \max_j m_\theta(j)$. The set $\mathcal{A}$
consists of the suboptimal arms for which such a model exists. The gap $\Gamma_i$ is the least
$m_\theta(i) - \mu_i$ over these models, or $0$ if there are none.

* `plays`, `empMean`, `bestMean`, `possible`: $N_i(t)$, $\hat\mu_i(t)$, $\max_j v(j)$ and the
  compatible models.
* `IsModelUCB`: the condition on an mUCB policy; `bestArm`, `mucbChoice`, `mucbHistory`, `modelUCB`:
  one such policy.
* `goodBest`, `modelGap`: the models at least as good as the true one whose best arm is $i$, and
  $\Gamma_i$.
* `isModelUCB_modelUCB`: `modelUCB` is an mUCB policy, and its arm in round $t$ depends only on the
  stack entries at the positions before $t$.
* `modelGap_ge`: for $i \in \mathcal{A}$, $\Gamma_i \ge \Delta_i$, so for $c \ge 0$
  $\Delta_i(1 + 2c/\Gamma_i^2) \le \Delta_i(1 + 2c/\Delta_i^2)$.
* `plays_le`: if the true model stays compatible in every round $t < n$ and $c \ge 0$, a suboptimal
  arm outside $\mathcal{A}$ is never played in the first $n$ rounds, and an arm $i \in \mathcal{A}$
  is played at most $1 + 2c/\Gamma_i^2$ times.
* `stack_event_prob`: let the entries within each stack be independent random variables in $[0, 1]$
  almost surely, each with mean $\mu_i$ for arm $i$. For $n \ge 1$ and $0 < \delta \le 1$, the event
  that every arm's first $N$ entries average within $\sqrt{\log(2Kn/\delta)/(2N)}$ of its mean for
  every $1 \le N \le n$ is measurable and has probability at least $1 - \delta$.
* `regret_le`: for $c \ge 0$, if the first $N$ entries of each stack average within $\sqrt{c/(2N)}$
  of its true mean for every $1 \le N \le n$, the regret of an mUCB policy with that $c$ in $n$
  rounds is at most $\sum_{i \in \mathcal{A}} \Delta_i (1 + 2c/\Gamma_i^2)$.
* `regret_prob`: with the stacks of `stack_event_prob` and $c = \log(2Kn/\delta)$, this regret bound
  holds on a measurable event of probability at least $1 - \delta$.

**Reading.** On the event of the stack bounds through $n$ with the same $c \ge 0$ as the mUCB
policy, an arm that is best in no model at least as good as the true one is not tried in the first
$n$ rounds, and the regret bound sums only over the set $\mathcal{A}$, a subset of the suboptimal
arms, with gaps $\Gamma_i$ at least as large as $\Delta_i$; term by term it is never larger than the
same sum with the gaps $\Delta_i$.

## References

* M. G. Azar, A. Lazaric and E. Brunskill, *Sequential transfer in multi-armed bandit with finite
  set of models*, Advances in Neural Information Processing Systems (NeurIPS 2013).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
* F. Bach, *Learning Theory from First Principles*, MIT Press, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.KnownModels

open Finset Real MeasureTheory ProbabilityTheory

variable {ι Θ : Type*}

/-- **Number of plays of an arm before a round.** For a sequence of arms $a_0, a_1, \dots$ in a set
$\iota$, a round $t$ and an arm $i$, the number $N_i(t)$ of rounds $s < t$ with $a_s = i$.

Source: the number of plays $T_i(t)$ of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*,
Cambridge University Press, 2020; written here for a sequence of arms. -/
def plays [DecidableEq ι] (a : ℕ → ι) (t : ℕ) (i : ι) : ℕ :=
  ((range t).filter fun s => a s = i).card

/-- **Empirical mean of an arm in the reward-stack model.** For a sequence of arms, reward stacks
$x$, in which $x_s(i)$ is the reward of the $(s + 1)$-th play of arm $i$, a round $t$ and an arm
$i$, with $N = N_i(t)$ the number of plays of $i$ before round $t$, the number
$\hat\mu_i(t) = (x_0(i) + \dots + x_{N-1}(i)) / N$, read as $0$ when $N = 0$.

Source: the empirical mean in the reward-stack model of T. Lattimore and Cs. Szepesvári, *Bandit
Algorithms*, Cambridge University Press, 2020, Section 4.6; written here for a sequence of arms. -/
noncomputable def empMean [DecidableEq ι] (a : ℕ → ι) (x : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  UCB.empMean (fun s => x s i) (plays a t i)

/-- **Largest entry of a vector.** For a finite nonempty set $\iota$ and $v : \iota \to \mathbb{R}$,
the number $\max_i v(i)$.

Source: introduced here as notation. -/
noncomputable def bestMean [Fintype ι] [Nonempty ι] (v : ι → ℝ) : ℝ := univ.sup' univ_nonempty v

/-- **Models compatible with the empirical means.** For a finite set $\Theta$ of models with mean
vectors $m_\theta : \iota \to \mathbb{R}$, a number $c$, a sequence of arms, reward stacks $x$ and a
round $t$, the models $\theta$ such that $|m_\theta(i) - \hat\mu_i(t)| \le \sqrt{c / (2 N_i(t))}$
for every arm $i$ with $N_i(t) \ge 1$; arms not played yet constrain nothing. For $c < 0$ the square
root is read as $0$.

Source: the set of models compatible with the observations of the policy mUCB of M. G. Azar, A.
Lazaric and E. Brunskill, *Sequential transfer in multi-armed bandit with finite set of models*,
Advances in Neural Information Processing Systems (NeurIPS 2013); written here with the widths
$\sqrt{c / (2 N)}$. -/
noncomputable def possible [DecidableEq ι] [Fintype Θ] (c : ℝ) (m : Θ → ι → ℝ) (a : ℕ → ι)
    (x : ℕ → ι → ℝ) (t : ℕ) : Finset Θ := by
  classical
  exact univ.filter fun θ => ∀ i, 1 ≤ plays a t i →
    |m θ i - empMean a x t i| ≤ √(c / (2 * plays a t i))

/-- **mUCB policies.** For a finite set $\Theta$ of models with mean vectors $m_\theta$, a number
$c$ and a finite nonempty set $\iota$ of arms, a map $A$ from rounds and reward stacks to arms is an
mUCB policy if, in every round $t$ and for all stacks $x$ for which some model is compatible with
the empirical means of the arms played by $A$ before round $t$, it plays an arm $i$ with
$m_\theta(i) = \max_j m_\theta(j)$ for a compatible model $\theta$ whose largest mean is the largest
among the compatible models. When no model is compatible, the arm is arbitrary, and ties may be
broken by any rule. Nothing requires $A$ to read only the earlier rewards: the condition concerns
the arms played, for all stacks.

Source: the choice rule of the policy mUCB of M. G. Azar, A. Lazaric and E. Brunskill, *Sequential
transfer in multi-armed bandit with finite set of models*, Advances in Neural Information Processing
Systems (NeurIPS 2013); written here as a property of any map from rounds and stacks to arms, with
any rule for ties. -/
structure IsModelUCB [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] (c : ℝ)
    (m : Θ → ι → ℝ) (A : ℕ → (ℕ → ι → ℝ) → ι) : Prop where
  /-- When some model is compatible, the arm is a best arm of a compatible model whose largest mean
  is the largest. -/
  choice : ∀ t x, (possible c m (fun s => A s x) x t).Nonempty →
    ∃ θ ∈ possible c m (fun s => A s x) x t,
      (∀ θ' ∈ possible c m (fun s => A s x) x t, bestMean (m θ') ≤ bestMean (m θ)) ∧
        m θ (A t x) = bestMean (m θ)

/-- **Models at least as good as the true one whose best arm is a given arm.** For mean vectors
$m_\theta$, $\theta \in \Theta$, a true model $\theta^*$ and an arm $i$, the models $\theta$ with
$\max_j m_\theta(j) \ge \max_j m_{\theta^*}(j)$ and $m_\theta(i) = \max_j m_\theta(j)$.

Source: the models that define the gaps $\Gamma_i$ of M. G. Azar, A. Lazaric and E. Brunskill,
*Sequential transfer in multi-armed bandit with finite set of models*, Advances in Neural
Information Processing Systems (NeurIPS 2013); written here as a finite set. -/
noncomputable def goodBest [Fintype ι] [Nonempty ι] [Fintype Θ] (m : Θ → ι → ℝ) (θs : Θ) (i : ι) :
    Finset Θ := by
  classical
  exact univ.filter fun θ => bestMean (m θs) ≤ bestMean (m θ) ∧ m θ i = bestMean (m θ)

/-- **The gap of an arm against the models.** For mean vectors $m_\theta$, a true model $\theta^*$
with means $\mu = m_{\theta^*}$ and an arm $i$, the number
$\Gamma_i = \min_\theta (m_\theta(i) - \mu_i)$ over the models $\theta$ with
$\max_j m_\theta(j) \ge \max_j \mu_j$ whose best arm is $i$, read as $0$ when there is no such
model.

Source: the gap $\Gamma_i$ of M. G. Azar, A. Lazaric and E. Brunskill, *Sequential transfer in
multi-armed bandit with finite set of models*, Advances in Neural Information Processing Systems
(NeurIPS 2013); written here with the value $0$ for the empty minimum. -/
noncomputable def modelGap [Fintype ι] [Nonempty ι] [Fintype Θ] (m : Θ → ι → ℝ) (θs : Θ)
    (i : ι) : ℝ :=
  if h : (goodBest m θs i).Nonempty then (goodBest m θs i).inf' h (fun θ => m θ i - m θs i)
  else 0

/-- **A best arm of a vector.** For a finite nonempty set $\iota$ and $v : \iota \to \mathbb{R}$, a
fixed arm $i$ with $v(i) = \max_j v(j)$.

Source: introduced here as notation. -/
noncomputable def bestArm [Fintype ι] [Nonempty ι] (v : ι → ℝ) : ι :=
  Classical.choose (exists_max_image univ v univ_nonempty)

/-- **The arm chosen by mUCB from earlier arms.** For mean vectors $m_\theta$, a number $c$, a
sequence of earlier arms, reward stacks $x$ and a round $t$: if some model is compatible with the
empirical means, a best arm of a fixed compatible model with the largest best mean; otherwise a
fixed arm.

Source: the choice of the policy mUCB of M. G. Azar, A. Lazaric and E. Brunskill, *Sequential
transfer in multi-armed bandit with finite set of models*, Advances in Neural Information Processing
Systems (NeurIPS 2013); written here with fixed choices for ties. -/
noncomputable def mucbChoice [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] (c : ℝ)
    (m : Θ → ι → ℝ) (a : ℕ → ι) (x : ℕ → ι → ℝ) (t : ℕ) : ι :=
  if h : (possible c m a x t).Nonempty then
    bestArm (m (Classical.choose (exists_max_image (possible c m a x t)
      (fun θ => bestMean (m θ)) h)))
  else Classical.arbitrary ι

/-- **Arms played by mUCB before a round.** For mean vectors $m_\theta$, a number $c$ and reward
stacks $x$, the sequence whose entries at the rounds $s < t$ are the arms chosen in these rounds
from the arms of the rounds before them; its other entries are a fixed arm.

Source: introduced here as notation. -/
noncomputable def mucbHistory [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] (c : ℝ)
    (m : Θ → ι → ℝ) (x : ℕ → ι → ℝ) : ℕ → ℕ → ι
  | 0 => fun _ => Classical.arbitrary ι
  | t + 1 => Function.update (mucbHistory c m x t) t (mucbChoice c m (mucbHistory c m x t) x t)

/-- **The mUCB policy.** For mean vectors $m_\theta$ of finitely many models and a number $c$, the
policy that plays in round $t$, if some model is compatible with the empirical means of the arms
played before, a best arm of a fixed compatible model with the largest best mean, and otherwise a
fixed arm.

Source: the policy mUCB of M. G. Azar, A. Lazaric and E. Brunskill, *Sequential transfer in
multi-armed bandit with finite set of models*, Advances in Neural Information Processing Systems
(NeurIPS 2013); written here with fixed choices for ties. -/
noncomputable def modelUCB [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] (c : ℝ)
    (m : Θ → ι → ℝ) (t : ℕ) (x : ℕ → ι → ℝ) : ι :=
  mucbChoice c m (mucbHistory c m x t) x t

-- The plays, the empirical means and the possible models of round `t` depend only on the arms of
-- the rounds before `t`.
private theorem possible_congr [DecidableEq ι] [Fintype Θ] {c : ℝ} {m : Θ → ι → ℝ}
    {a a' : ℕ → ι} {x : ℕ → ι → ℝ} {t : ℕ} (h : ∀ s < t, a s = a' s) :
    possible c m a x t = possible c m a' x t := by
  have hp : ∀ i, plays a t i = plays a' t i := fun i => by
    unfold plays
    rw [filter_congr fun s hs => by rw [h s (mem_range.1 hs)]]
  have he : ∀ i, empMean a x t i = empMean a' x t i := fun i => by
    unfold empMean; rw [hp]
  ext θ
  simp only [possible, mem_filter, mem_univ, true_and, hp, he]

-- The possible models of round `t` read the stacks only at the positions before `t`.
private theorem possible_congr_stack [DecidableEq ι] [Fintype Θ] {c : ℝ} {m : Θ → ι → ℝ}
    {a : ℕ → ι} {x x' : ℕ → ι → ℝ} {t : ℕ} (h : ∀ s < t, x s = x' s) :
    possible c m a x t = possible c m a x' t := by
  have hp : ∀ i, plays a t i ≤ t := fun i => (card_filter_le _ _).trans (card_range t).le
  have he : ∀ i, empMean a x t i = empMean a x' t i := fun i => by
    unfold empMean UCB.empMean
    exact congrArg (· / _) (sum_congr rfl fun s hs =>
      congrFun (h s ((mem_range.1 hs).trans_le (hp i))) i)
  ext θ
  simp only [possible, mem_filter, mem_univ, true_and, he]

-- The history holds the arms played before.
private theorem mucbHistory_eq [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] (c : ℝ)
    (m : Θ → ι → ℝ) (x : ℕ → ι → ℝ) :
    ∀ t s, s < t → mucbHistory c m x t s = modelUCB c m s x := by
  intro t
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
    intro s hs
    simp only [mucbHistory]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
    · rw [Function.update_of_ne (by omega), ih s h]
    · rw [Function.update_self]; rfl

-- Stacks that agree before position `t` give the same history.
private theorem mucbHistory_congr [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] (c : ℝ)
    (m : Θ → ι → ℝ) {x x' : ℕ → ι → ℝ} :
    ∀ t, (∀ s < t, x s = x' s) → mucbHistory c m x t = mucbHistory c m x' t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have h' : ∀ s < t, x s = x' s := fun s hs => h s (by omega)
    simp only [mucbHistory, ih h']
    congr 1
    simp only [mucbChoice, possible_congr_stack h']

-- The best arm of a vector attains its best mean.
private theorem bestArm_spec [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    v (bestArm v) = bestMean v :=
  le_antisymm (le_sup' v (mem_univ _))
    (sup'_le _ _ fun j _ => (Classical.choose_spec (exists_max_image univ v univ_nonempty)).2 j
      (mem_univ j))

/-- **The mUCB policy satisfies the condition of an mUCB policy, and its arm in round $t$ depends
only on the entries of the reward stacks at the positions before $t$.** For a finite set of models
with mean vectors $m_\theta$, a finite nonempty set of arms and a number $c$, the policy that plays
in round $t$ a best arm of a fixed compatible model with the largest best mean (and a fixed arm when
no model is compatible) is an mUCB policy, and two stacks $x, x'$ with $x_s = x'_s$ for every
$s < t$ give the same arm in round $t$.

Source: the policy mUCB of M. G. Azar, A. Lazaric and E. Brunskill, *Sequential transfer in
multi-armed bandit with finite set of models*, Advances in Neural Information Processing Systems
(NeurIPS 2013). Derived here: its dependence on the stack entries before round $t$ only. -/
theorem isModelUCB_modelUCB [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] (c : ℝ)
    (m : Θ → ι → ℝ) :
    IsModelUCB c m (modelUCB c m) ∧
      ∀ t (x x' : ℕ → ι → ℝ), (∀ s < t, x s = x' s) → modelUCB c m t x = modelUCB c m t x' := by
  refine ⟨⟨fun t x hne => ?_⟩, fun t x x' h => ?_⟩
  swap
  · simp only [modelUCB, mucbHistory_congr c m t h, mucbChoice, possible_congr_stack h]
  have hP : possible c m (fun s => modelUCB c m s x) x t = possible c m (mucbHistory c m x t) x t :=
    possible_congr fun s hs => (mucbHistory_eq c m x t s hs).symm
  rw [hP] at hne ⊢
  have hspec := Classical.choose_spec (exists_max_image (possible c m (mucbHistory c m x t) x t)
    (fun θ => bestMean (m θ)) hne)
  refine ⟨_, hspec.1, fun θ' hθ' => hspec.2 θ' hθ', ?_⟩
  simp only [modelUCB, mucbChoice, hne, ↓reduceDIte]
  exact bestArm_spec _

/-- **For a suboptimal arm $i$ that is best in some model at least as good as the true one, the gap
$\Gamma_i$ against the models is at least the gap $\Delta_i$, so for $c \ge 0$ the term
$\Delta_i (1 + 2c/\Gamma_i^2)$ is at most $\Delta_i (1 + 2c/\Delta_i^2)$.** Let $\Theta$ be a finite
set of models with mean vectors $m_\theta$ on a finite nonempty set of arms, $\theta^*$ the true
model, $\mu = m_{\theta^*}$, $\mu^* = \max_j \mu_j$ and $\Delta_i = \mu^* - \mu_i$. Let $i$ be an
arm with $\mu_i < \mu^*$ such that some model $\theta$ with $\max_j m_\theta(j) \ge \mu^*$ has
$m_\theta(i) = \max_j m_\theta(j)$, and let $\Gamma_i$ be the least $m_\theta(i) - \mu_i$ over these
models. Then $\Delta_i \le \Gamma_i$, and for every $c \ge 0$,
$$\Delta_i \Big(1 + \frac{2c}{\Gamma_i^2}\Big) \le \Delta_i \Big(1 + \frac{2c}{\Delta_i^2}\Big).$$

Source: in substance, the comparison $\Gamma_i \ge \Delta_i$ is in the analysis of mUCB of M. G.
Azar, A. Lazaric and E. Brunskill, *Sequential transfer in multi-armed bandit with finite set of
models*, Advances in Neural Information Processing Systems (NeurIPS 2013). Derived here: the
inequality between the two terms, for $c \ge 0$. -/
theorem modelGap_ge [Fintype ι] [Nonempty ι] [Fintype Θ] {m : Θ → ι → ℝ} {θs : Θ} {i : ι}
    (hi : m θs i < bestMean (m θs)) (hne : (goodBest m θs i).Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    bestMean (m θs) - m θs i ≤ modelGap m θs i ∧
      (bestMean (m θs) - m θs i) * (1 + 2 * c / modelGap m θs i ^ 2) ≤
        (bestMean (m θs) - m θs i) * (1 + 2 * c / (bestMean (m θs) - m θs i) ^ 2) := by
  classical
  have hle : bestMean (m θs) - m θs i ≤ modelGap m θs i := by
    simp only [modelGap, hne, ↓reduceDIte]
    refine le_inf' _ _ fun θ hθ => ?_
    simp only [goodBest, mem_filter, mem_univ, true_and] at hθ
    linarith [hθ.1, hθ.2]
  refine ⟨hle, ?_⟩
  have hΔ : 0 < bestMean (m θs) - m θs i := sub_pos.2 hi
  apply mul_le_mul_of_nonneg_left _ hΔ.le
  gcongr

/-- **If the true model stays compatible with the empirical means in every round $t < n$, an mUCB
policy never plays in the first $n$ rounds a suboptimal arm that is best in no model at least as
good as the true one, and plays every other suboptimal arm $i$ at most $1 + 2c/\Gamma_i^2$ times,
for $c \ge 0$.** Let $\Theta$ be a finite set of models with mean vectors $m_\theta$ on a finite
nonempty set of arms, $\theta^*$ the true model, $\mu = m_{\theta^*}$ and $\mu^* = \max_j \mu_j$.
Let $x$ be reward stacks, $c \ge 0$ and $A$ an mUCB policy with widths $\sqrt{c / (2N)}$, and let
$N_i(t)$ and $\hat\mu_i(t)$ be the number of plays and the empirical mean of arm $i$ before round
$t$. Assume that $|\hat\mu_i(t) - \mu_i| \le \sqrt{c / (2 N_i(t))}$ for every round $t < n$ and
every arm $i$ with $N_i(t) \ge 1$. Then for every arm $i$ with $\mu_i < \mu^*$:

1. if no model $\theta$ with $\max_j m_\theta(j) \ge \mu^*$ has $m_\theta(i) = \max_j m_\theta(j)$,
   then $N_i(n) = 0$;
2. otherwise $N_i(n) \le 1 + 2c/\Gamma_i^2$, where $\Gamma_i$ is the least $m_\theta(i) - \mu_i$
   over these models.

Source: the policy and, in substance, bounds of this form with the gaps $\Gamma_i$ and the reduced
set of arms are from M. G. Azar, A. Lazaric and E. Brunskill, *Sequential transfer in multi-armed
bandit with finite set of models*, Advances in Neural Information Processing Systems (NeurIPS 2013).
Derived here: the constants. -/
theorem plays_le [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] {c : ℝ} (hc : 0 ≤ c)
    {m : Θ → ι → ℝ} {θs : Θ} {A : ℕ → (ℕ → ι → ℝ) → ι} (hA : IsModelUCB c m A)
    {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ t < n, ∀ i, 1 ≤ plays (fun s => A s x) t i →
      |empMean (fun s => A s x) x t i - m θs i| ≤ √(c / (2 * plays (fun s => A s x) t i)))
    (i : ι) (hi : m θs i < bestMean (m θs)) :
    (goodBest m θs i = ∅ → plays (fun s => A s x) n i = 0) ∧
      ((goodBest m θs i).Nonempty →
        (plays (fun s => A s x) n i : ℝ) ≤ 1 + 2 * c / modelGap m θs i ^ 2) := by
  classical
  -- the true model is possible before round `n`
  have hposs : ∀ t < n, θs ∈ possible c m (fun s => A s x) x t := by
    intro t ht
    simp only [possible, mem_filter, mem_univ, true_and]
    intro j hj
    rw [abs_sub_comm]
    exact hx t ht j hj
  -- an arm played before round `n` is the best arm of a good possible model
  have hgood : ∀ t < n, A t x = i →
      ∃ θ ∈ goodBest m θs i, θ ∈ possible c m (fun s => A s x) x t := by
    intro t ht hAt
    obtain ⟨θ, hθ, hmax, hbest⟩ := hA.choice t x ⟨θs, hposs t ht⟩
    refine ⟨θ, ?_, hθ⟩
    simp only [goodBest, mem_filter, mem_univ, true_and]
    exact ⟨hmax θs (hposs t ht), hAt ▸ hbest⟩
  refine ⟨fun hempty => ?_, fun hne => ?_⟩
  · simp only [plays]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t ht hAt
    obtain ⟨θ, hθ, -⟩ := hgood t (mem_range.1 ht) hAt
    rw [hempty] at hθ
    exact absurd hθ (Finset.notMem_empty θ)
  · have hΓ := (modelGap_ge hi hne hc).1
    have hΓpos : 0 < modelGap m θs i := lt_of_lt_of_le (sub_pos.2 hi) hΓ
    -- a play with `N ≥ 1` earlier plays has `N ≤ 2 c / Γ²`
    have hbound : ∀ t < n, A t x = i → 1 ≤ plays (fun s => A s x) t i →
        (plays (fun s => A s x) t i : ℝ) ≤ 2 * c / modelGap m θs i ^ 2 := by
      intro t ht hAt hN
      obtain ⟨θ, hθg, hθp⟩ := hgood t ht hAt
      have h1 : |m θ i - empMean (fun s => A s x) x t i| ≤
          √(c / (2 * plays (fun s => A s x) t i)) := by
        simp only [possible, mem_filter, mem_univ, true_and] at hθp
        exact hθp i hN
      have h2 := hx t ht i hN
      have hΓle : modelGap m θs i ≤ m θ i - m θs i := by
        simp only [modelGap, hne, ↓reduceDIte]
        exact inf'_le _ hθg
      have h3 : modelGap m θs i ≤ 2 * √(c / (2 * plays (fun s => A s x) t i)) := by
        have := abs_le.1 h1
        have := abs_le.1 h2
        linarith
      have hN0 : (0 : ℝ) < plays (fun s => A s x) t i := by exact_mod_cast hN
      have h5 := pow_le_pow_left₀ hΓpos.le h3 2
      rw [mul_pow, sq_sqrt (by positivity)] at h5
      rw [le_div_iff₀ (by positivity)]
      have h6 : 2 ^ 2 * (c / (2 * (plays (fun s => A s x) t i : ℝ))) *
          plays (fun s => A s x) t i = 2 * c := by
        field_simp
      nlinarith
    have hnonneg : 0 ≤ 2 * c / modelGap m θs i ^ 2 := by positivity
    set S := (range n).filter fun s => A s x = i with hSdef
    rcases S.eq_empty_or_nonempty with hS | hS
    · have h0 : plays (fun s => A s x) n i = 0 := by
        simp only [plays]; rw [← hSdef, hS, card_empty]
      rw [h0]; push_cast; linarith
    · obtain ⟨t₀, ht₀, hmax⟩ : ∃ t₀ ∈ S, ∀ s ∈ S, s ≤ t₀ :=
        ⟨_, S.max'_mem hS, fun s hs => S.le_max' s hs⟩
      have ht₀' := ht₀
      rw [hSdef, mem_filter, mem_range] at ht₀'
      have hins : S = insert t₀ ((range t₀).filter fun s => A s x = i) := by
        ext s
        simp only [hSdef, mem_insert, mem_filter, mem_range]
        constructor
        · rintro ⟨hs, hAs⟩
          have hle : s ≤ t₀ := hmax s (by simp [hSdef, hs, hAs])
          rcases lt_or_eq_of_le hle with h | h
          · exact Or.inr ⟨h, hAs⟩
          · exact Or.inl h
        · rintro (rfl | ⟨hs, hAs⟩)
          · exact ht₀'
          · exact ⟨hs.trans ht₀'.1, hAs⟩
      have hcount : plays (fun s => A s x) n i = plays (fun s => A s x) t₀ i + 1 := by
        simp only [plays]
        rw [← hSdef, hins, card_insert_of_notMem (by simp)]
      rcases Nat.eq_zero_or_pos (plays (fun s => A s x) t₀ i) with h0 | hpos
      · rw [hcount, h0]; push_cast; linarith
      · have := hbound t₀ ht₀'.1 ht₀'.2 hpos
        rw [hcount]; push_cast; linarith

/-- **For $K \ge 1$ arms with independent random variables within each reward stack, taking values
in $[0, 1]$ almost surely and having the mean $\mu_i$ of that arm, $n \ge 1$ and $0 < \delta \le 1$,
the event that the average of the first $N$ entries of every stack is within
$\sqrt{\log(2Kn/\delta)/(2N)}$ of its mean for every $1 \le N \le n$ is measurable and has
probability at least $1 - \delta$.** Let $\iota$ be a finite set of $K \ge 1$ arms and $X_s(i)$, $s
\ge 0$, $i \in \iota$, real random variables on a probability space; assume that for every $N$ and
every arm $i$ the variables $X_0(i), \dots, X_{N-1}(i)$ are independent, that every $X_s(i)$ is
measurable, lies in $[0, 1]$ almost surely and has the mean $\mu_i$. Let $\log$ be the natural
logarithm. Then the event $$\Big\{\Big|\frac{X_0(i) + \dots + X_{N-1}(i)}{N} - \mu_i\Big| \le
\sqrt{\frac{\log(2Kn/\delta)}{2N}} \text{ for every arm } i \text{ and every } 1 \le N \le n\Big\}$$
is measurable and has probability at least $1 - \delta$.

Source: in substance, the simultaneous confidence bounds of mUCB of M. G. Azar, A. Lazaric and E.
Brunskill, *Sequential transfer in multi-armed bandit with finite set of models*, Advances in Neural
Information Processing Systems (NeurIPS 2013); Hoeffding's inequality for averages: F. Bach,
*Learning Theory from First Principles*, MIT Press, 2024, Section 1.2.1, Corollary 1.1, for each arm
and each $N$, with a union bound. Derived here: the constant. -/
theorem stack_event_prob [Fintype ι] [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ι → Ω → ℝ}
    (hind : ∀ N i, iIndepFun (fun s : Fin N => X s i) P) (hmeas : ∀ s i, Measurable (X s i))
    (hX : ∀ s i, ∀ᵐ ω ∂P, X s i ω ∈ Set.Icc (0 : ℝ) 1) {μ : ι → ℝ}
    (hμ : ∀ s i, ∫ ω, X s i ω ∂P = μ i) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    MeasurableSet {ω | ∀ i, ∀ N ∈ Icc 1 n,
      |(∑ s ∈ range N, X s i ω) / N - μ i| ≤ √(log (2 * Fintype.card ι * n / δ) / (2 * N))} ∧
    1 - δ ≤ P.real {ω | ∀ i, ∀ N ∈ Icc 1 n,
      |(∑ s ∈ range N, X s i ω) / N - μ i| ≤
        √(log (2 * Fintype.card ι * n / δ) / (2 * N))} := by
  classical
  set K := Fintype.card ι with hKdef
  set c := log (2 * K * n / δ) with hcdef
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Fintype.card_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 ≤ c := log_nonneg (by rw [le_div_iff₀ hδ0]; nlinarith)
  set E := {ω | ∀ i, ∀ N ∈ Icc 1 n,
    |(∑ s ∈ range N, X s i ω) / N - μ i| ≤ √(c / (2 * N))} with hEdef
  have hEeq : E = ⋂ i, ⋂ N ∈ Icc 1 n,
      {ω | |(∑ s ∈ range N, X s i ω) / N - μ i| ≤ √(c / (2 * N))} := by
    ext ω; simp only [hEdef, Set.mem_iInter, Set.mem_ofPred_eq]
  have hmeasE : MeasurableSet E := by
    rw [hEeq]
    refine MeasurableSet.iInter fun i => Finset.measurableSet_biInter _ fun N _ =>
      measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp
      (((Finset.measurable_sum _ fun s _ => hmeas s i).div_const _).sub_const _)
  refine ⟨hmeasE, ?_⟩
  -- each deviation, by Hoeffding's inequality
  have hB : ∀ i, ∀ N ∈ Icc 1 n, P.real {ω | √(c / (2 * N)) ≤
      |(∑ s ∈ range N, X s i ω) / N - μ i|} ≤ δ / (K * n) := by
    intro i N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (mem_Icc.1 hN).1
    have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le (hind N i)
      (fun s => (hmeas s i).aemeasurable) (fun s => hX s i) (t := √(c / (2 * N)))
      (sqrt_nonneg _)
    have e : ∀ ω, (1 / (N : ℝ)) * ∑ s : Fin N, X s i ω -
        (1 / (N : ℝ)) * ∑ s : Fin N, ∫ ω, X s i ω ∂P =
          (∑ s ∈ range N, X s i ω) / N - μ i := by
      intro ω
      rw [Fin.sum_univ_eq_sum_range (fun s => X s i ω) N]
      simp only [hμ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp only [e] at h
    refine h.trans (le_of_eq ?_)
    rw [sq_sqrt (by positivity), sub_zero, one_pow, div_one,
      show -2 * (N : ℝ) * (c / (2 * N)) = -c by field_simp, exp_neg, hcdef,
      exp_log (by positivity)]
    field_simp
  have hsum : P.real Eᶜ ≤ δ := by
    have hsub : Eᶜ ⊆ ⋃ i, ⋃ N ∈ Icc 1 n, {ω | √(c / (2 * N)) ≤
        |(∑ s ∈ range N, X s i ω) / N - μ i|} := by
      intro ω hω
      simp only [hEdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨i, N, hN, h⟩ := hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨i, N, hN, (not_le.1 h).le⟩
    calc P.real Eᶜ ≤ P.real (⋃ i, ⋃ N ∈ Icc 1 n, {ω | √(c / (2 * N)) ≤
          |(∑ s ∈ range N, X s i ω) / N - μ i|}) := measureReal_mono hsub
      _ ≤ ∑ i, P.real (⋃ N ∈ Icc 1 n, {ω | √(c / (2 * N)) ≤
          |(∑ s ∈ range N, X s i ω) / N - μ i|}) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i, ∑ N ∈ Icc 1 n, P.real {ω | √(c / (2 * N)) ≤
          |(∑ s ∈ range N, X s i ω) / N - μ i|} :=
        sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i : ι, ∑ _N ∈ Icc 1 n, δ / (K * n) :=
        sum_le_sum fun i _ => sum_le_sum fun N hN => hB i N hN
      _ = δ := by
        rw [sum_const, sum_const, Nat.card_Icc, card_univ, ← hKdef, nsmul_eq_mul, nsmul_eq_mul,
          Nat.add_sub_cancel]
        field_simp
  have h1 := measureReal_union_le (μ := P) E Eᶜ
  rw [Set.union_compl_self, probReal_univ] at h1
  linarith

/-- **If for every $1 \le N \le n$ the averages of the first $N$ entries of every reward stack are
within $\sqrt{c/(2N)}$ of the means of the true model, $c \ge 0$, the regret of an mUCB policy using
this $c$ in the first $n$ rounds is at most $\sum_{i \in \mathcal{A}} \Delta_i (1 + 2c/\Gamma_i^2)$,
a sum over the suboptimal arms that are best in some model at least as good as the true one.** Let
$\Theta$ be a finite set of models with mean vectors $m_\theta$ on a finite nonempty set of arms,
$\theta^*$ the true model, $\mu = m_{\theta^*}$, $\mu^* = \max_j \mu_j$ and $\Delta_i = \mu^* -
\mu_i$. Let $\mathcal{A}$ be the set of arms $i$ with $\mu_i < \mu^*$ for which some model $\theta$
with $\max_j m_\theta(j) \ge \mu^*$ has $m_\theta(i) = \max_j m_\theta(j)$, and for $i \in
\mathcal{A}$ let $\Gamma_i$ be the least $m_\theta(i) - \mu_i$ over these models. Let $x$ be reward
stacks with $|(x_0(i) + \dots + x_{N-1}(i))/N - \mu_i| \le \sqrt{c/(2N)}$ for every arm $i$ and
every $1 \le N \le n$, and $A$ an mUCB policy with widths $\sqrt{c/(2N)}$. Then $$\sum_{t < n}
(\mu^* - \mu_{A_t}) \le \sum_{i \in \mathcal{A}} \Delta_i \Big(1 + \frac{2c}{\Gamma_i^2}\Big).$$

Source: in substance, regret bounds of this form over the reduced set of arms are from M. G. Azar,
A. Lazaric and E. Brunskill, *Sequential transfer in multi-armed bandit with finite set of models*,
Advances in Neural Information Processing Systems (NeurIPS 2013). Derived here: the constants. -/
theorem regret_le [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] {m : Θ → ι → ℝ}
    {θs : Θ} {c : ℝ} (hc : 0 ≤ c) {A : ℕ → (ℕ → ι → ℝ) → ι} (hA : IsModelUCB c m A)
    {x : ℕ → ι → ℝ} {n : ℕ}
    (hx : ∀ i, ∀ N ∈ Icc 1 n, |(∑ s ∈ range N, x s i) / N - m θs i| ≤ √(c / (2 * N))) :
    ∑ t ∈ range n, (bestMean (m θs) - m θs (A t x)) ≤
      ∑ i ∈ univ.filter (fun i => m θs i < bestMean (m θs) ∧ (goodBest m θs i).Nonempty),
        (bestMean (m θs) - m θs i) * (1 + 2 * c / modelGap m θs i ^ 2) := by
  classical
  have hrun : ∀ t < n, ∀ i, 1 ≤ plays (fun s => A s x) t i →
      |empMean (fun s => A s x) x t i - m θs i| ≤ √(c / (2 * plays (fun s => A s x) t i)) := by
    intro t ht i hN
    have hle : plays (fun s => A s x) t i ≤ n :=
      ((card_filter_le _ _).trans (card_range t).le).trans ht.le
    exact hx i _ (mem_Icc.2 ⟨hN, hle⟩)
  have hΔ0 : ∀ i, 0 ≤ bestMean (m θs) - m θs i := fun i => sub_nonneg.2 (le_sup' _ (mem_univ i))
  -- the regret, arm by arm
  have hsplit : ∑ t ∈ range n, (bestMean (m θs) - m θs (A t x)) =
      ∑ i, (plays (fun s => A s x) n i : ℝ) * (bestMean (m θs) - m θs i) := by
    rw [← sum_fiberwise (range n) (fun t => A t x)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul]
    rfl
  rw [hsplit, ← sum_filter_add_sum_filter_not univ
    (fun i => m θs i < bestMean (m θs) ∧ (goodBest m θs i).Nonempty)]
  have hrest : ∑ i ∈ univ.filter (fun i => ¬ (m θs i < bestMean (m θs) ∧
      (goodBest m θs i).Nonempty)), (plays (fun s => A s x) n i : ℝ) *
        (bestMean (m θs) - m θs i) ≤ 0 := by
    refine sum_nonpos fun i hi => ?_
    rw [mem_filter] at hi
    by_cases hlt : m θs i < bestMean (m θs)
    · have hempty : goodBest m θs i = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 fun h => hi.2 ⟨hlt, h⟩
      rw [(plays_le hc hA hrun i hlt).1 hempty]
      simp
    · have : bestMean (m θs) - m θs i ≤ 0 := by linarith [not_lt.1 hlt]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) this
  have hkey : ∑ i ∈ univ.filter (fun i => m θs i < bestMean (m θs) ∧
      (goodBest m θs i).Nonempty), (plays (fun s => A s x) n i : ℝ) *
        (bestMean (m θs) - m θs i) ≤
      ∑ i ∈ univ.filter (fun i => m θs i < bestMean (m θs) ∧ (goodBest m θs i).Nonempty),
        (bestMean (m θs) - m θs i) * (1 + 2 * c / modelGap m θs i ^ 2) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_filter] at hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((plays_le hc hA hrun i hi.2.1).2 hi.2.2) (hΔ0 i)
  linarith

/-- **For $K \ge 1$ arms with independent random variables within each reward stack, taking values
in $[0, 1]$ almost surely and having the true mean of that arm, $n \ge 1$ rounds and $0 < \delta \le
1$, on a measurable event of probability at least $1 - \delta$ the regret of every mUCB policy with
$c = \log(2Kn/\delta)$ in the first $n$ rounds is at most $\sum_{i \in \mathcal{A}} \Delta_i (1 +
2c/\Gamma_i^2)$.** Let $\Theta$ be a finite set of models with mean vectors $m_\theta$ on a finite
set of $K \ge 1$ arms, $\theta^*$ the true model, $\mu = m_{\theta^*}$, $\mu^* = \max_j \mu_j$ and
$\Delta_i = \mu^* - \mu_i$. Let $\mathcal{A}$ be the set of arms $i$ with $\mu_i < \mu^*$ for which
some model $\theta$ with $\max_j m_\theta(j) \ge \mu^*$ has $m_\theta(i) = \max_j m_\theta(j)$, and
for $i \in \mathcal{A}$ let $\Gamma_i$ be the least $m_\theta(i) - \mu_i$ over these models. Let
$X_s(i)$ be random reward stacks such that for every $N$ and every arm $i$ the variables $X_0(i),
\dots, X_{N-1}(i)$ are independent, and every $X_s(i)$ is measurable, lies in $[0, 1]$ almost surely
and has the mean $\mu_i$. Let $A$ be an mUCB policy with widths $\sqrt{c/(2N)}$, $c =
\log(2Kn/\delta)$. Then the event that $|(X_0(i) + \dots + X_{N-1}(i))/N - \mu_i| \le \sqrt{c/(2N)}$
for every arm $i$ and every $1 \le N \le n$ is measurable, has probability at least $1 - \delta$,
and on it $$\sum_{t < n} (\mu^* - \mu_{A_t}) \le \sum_{i \in \mathcal{A}} \Delta_i \Big(1 +
\frac{2c}{\Gamma_i^2}\Big).$$

Source: the policy and, in substance, high-probability regret bounds of this form over the reduced
set of arms are from M. G. Azar, A. Lazaric and E. Brunskill, *Sequential transfer in multi-armed
bandit with finite set of models*, Advances in Neural Information Processing Systems (NeurIPS 2013);
Hoeffding's inequality for averages: F. Bach, *Learning Theory from First Principles*, MIT Press,
2024, Section 1.2.1, Corollary 1.1. Derived here: the constants. -/
theorem regret_prob [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Θ] {m : Θ → ι → ℝ}
    {θs : Θ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ι → Ω → ℝ} (hind : ∀ N i, iIndepFun (fun s : Fin N => X s i) P)
    (hmeas : ∀ s i, Measurable (X s i)) (hX : ∀ s i, ∀ᵐ ω ∂P, X s i ω ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ s i, ∫ ω, X s i ω ∂P = m θs i) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {A : ℕ → (ℕ → ι → ℝ) → ι}
    (hA : IsModelUCB (log (2 * Fintype.card ι * n / δ)) m A) :
    MeasurableSet {ω | ∀ i, ∀ N ∈ Icc 1 n, |(∑ s ∈ range N, X s i ω) / N - m θs i| ≤
      √(log (2 * Fintype.card ι * n / δ) / (2 * N))} ∧
    1 - δ ≤ P.real {ω | ∀ i, ∀ N ∈ Icc 1 n, |(∑ s ∈ range N, X s i ω) / N - m θs i| ≤
      √(log (2 * Fintype.card ι * n / δ) / (2 * N))} ∧
    ∀ ω ∈ {ω | ∀ i, ∀ N ∈ Icc 1 n, |(∑ s ∈ range N, X s i ω) / N - m θs i| ≤
      √(log (2 * Fintype.card ι * n / δ) / (2 * N))},
      ∑ t ∈ range n, (bestMean (m θs) - m θs (A t fun s i => X s i ω)) ≤
        ∑ i ∈ univ.filter (fun i => m θs i < bestMean (m θs) ∧ (goodBest m θs i).Nonempty),
          (bestMean (m θs) - m θs i) *
            (1 + 2 * log (2 * Fintype.card ι * n / δ) / modelGap m θs i ^ 2) := by
  obtain ⟨h1, h2⟩ := stack_event_prob hind hmeas hX hμ hn hδ0 hδ1
  have hK : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ log (2 * Fintype.card ι * n / δ) :=
    log_nonneg (by rw [le_div_iff₀ hδ0]; nlinarith)
  exact ⟨h1, h2, fun ω hω => regret_le hc hA hω⟩

end Cslib.MachineLearning.Bandit.KnownModels
