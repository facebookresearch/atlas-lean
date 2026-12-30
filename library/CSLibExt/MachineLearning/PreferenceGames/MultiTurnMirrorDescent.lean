/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.MachineLearning.HedgeHoeffding
public import MathlibExt.GameTheory.RegularizedReplicatorConvergence
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.InformationTheory.Pinsker

/-!
# Self-play mirror descent in a multi-turn preference game

A multi-turn preference game has finite sets `S` of states and `Y` of actions, `H` turns, an
initial law `ν`, transition probabilities `p_h(x' | x, y)` and a preference `P(x, x')` between
final states with `P(x, x') + P(x', x) = 1` (`Game`); the bounds below assume
`|P(x, x') - 1/2| ≤ D/2`, which holds with `D = 1` when `0 ≤ P ≤ 1`. Two policies are compared
by the expected preference score of the final state of one over the final state of an independent
trajectory of the other (`preference`), a probability when `P` takes values in `[0, 1]`, regularized
by `α` times the divergences of the two policies from a reference policy `μ`
(`regularizedPreference`); an equilibrium is a policy whose regularized preference over every policy
is at least `1/2` (`IsEquilibrium`). Self-play mirror descent (`mtpo`) updates a policy at every
turn and state by `π'(y) ∝ μ(y)^{αη} π(y)^{1-αη} exp (η Q(y))`, where `Q` are the regularized action
values of `π` against itself.

* `divergence_mtpo_le`: one step decreases the divergence from an equilibrium by the factor
  `1 - αη` up to a second-order term; the action values of the iterates have oscillation at most
  `min (D 2^{H-1-h}) (D + α (H-1-h) log (1/m))`, where `m` is a lower bound of `μ`; with the steps
  `2 / (α (t + 2))` the divergence of an equilibrium from the iterate `t ≥ 1` is at most
  `2 H s² / (α² (t + 1))`, `s` being the oscillation bound at the first turn; and two equilibria
  agree at every state that both reach.

The laws of the states are defined by recursion on the turns (`stateLaw`); they are the marginal
laws of the trajectory. The existence of an equilibrium is not formalized here: the theorem
assumes one.

## References

* L. Shani, A. Rosenberg, A. Cassel, O. Lang, D. Calandriello, A. Zipori, H. Noga, O. Keller, B.
  Piot, I. Szpektor, A. Hassidim, Y. Matias and R. Munos, *Multi-turn Reinforcement Learning from
  Preference Human Feedback*, arXiv:2405.14655, version of 2 December 2024 (read: Sections 3 and 4
  and their proofs in the appendix).
-/

@[expose] public section

open Finset
open Real (log exp)

namespace Cslib.MachineLearning.PreferenceGame.MultiTurn

/-- **A multi-turn preference game.** Finite sets $S$ of states and $Y$ of actions, a number $H$ of
turns, the law $\nu$ of the initial state, the probabilities $p_h(x' \mid x, y)$ of the next state
$x'$ after the action $y$ in the state $x$ at the turn $h$, and a preference $P(x, x')$ between
final states with $P(x, x') + P(x', x) = 1$.

Source: the multi-turn preference model of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D.
Calandriello, A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R.
Munos, *Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version
of 2 December 2024 (read: Section 3). -/
structure Game (S Y : Type*) [Fintype S] where
  /-- The number `H` of turns. -/
  horizon : ℕ
  /-- The law `ν` of the initial state. -/
  init : S → ℝ
  /-- The probability `p_h(x' | x, y)` of the state `x'` after the action `y` in the state `x` at
  turn `h`. -/
  trans : ℕ → S → Y → S → ℝ
  /-- The preference score `P(x, x')` of the final state `x` over `x'`, the probability that `x` is
  preferred to `x'` when `P` takes values in `[0, 1]`. -/
  pref : S → S → ℝ
  /-- The initial law is nonnegative. -/
  init_nonneg : ∀ x, 0 ≤ init x
  /-- The initial law has total mass `1`. -/
  sum_init : ∑ x, init x = 1
  /-- The transition probabilities are nonnegative. -/
  trans_nonneg : ∀ h x y x', 0 ≤ trans h x y x'
  /-- The transition probabilities have total mass `1`. -/
  sum_trans : ∀ h x y, ∑ x', trans h x y x' = 1
  /-- `P(x, x') + P(x', x) = 1`. -/
  pref_add : ∀ x x', pref x x' + pref x' x = 1

variable {S Y : Type*} [Fintype S] [Fintype Y]

/-- **Policy of a multi-turn game.** Let $S$ and $Y$ be finite sets of states and actions. A family
$\pi_h(y \mid x)$ of real numbers, for turns $h \in \mathbb{N}$, states $x$ and actions $y$, is a
policy when $\pi_h(y \mid x) \ge 0$ and $\sum_y \pi_h(y \mid x) = 1$ for every $h$ and $x$.

Source: introduced here as notation. -/
def IsPolicy (π : ℕ → S → Y → ℝ) : Prop :=
  (∀ h x y, 0 ≤ π h x y) ∧ ∀ h x, ∑ y, π h x y = 1

/-- **Law of the state at each turn of a multi-turn game.** Let a multi-turn preference game have
finite sets $S$ of states and $Y$ of actions, $H$ turns, an initial law $\nu$ on $S$, transition
weights $p_h(x' \mid x, y)$ and a preference $P(x, x')$ between final states. For a policy $\pi$,
$d^\pi_0 = \nu$ and $d^\pi_{h+1}(x') = \sum_x \sum_y d^\pi_h(x)\, \pi_h(y \mid x)\, p_h(x' \mid x,
y)$. When $\nu$, the policy and the transitions are probability vectors, $d^\pi_h$ is the law of the
state at the turn $h$.

Source: introduced here. -/
noncomputable def stateLaw (G : Game S Y) (π : ℕ → S → Y → ℝ) : ℕ → S → ℝ
  | 0 => G.init
  | h + 1 => fun x' => ∑ x, ∑ y, stateLaw G π h x * π h x y * G.trans h x y x'

/-- **Kullback–Leibler divergence of two real vectors.** For real vectors $p$ and $q$ indexed by a
finite set $Y$, $\mathrm{KL}(p \,\|\, q) = \sum_y p(y) \log (p(y) / q(y))$, where $p(y)/q(y)$ is
read as $0$ when $q(y) = 0$, and $\log x$ means $\log |x|$ for $x \ne 0$ and $\log 0 = 0$; another
name for `MathlibExt.GameTheory.RegularizedReplicator.relEntropy`.

Source: introduced here as notation. -/
noncomputable abbrev kl (p q : Y → ℝ) : ℝ :=
  MathlibExt.GameTheory.RegularizedReplicator.relEntropy p q

/-- **Divergence of two policies of a multi-turn game.** Let a multi-turn preference game have
finite sets $S$ of states and $Y$ of actions, $H$ turns, an initial law $\nu$ on $S$, transition
weights $p_h(x' \mid x, y)$ and a preference $P(x, x')$ between final states. For policies $\pi$ and
$\pi'$, $$\mathcal{D}(\pi \,\|\, \pi') = \sum_{h < H} \sum_x d^\pi_h(x)\, \mathrm{KL}(\pi_h(\cdot
\mid x) \,\|\, \pi'_h(\cdot \mid x)),$$ where $d^\pi_h$ is the law of the state at the turn $h$
under $\pi$ and $\mathrm{KL}(p \,\|\, q) = \sum_y p(y) \log (p(y)/q(y))$.

Source: the divergence of policies of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D. Calandriello,
A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R. Munos,
*Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version of 2
December 2024, Section 3, where Lemma 3.1 shows that it is the Kullback–Leibler divergence of the
laws of the trajectories when the second policy has full support (not formalized here). -/
noncomputable def divergence (G : Game S Y) (π π' : ℕ → S → Y → ℝ) : ℝ :=
  ∑ h ∈ range G.horizon, ∑ x, stateLaw G π h x * kl (π h x) (π' h x)

/-- **Preference of a final state over the final state of a policy.** Let a multi-turn preference
game have finite sets $S$ of states and $Y$ of actions, $H$ turns, an initial law $\nu$ on $S$,
transition weights $p_h(x' \mid x, y)$ and a preference $P(x, x')$ between final states. For a
policy $\pi'$ with law $d^{\pi'}_H$ of the final state and a state $x$, the preference of $x$ over
the final state of $\pi'$ is $\sum_{x'} P(x, x')\, d^{\pi'}_H(x')$.

Source: introduced here as notation. -/
noncomputable def prefAgainst (G : Game S Y) (π' : ℕ → S → Y → ℝ) (x : S) : ℝ :=
  ∑ x', G.pref x x' * stateLaw G π' G.horizon x'

/-- **Preference between two policies of a multi-turn game.** Let a multi-turn preference game have
finite sets $S$ of states and $Y$ of actions, $H$ turns, an initial law $\nu$ on $S$, transition
weights $p_h(x' \mid x, y)$ and a preference $P(x, x')$ between final states. For policies $\pi$ and
$\pi'$ with laws $d^\pi_H$ and $d^{\pi'}_H$ of the final state, $\mathcal{P}(\pi \succ \pi') =
\sum_x \sum_{x'} d^\pi_H(x)\, d^{\pi'}_H(x')\, P(x, x')$: when the laws are probability vectors, the
expected preference score of the final state of $\pi$ over the final state of an independent
trajectory of $\pi'$, a probability when $P$ takes values in $[0, 1]$.

Source: the preference between policies of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D.
Calandriello, A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R.
Munos, *Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version
of 2 December 2024 (read: Section 3). -/
noncomputable def preference (G : Game S Y) (π π' : ℕ → S → Y → ℝ) : ℝ :=
  ∑ x, stateLaw G π G.horizon x * prefAgainst G π' x

/-- **Regularized preference between two policies of a multi-turn game.** For a multi-turn
preference game, a real number $\alpha$ and a reference policy $\mu$, the regularized preference of
$\pi$ over $\pi'$ is $\mathcal{P}_\alpha(\pi \succ \pi') = \mathcal{P}(\pi \succ \pi') - \alpha\,
\mathcal{D}(\pi \,\|\, \mu) + \alpha\, \mathcal{D}(\pi' \,\|\, \mu)$, where $\mathcal{P}$ is the
preference between the policies and $\mathcal{D}$ their divergence.

Source: the regularized preference of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D. Calandriello,
A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R. Munos,
*Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version of 2
December 2024 (read: Section 3). -/
noncomputable def regularizedPreference (G : Game S Y) (α : ℝ) (μ π π' : ℕ → S → Y → ℝ) : ℝ :=
  preference G π π' - α * divergence G π μ + α * divergence G π' μ

/-- **Equilibrium of a regularized multi-turn preference game.** For a multi-turn preference game, a
real number $\alpha$ and a reference policy $\mu$, a policy $\pi^\star$, with probability vectors
$\pi^\star_h(\cdot \mid x)$, is an equilibrium when $\mathcal{P}_\alpha(\pi^\star \succ \pi') \ge
1/2$ for every such policy $\pi'$, where $\mathcal{P}_\alpha$ is the regularized preference.

Source: the equilibrium of the regularized game of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D.
Calandriello, A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R.
Munos, *Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version
of 2 December 2024 (read: Section 3). -/
def IsEquilibrium (G : Game S Y) (α : ℝ) (μ π : ℕ → S → Y → ℝ) : Prop :=
  IsPolicy π ∧ ∀ π', IsPolicy π' → 1 / 2 ≤ regularizedPreference G α μ π π'

/-- **Regularized value of a policy in a multi-turn game.** Let a multi-turn preference game have
finite sets $S$ of states and $Y$ of actions, $H$ turns, an initial law $\nu$ on $S$, transition
weights $p_h(x' \mid x, y)$ and a preference $P(x, x')$ between final states. For a real number
$\alpha$, a reference policy $\mu$, a policy $\pi$ and a final reward $r$ on $S$, $V_h = r$ for $h
\ge H$ and, for $h < H$, $$V_h(x) = \sum_y \pi_h(y \mid x) \sum_{x'} p_h(x' \mid x, y)\,
V_{h+1}(x') - \alpha\, \mathrm{KL}(\pi_h(\cdot \mid x) \,\|\, \mu_h(\cdot \mid x)),$$ with
$\mathrm{KL}(p \,\|\, q) = \sum_y p(y) \log (p(y)/q(y))$.

Source: the regularized value of a policy of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D.
Calandriello, A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R.
Munos, *Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version
of 2 December 2024 (read: Section 4), here for any final reward $r$. -/
noncomputable def value (G : Game S Y) (α : ℝ) (μ π : ℕ → S → Y → ℝ) (r : S → ℝ) (h : ℕ)
    (x : S) : ℝ :=
  if _hh : h < G.horizon then
    ∑ y, π h x y * ∑ x', G.trans h x y x' * value G α μ π r (h + 1) x' - α * kl (π h x) (μ h x)
  else r x
termination_by G.horizon - h
decreasing_by omega

/-- **Regularized action value of a policy in a multi-turn game.** For a multi-turn preference game
with transition weights $p_h(x' \mid x, y)$, a real number $\alpha$, a reference policy $\mu$, a
policy $\pi$ and a final reward $r$, let $V_h$ be the regularized value of $\pi$. The action value
is $Q_h(x, y) = \sum_{x'} p_h(x' \mid x, y)\, V_{h+1}(x')$.

Source: adapted from the regularized action values of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D.
Calandriello, A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R.
Munos, *Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version
of 2 December 2024 (read: Section 4): here without the divergence at the present turn, which does
not depend on the action, and for any final reward $r$. -/
noncomputable def qValue (G : Game S Y) (α : ℝ) (μ π : ℕ → S → Y → ℝ) (r : S → ℝ) (h : ℕ) (x : S)
    (y : Y) : ℝ :=
  ∑ x', G.trans h x y x' * value G α μ π r (h + 1) x'

/-- **One step of self-play mirror descent in a multi-turn preference game.** For a multi-turn
preference game, real numbers $\alpha$ and $\eta$, a reference policy $\mu$ and a policy $\pi$, let
$Q^\pi_h(x, y)$ be the regularized action value of $\pi$ for the final reward $x \mapsto \sum_{x'}
P(x, x')\, d^\pi_H(x')$. The step is $$\pi'_h(y \mid x) = \frac{\mu_h(y \mid x)^{\alpha \eta}\,
\pi_h(y \mid x)^{1 - \alpha \eta}\, e^{\eta Q^\pi_h(x, y)}}{\sum_{y'} \mu_h(y' \mid x)^{\alpha
\eta}\, \pi_h(y' \mid x)^{1 - \alpha \eta}\, e^{\eta Q^\pi_h(x, y')}},$$ with the real powers $u^a =
e^{a \log u}$ for $u > 0$, $0^a = 0$ for $a \ne 0$, $0^0 = 1$ and $u^a = |u|^a \cos(a \pi)$ for $u <
0$, and the quotient read as $0$ when the denominator is $0$.

Source: the update of the algorithm MTPO of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D.
Calandriello, A. Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R.
Munos, *Multi-turn Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version
of 2 December 2024 (read: Section 4), without the divergence at the present turn in the action
values, which does not change the update. -/
noncomputable def step (G : Game S Y) (α η : ℝ) (μ π : ℕ → S → Y → ℝ) : ℕ → S → Y → ℝ :=
  fun h x y =>
    μ h x y ^ (α * η) * π h x y ^ (1 - α * η) * exp (η * qValue G α μ π (prefAgainst G π) h x y) /
      ∑ z, μ h x z ^ (α * η) * π h x z ^ (1 - α * η) *
        exp (η * qValue G α μ π (prefAgainst G π) h x z)

/-- **Self-play mirror descent for a multi-turn preference game.** Let a game be given, with a
preference $P$ between final states, a reference policy $\mu$ with positive probabilities and
$\alpha > 0$. For a policy $\pi$ let $Q^\pi_h(x, y)$ be the expected preference of the final state
over the final state of an independent trajectory of $\pi$, minus $\alpha$ times the divergences of
$\pi$ from $\mu$ at the later turns, after the action $y$ in the state $x$ at the turn $h$ when
$\pi$ is followed afterwards. The step of size $\eta$ from $\pi$ is the policy
$$\pi'_h(y \mid x) = \frac{\mu_h(y \mid x)^{\alpha \eta}\, \pi_h(y \mid x)^{1 - \alpha \eta}\,
  e^{\eta Q^\pi_h(x, y)}}{\sum_{y'} \mu_h(y' \mid x)^{\alpha \eta}\, \pi_h(y' \mid x)^{1 - \alpha
  \eta}\, e^{\eta Q^\pi_h(x, y')}}.$$

The iterates are $\pi_0 = \mu$ and, for $t \ge 0$, the step $\pi_{t+1}$ of size
$\eta_t = 2 / (\alpha (t + 2))$ from $\pi_t$.

Source: the algorithm is that of L. Shani, A. Rosenberg, A. Cassel, O. Lang, D. Calandriello, A.
Zipori, H. Noga, O. Keller, B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R. Munos, *Multi-turn
Reinforcement Learning from Preference Human Feedback*, arXiv:2405.14655, version of 2 December 2024
(Section 4) (read: Section 4), without the divergence of the present turn in the action values,
which does not change the update. -/
noncomputable def mtpo (G : Game S Y) (α : ℝ) (μ : ℕ → S → Y → ℝ) : ℕ → ℕ → S → Y → ℝ
  | 0 => μ
  | t + 1 => step G α (2 / (α * (t + 2))) μ (mtpo G α μ t)

/-! ### State laws and preferences -/

private theorem stateLaw_spec (G : Game S Y) {π : ℕ → S → Y → ℝ} (hπ : IsPolicy π) :
    ∀ h, (∀ x, 0 ≤ stateLaw G π h x) ∧ ∑ x, stateLaw G π h x = 1
  | 0 => ⟨G.init_nonneg, G.sum_init⟩
  | h + 1 => by
    obtain ⟨h0, h1⟩ := stateLaw_spec G hπ h
    refine ⟨fun x' ↦ sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (h0 x) (hπ.1 h x y)) (G.trans_nonneg h x y x'), ?_⟩
    simp only [stateLaw]
    rw [sum_comm]
    calc ∑ x, ∑ x', ∑ y, stateLaw G π h x * π h x y * G.trans h x y x'
        = ∑ x, ∑ y, stateLaw G π h x * π h x y * ∑ x', G.trans h x y x' := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_comm]
          exact sum_congr rfl fun y _ ↦ by rw [mul_sum]
      _ = 1 := by
          simp only [G.sum_trans, mul_one, ← mul_sum, hπ.2, h1]

-- `𝒫(π ≻ π) = 1/2`.
private theorem preference_self (G : Game S Y) {π : ℕ → S → Y → ℝ} (hπ : IsPolicy π) :
    preference G π π = 1 / 2 := by
  obtain ⟨h0, h1⟩ := stateLaw_spec G hπ G.horizon
  set d := stateLaw G π G.horizon
  have e1 : preference G π π = ∑ x, ∑ x', d x * d x' * G.pref x x' := by
    simp only [preference, prefAgainst, mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ by ring
  have e2 : preference G π π = ∑ x, ∑ x', d x * d x' * G.pref x' x := by
    rw [e1, sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ by ring
  have e3 : ∑ x, ∑ x', d x * d x' * (G.pref x x' + G.pref x' x) = 1 := by
    simp only [G.pref_add, mul_one, ← mul_sum, h1]
  have e4 : ∑ x, ∑ x', d x * d x' * (G.pref x x' + G.pref x' x) =
      (∑ x, ∑ x', d x * d x' * G.pref x x') + ∑ x, ∑ x', d x * d x' * G.pref x' x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  linarith

/-! ### Values -/

-- The value at a turn `h < H`.
private theorem value_of_lt (G : Game S Y) (α : ℝ) (μ π : ℕ → S → Y → ℝ) (r : S → ℝ) {h : ℕ}
    (hh : h < G.horizon) (x : S) :
    value G α μ π r h x = ∑ y, π h x y * qValue G α μ π r h x y - α * kl (π h x) (μ h x) := by
  rw [value]
  simp only [hh, ↓reduceDIte, qValue]

/-- **At or after the last turn, the regularized value is the final reward.** For a multi-turn
preference game with $H$ turns, a real number $\alpha$, policies $\mu$ and $\pi$ and a final reward
$r$, the regularized value of $\pi$ satisfies $V_h(x) = r(x)$ for every turn $h \ge H$ and every
state $x$.

Source: derived here. -/
theorem value_of_le (G : Game S Y) (α : ℝ) (μ π : ℕ → S → Y → ℝ) (r : S → ℝ) {h : ℕ}
    (hh : G.horizon ≤ h) (x : S) : value G α μ π r h x = r x := by
  rw [value]
  simp only [show ¬h < G.horizon by omega, ↓reduceDIte]

-- The value difference identity: for every `σ`, the regularized value of `σ` minus that of `π`
-- is the sum over the turns of the advantages of `σ` over `π`, averaged over the states of `σ`.
private theorem value_diff (G : Game S Y) (α : ℝ) (μ σ π : ℕ → S → Y → ℝ) (r : S → ℝ) :
    ∑ x, stateLaw G σ G.horizon x * r x - α * divergence G σ μ -
        ∑ x, G.init x * value G α μ π r 0 x =
      ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x *
        (∑ y, (σ h x y - π h x y) * qValue G α μ π r h x y + α * kl (π h x) (μ h x) -
          α * kl (σ h x) (μ h x)) := by
  set A : ℕ → ℝ := fun h ↦ ∑ x, stateLaw G σ h x * value G α μ π r h x
  have hstep : ∀ h ∈ range G.horizon, A (h + 1) - A h = ∑ x, stateLaw G σ h x *
      (∑ y, (σ h x y - π h x y) * qValue G α μ π r h x y + α * kl (π h x) (μ h x)) := by
    intro h hh
    have hh' := mem_range.1 hh
    have e1 : A (h + 1) = ∑ x, stateLaw G σ h x * ∑ y, σ h x y * qValue G α μ π r h x y := by
      simp only [A, stateLaw, qValue, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x' _ ↦ by ring
    have e2 : A h = ∑ x, stateLaw G σ h x *
        (∑ y, π h x y * qValue G α μ π r h x y - α * kl (π h x) (μ h x)) := by
      simp only [A]
      exact sum_congr rfl fun x _ ↦ by rw [value_of_lt G α μ π r hh' x]
    rw [e1, e2, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [sub_mul, sum_sub_distrib]
    ring
  have tel := sum_range_sub A G.horizon
  rw [sum_congr rfl hstep] at tel
  have hAH : A G.horizon = ∑ x, stateLaw G σ G.horizon x * r x := by
    simp only [A]
    exact sum_congr rfl fun x _ ↦ by rw [value_of_le G α μ π r le_rfl x]
  have hA0 : A 0 = ∑ x, G.init x * value G α μ π r 0 x := rfl
  rw [← hAH, ← hA0, show A G.horizon - α * divergence G σ μ - A 0 =
    (A G.horizon - A 0) - α * divergence G σ μ by ring, ← tel]
  simp only [divergence, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ ↦ sum_congr rfl fun x _ ↦ ?_
  ring

-- The regularized preference of `σ` over `π`, minus `1/2`, is the sum of the advantages of `σ`
-- over `π` for the reward `prefAgainst G π`.
private theorem regularizedPreference_sub_half (G : Game S Y) (α : ℝ) (μ : ℕ → S → Y → ℝ)
    {σ π : ℕ → S → Y → ℝ} (hπ : IsPolicy π) :
    regularizedPreference G α μ σ π - 1 / 2 =
      ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x *
        (∑ y, (σ h x y - π h x y) * qValue G α μ π (prefAgainst G π) h x y +
          α * kl (π h x) (μ h x) - α * kl (σ h x) (μ h x)) := by
  have hσ := value_diff G α μ σ π (prefAgainst G π)
  have hπ' := value_diff G α μ π π (prefAgainst G π)
  have h0 : ∑ h ∈ range G.horizon, ∑ x, stateLaw G π h x *
      (∑ y, (π h x y - π h x y) * qValue G α μ π (prefAgainst G π) h x y +
        α * kl (π h x) (μ h x) - α * kl (π h x) (μ h x)) = 0 := by
    simp
  rw [h0] at hπ'
  have hself := preference_self G hπ
  simp only [preference] at hself
  simp only [regularizedPreference, preference]
  linarith

/-! ### One step of mirror descent -/

-- Hoeffding's lemma for a finite law `π` and a function `g` of oscillation at most `b`.
private theorem log_sum_exp_le [Nonempty Y] {π g : Y → ℝ} {b η : ℝ} (hπ : ∀ y, 0 < π y)
    (hs : ∑ y, π y = 1) (hη : 0 ≤ η) (hb : ∀ y y', |g y - g y'| ≤ b) :
    log (∑ y, π y * exp (η * g y)) ≤ η * ∑ y, π y * g y + η ^ 2 * b ^ 2 / 8 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb y₀ y₀)
  rcases hb0.eq_or_lt with hbz | hbpos
  · have hg : ∀ y, g y = g y₀ := fun y ↦ by
      have := hb y y₀
      rw [← hbz] at this
      linarith [abs_nonpos_iff.1 this]
    simp only [hg, ← sum_mul, hs, one_mul, Real.log_exp, ← hbz]
    nlinarith
  set M := univ.sup' univ_nonempty g
  have hM : ∀ y, g y ≤ M := fun y ↦ le_sup' g (mem_univ y)
  obtain ⟨yM, -, hyM⟩ := exists_mem_eq_sup' univ_nonempty g
  have hyM' : M = g yM := hyM
  set ℓ : Y → ℝ := fun y ↦ (M - g y) / b
  have hℓ0 : ∀ y, 0 ≤ ℓ y := fun y ↦ div_nonneg (by linarith [hM y]) hbpos.le
  have hℓ1 : ∀ y, ℓ y ≤ 1 := fun y ↦ by
    rw [div_le_one hbpos, hyM']
    exact (le_abs_self _).trans (hb yM y)
  set e := Fintype.equivFin Y
  have hn : 0 < Fintype.card Y := Fintype.card_pos
  have key := Hedge.total_update_le_hoeffding (η := η * b) (w := fun i ↦ π (e.symm i))
    (ℓ := fun i ↦ ℓ (e.symm i)) (fun i ↦ hπ _) hn (mul_nonneg hη hbpos.le) (fun i ↦ hℓ0 _)
    (fun i ↦ hℓ1 _)
  have htot : Hedge.total (fun i ↦ π (e.symm i)) = 1 := by
    rw [Hedge.total, Equiv.sum_comp e.symm π, hs]
  have hround : Hedge.roundLoss (fun i ↦ π (e.symm i)) (fun i ↦ ℓ (e.symm i)) =
      ∑ y, π y * ℓ y := by
    rw [Hedge.roundLoss, htot, div_one]
    exact Equiv.sum_comp e.symm (fun y ↦ π y * ℓ y)
  have hupd : Hedge.total (Hedge.update (η * b) (fun i ↦ π (e.symm i)) (fun i ↦ ℓ (e.symm i))) =
      ∑ y, π y * exp (-(η * b) * ℓ y) := by
    rw [Hedge.total]
    exact Equiv.sum_comp e.symm (fun y ↦ π y * exp (-(η * b) * ℓ y))
  rw [htot, hround, hupd, one_mul] at key
  have hexp : ∀ y, π y * exp (η * g y) = exp (η * M) * (π y * exp (-(η * b) * ℓ y)) := fun y ↦ by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    simp only [ℓ]
    field_simp
    ring
  have hpos : 0 < ∑ y, π y * exp (-(η * b) * ℓ y) :=
    sum_pos (fun y _ ↦ mul_pos (hπ y) (Real.exp_pos _)) univ_nonempty
  rw [sum_congr rfl fun y _ ↦ hexp y, ← mul_sum, Real.log_mul (Real.exp_pos _).ne' hpos.ne',
    Real.log_exp]
  have hlog := Real.log_le_log hpos key
  rw [Real.log_exp] at hlog
  have hl' : ∑ y, π y * ℓ y = (M - ∑ y, π y * g y) / b := by
    simp only [ℓ, mul_div_assoc']
    rw [← sum_div, show ∑ y, π y * (M - g y) = M - ∑ y, π y * g y by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]]
  rw [hl'] at hlog
  have : η * b * ((M - ∑ y, π y * g y) / b) = η * (M - ∑ y, π y * g y) := by
    field_simp
  nlinarith [this]


-- One step of mirror descent at one state: the divergence from `σ` decreases by the factor
-- `1 - αη`, up to the advantage of `π` over `σ` and Hoeffding's second-order term.
private theorem kl_step_le [Nonempty Y] {σ π μ Q : Y → ℝ} {α η b : ℝ} (hσ0 : ∀ y, 0 ≤ σ y)
    (hσ1 : ∑ y, σ y = 1) (hπ : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1) (hμ : ∀ y, 0 < μ y)
    (hη : 0 ≤ η)
    (hb : ∀ y y', |(Q y - α * log (π y / μ y)) - (Q y' - α * log (π y' / μ y'))| ≤ b) :
    kl σ (fun y ↦ μ y ^ (α * η) * π y ^ (1 - α * η) * exp (η * Q y) /
      ∑ z, μ z ^ (α * η) * π z ^ (1 - α * η) * exp (η * Q z)) ≤
    (1 - α * η) * kl σ π + η * (∑ y, (π y - σ y) * Q y + α * kl σ μ - α * kl π μ) +
      η ^ 2 * b ^ 2 / 8 := by
  have hw : ∀ y, μ y ^ (α * η) * π y ^ (1 - α * η) * exp (η * Q y) =
      π y * exp (η * (Q y - α * log (π y / μ y))) := by
    intro y
    rw [Real.rpow_def_of_pos (hμ y), Real.rpow_def_of_pos (hπ y), ← Real.exp_add, ← Real.exp_add,
      Real.log_div (hπ y).ne' (hμ y).ne']
    conv_rhs => arg 1; rw [← Real.exp_log (hπ y)]
    rw [← Real.exp_add]
    congr 1
    ring
  have hfun : (fun y ↦ μ y ^ (α * η) * π y ^ (1 - α * η) * exp (η * Q y) /
      ∑ z, μ z ^ (α * η) * π z ^ (1 - α * η) * exp (η * Q z)) =
      fun y ↦ π y * exp (η * (Q y - α * log (π y / μ y))) /
        ∑ z, π z * exp (η * (Q z - α * log (π z / μ z))) := by
    funext y
    rw [hw y, sum_congr rfl fun z _ ↦ hw z]
  rw [hfun]
  set Z := ∑ z, π z * exp (η * (Q z - α * log (π z / μ z)))
  have hZ : 0 < Z := sum_pos (fun z _ ↦ mul_pos (hπ z) (Real.exp_pos _)) univ_nonempty
  have hterm : ∀ y, σ y * log (σ y / (π y * exp (η * (Q y - α * log (π y / μ y))) / Z)) =
      σ y * log (σ y / π y) - η * (σ y * (Q y - α * log (π y / μ y))) + σ y * log Z := by
    intro y
    rcases (hσ0 y).eq_or_lt with h0 | h0
    · rw [← h0]
      ring
    · have hp : 0 < π y * exp (η * (Q y - α * log (π y / μ y))) := mul_pos (hπ y) (Real.exp_pos _)
      rw [Real.log_div h0.ne' (div_pos hp hZ).ne', Real.log_div hp.ne' hZ.ne',
        Real.log_mul (hπ y).ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div h0.ne' (hπ y).ne']
      ring
  have hkl : kl σ (fun y ↦ π y * exp (η * (Q y - α * log (π y / μ y))) / Z) =
      kl σ π - η * ∑ y, σ y * (Q y - α * log (π y / μ y)) + log Z := by
    simp only [kl, MathlibExt.GameTheory.RegularizedReplicator.relEntropy]
    rw [sum_congr rfl fun y _ ↦ hterm y, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      hσ1, one_mul]
  have hσg : ∑ y, σ y * (Q y - α * log (π y / μ y)) =
      ∑ y, σ y * Q y - α * (kl σ μ - kl σ π) := by
    have : ∀ y, σ y * (Q y - α * log (π y / μ y)) =
        σ y * Q y - α * (σ y * log (σ y / μ y) - σ y * log (σ y / π y)) := by
      intro y
      rcases (hσ0 y).eq_or_lt with h0 | h0
      · rw [← h0]
        ring
      · rw [Real.log_div h0.ne' (hμ y).ne', Real.log_div h0.ne' (hπ y).ne',
          Real.log_div (hπ y).ne' (hμ y).ne']
        ring
    rw [sum_congr rfl fun y _ ↦ this y, sum_sub_distrib, ← mul_sum, sum_sub_distrib]
    rfl
  have hπg : ∑ y, π y * (Q y - α * log (π y / μ y)) = ∑ y, π y * Q y - α * kl π μ := by
    simp only [kl, MathlibExt.GameTheory.RegularizedReplicator.relEntropy, mul_sub,
      sum_sub_distrib, mul_sum]
    exact congrArg _ (sum_congr rfl fun y _ ↦ by ring)
  have hH := log_sum_exp_le (g := fun y ↦ Q y - α * log (π y / μ y)) hπ hπ1 hη hb
  rw [hπg] at hH
  have e : ∑ y, (π y - σ y) * Q y = ∑ y, π y * Q y - ∑ y, σ y * Q y := by
    simp only [sub_mul, sum_sub_distrib]
  rw [hkl, hσg, e]
  linear_combination hH

-- The step keeps policies positive.
private theorem step_spec [Nonempty Y] (G : Game S Y) (α η : ℝ) {μ π : ℕ → S → Y → ℝ}
    (hμ : ∀ h x y, 0 < μ h x y) (hπ : ∀ h x y, 0 < π h x y) :
    (∀ h x y, 0 < step G α η μ π h x y) ∧ IsPolicy (step G α η μ π) := by
  have hnum : ∀ h x y, 0 < μ h x y ^ (α * η) * π h x y ^ (1 - α * η) *
      exp (η * qValue G α μ π (prefAgainst G π) h x y) := fun h x y ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hμ h x y) _) (Real.rpow_pos_of_pos (hπ h x y) _))
      (Real.exp_pos _)
  have hden : ∀ h x, 0 < ∑ z, μ h x z ^ (α * η) * π h x z ^ (1 - α * η) *
      exp (η * qValue G α μ π (prefAgainst G π) h x z) := fun h x ↦
    sum_pos (fun z _ ↦ hnum h x z) univ_nonempty
  have hpos : ∀ h x y, 0 < step G α η μ π h x y := fun h x y ↦ div_pos (hnum h x y) (hden h x)
  refine ⟨hpos, fun h x y ↦ (hpos h x y).le, fun h x ↦ ?_⟩
  simp only [step]
  rw [← sum_div, div_self (hden h x).ne']

-- The iterates are positive policies.
private theorem mtpo_spec [Nonempty Y] (G : Game S Y) (α : ℝ) {μ : ℕ → S → Y → ℝ}
    (hμ1 : IsPolicy μ) (hμ : ∀ h x y, 0 < μ h x y) :
    ∀ t, (∀ h x y, 0 < mtpo G α μ t h x y) ∧ IsPolicy (mtpo G α μ t)
  | 0 => ⟨hμ, hμ1⟩
  | t + 1 => step_spec G α _ hμ (mtpo_spec G α hμ1 hμ t).1

-- **Item 1.** One step of mirror descent from a positive policy.
private theorem div_step_le [Nonempty Y] (G : Game S Y) {α η : ℝ} {μ σ π : ℕ → S → Y → ℝ}
    (hμ : ∀ h x y, 0 < μ h x y) (hσ : IsEquilibrium G α μ σ)
    (hπ1 : IsPolicy π) (hπ : ∀ h x y, 0 < π h x y) (hη : 0 ≤ η) {b : ℕ → S → ℝ}
    (hb : ∀ h < G.horizon, ∀ x y y',
      |(qValue G α μ π (prefAgainst G π) h x y - α * log (π h x y / μ h x y)) -
        (qValue G α μ π (prefAgainst G π) h x y' - α * log (π h x y' / μ h x y'))| ≤ b h x) :
    divergence G σ (step G α η μ π) ≤ (1 - α * η) * divergence G σ π +
      η ^ 2 / 8 * ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x * b h x ^ 2 := by
  have hd := stateLaw_spec G hσ.1
  set adv : ℕ → S → ℝ := fun h x ↦
    ∑ y, (π h x y - σ h x y) * qValue G α μ π (prefAgainst G π) h x y +
      α * kl (σ h x) (μ h x) - α * kl (π h x) (μ h x)
  have hloc : ∀ h ∈ range G.horizon, ∀ x, stateLaw G σ h x * kl (σ h x) (step G α η μ π h x) ≤
      stateLaw G σ h x * ((1 - α * η) * kl (σ h x) (π h x) + η * adv h x +
        η ^ 2 * b h x ^ 2 / 8) := fun h hh x ↦
    mul_le_mul_of_nonneg_left (kl_step_le (hσ.1.1 h x) (hσ.1.2 h x) (hπ h x) (hπ1.2 h x)
      (hμ h x) hη (hb h (mem_range.1 hh) x)) ((hd h).1 x)
  have hadv : ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x * adv h x =
      -(regularizedPreference G α μ σ π - 1 / 2) := by
    rw [regularizedPreference_sub_half G α μ hπ1, ← sum_neg_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    have : ∑ y, (π h x y - σ h x y) * qValue G α μ π (prefAgainst G π) h x y =
        -∑ y, (σ h x y - π h x y) * qValue G α μ π (prefAgainst G π) h x y := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    simp only [adv, this]
    ring
  have hle : 1 / 2 ≤ regularizedPreference G α μ σ π := hσ.2 π hπ1
  calc divergence G σ (step G α η μ π)
      ≤ ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x * ((1 - α * η) * kl (σ h x) (π h x) +
          η * adv h x + η ^ 2 * b h x ^ 2 / 8) :=
        sum_le_sum fun h hh ↦ sum_le_sum fun x _ ↦ hloc h hh x
    _ = (1 - α * η) * divergence G σ π +
          η * ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x * adv h x +
          η ^ 2 / 8 * ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x * b h x ^ 2 := by
        simp only [divergence, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun h _ ↦ sum_congr rfl fun x _ ↦ by ring
    _ ≤ (1 - α * η) * divergence G σ π +
          η ^ 2 / 8 * ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x * b h x ^ 2 := by
        rw [hadv]
        nlinarith



/-! ### Oscillations -/

-- The Kullback–Leibler divergence of two probability vectors is nonnegative when the second one has
-- full support.
private theorem kl_nonneg {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 < q y)
    (h : ∑ y, p y = ∑ y, q y) : 0 ≤ kl p q :=
  (Real.sum_mul_log_div_nonneg_eq_zero_iff p q hp (fun y ↦ (hq y).le)
    (fun y hy ↦ absurd hy (hq y).ne') h).1

-- If `α log (p / q)` has oscillation at most `c`, then `α KL(p ‖ q) ≤ c`.
private theorem mul_kl_le_of_osc {p q : Y → ℝ} {α c : ℝ} (hα : 0 < α) (hp : ∀ y, 0 < p y)
    (hq : ∀ y, 0 < q y) (hpq : ∑ y, p y = ∑ y, q y) (hp1 : ∑ y, p y = 1)
    (hc : ∀ y y', |α * log (p y / q y) - α * log (p y' / q y')| ≤ c) : α * kl p q ≤ c := by
  obtain ⟨y₀, hy₀⟩ : ∃ y, p y ≤ q y := by
    by_contra hcon
    push Not at hcon
    have : Nonempty Y := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp at hp1
    have := sum_lt_sum_of_nonempty univ_nonempty fun y (_ : y ∈ univ) ↦ hcon y
    linarith
  have h0 : α * log (p y₀ / q y₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hα.le
      (Real.log_nonpos (div_pos (hp y₀) (hq y₀)).le ((div_le_one (hq y₀)).2 hy₀))
  have hy : ∀ y, α * log (p y / q y) ≤ c := fun y ↦ by
    have := (le_abs_self _).trans (hc y y₀)
    linarith
  calc α * kl p q = ∑ y, p y * (α * log (p y / q y)) := by
        rw [kl, MathlibExt.GameTheory.RegularizedReplicator.relEntropy, mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
    _ ≤ ∑ y, p y * c := sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hy y) (hp y).le
    _ = c := by rw [← sum_mul, hp1, one_mul]

-- If `q ≥ m > 0`, then `KL(p ‖ q) ≤ log (1 / m)`.
private theorem kl_le_log {p q : Y → ℝ} {m : ℝ} (hm : 0 < m) (hp : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (hq : ∀ y, m ≤ q y) : kl p q ≤ log (1 / m) := by
  calc kl p q ≤ ∑ y, p y * log (1 / m) := by
        refine sum_le_sum fun y _ ↦ ?_
        rcases (hp y).eq_or_lt with h0 | h0
        · rw [← h0]
          simp
        · have hpy : p y ≤ 1 := hp1 ▸ single_le_sum (fun y _ ↦ hp y) (mem_univ y)
          have hqy : 0 < q y := hm.trans_le (hq y)
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos h0 hqy) ?_) h0.le
          calc p y / q y ≤ 1 / q y := div_le_div_of_nonneg_right hpy hqy.le
            _ ≤ 1 / m := one_div_le_one_div_of_le hm (hq y)
    _ = log (1 / m) := by rw [← sum_mul, hp1, one_mul]

-- A weighted average of values in `[lo, hi]` lies in `[lo, hi]`.
private theorem sum_mul_mem {w v : S → ℝ} {lo hi : ℝ} (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hv : ∀ x, lo ≤ v x ∧ v x ≤ hi) : lo ≤ ∑ x, w x * v x ∧ ∑ x, w x * v x ≤ hi := by
  constructor
  · calc lo = ∑ x, w x * lo := by rw [← sum_mul, hw1, one_mul]
      _ ≤ _ := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hv x).1 (hw x)
  · calc ∑ x, w x * v x ≤ ∑ x, w x * hi := sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (hv x).2 (hw x)
      _ = hi := by rw [← sum_mul, hw1, one_mul]

-- Bounds of the regularized values for a reward in `[0, 1]`, when `α KL(π_h ‖ μ_h) ≤ k_h`.
private theorem value_mem (G : Game S Y) {α : ℝ} (hα : 0 ≤ α) {μ π : ℕ → S → Y → ℝ}
    (hμ1 : IsPolicy μ) (hμ : ∀ h x y, 0 < μ h x y) (hπ : IsPolicy π) {r : S → ℝ} {a D : ℝ}
    (hr : ∀ x, a ≤ r x ∧ r x ≤ a + D) {k : ℕ → ℝ}
    (hk : ∀ h < G.horizon, ∀ x, α * kl (π h x) (μ h x) ≤ k h) :
    ∀ n h, G.horizon ≤ h + n → ∀ x,
      a - ∑ h' ∈ Ico h G.horizon, k h' ≤ value G α μ π r h x ∧ value G α μ π r h x ≤ a + D
  | 0, h, hh, x => by
    rw [value_of_le G α μ π r (by omega), Ico_eq_empty_of_le (by omega), sum_empty, sub_zero]
    exact hr x
  | n + 1, h, hh, x => by
    by_cases hH : G.horizon ≤ h
    · rw [value_of_le G α μ π r hH, Ico_eq_empty_of_le hH, sum_empty, sub_zero]
      exact hr x
    push Not at hH
    have ih := value_mem G hα hμ1 hμ hπ hr hk n (h + 1) (by omega)
    have hQ : ∀ y, a - ∑ h' ∈ Ico (h + 1) G.horizon, k h' ≤ qValue G α μ π r h x y ∧
        qValue G α μ π r h x y ≤ a + D := fun y ↦
      sum_mul_mem (G.trans_nonneg h x y) (G.sum_trans h x y) ih
    have hπQ := sum_mul_mem (hπ.1 h x) (hπ.2 h x) hQ
    have hkl0 : 0 ≤ α * kl (π h x) (μ h x) :=
      mul_nonneg hα (kl_nonneg (hπ.1 h x) (hμ h x) ((hπ.2 h x).trans (hμ1.2 h x).symm))
    rw [value_of_lt G α μ π r hH, sum_eq_sum_Ico_succ_bot hH]
    have := hk h hH x
    constructor <;> linarith [hπQ.1, hπQ.2]

-- `1 + ∑_{h < h' < H} 2^{H-1-h'} = 2^{H-1-h}`.
private theorem one_add_sum_pow : ∀ n h H : ℕ, H = h + 1 + n →
    1 + ∑ h' ∈ Ico (h + 1) H, (2 : ℝ) ^ (H - 1 - h') = 2 ^ (H - 1 - h)
  | 0, h, H, hH => by
    subst hH
    simp
  | n + 1, h, H, hH => by
    have ih := one_add_sum_pow n (h + 1) H (by omega)
    rw [sum_eq_sum_Ico_succ_bot (by omega : h + 1 < H),
      show H - 1 - (h + 1) = n by omega, show H - 1 - h = n + 1 by omega, pow_succ]
    rw [show H - 1 - (h + 1) = n by omega] at ih
    linarith

-- The bound `c_h = min (D 2^{H-1-h}) (D + α (H-1-h) log (1/m))` of the oscillations at turn `h`.
private noncomputable def oscBound (G : Game S Y) (α m D : ℝ) (h : ℕ) : ℝ :=
  min (D * 2 ^ (G.horizon - 1 - h)) (D + α * ((G.horizon - 1 - h : ℕ) : ℝ) * log (1 / m))

-- The action values of a positive policy against itself have oscillation at most `c_h` when
-- `α log (π / μ)` has.
private theorem qValue_osc (G : Game S Y) {α : ℝ} (hα : 0 < α) {μ π : ℕ → S → Y → ℝ}
    (hμ1 : IsPolicy μ) (hμ : ∀ h x y, 0 < μ h x y) {m : ℝ} (hm : 0 < m)
    (hmμ : ∀ h < G.horizon, ∀ x y, m ≤ μ h x y) {D : ℝ}
    (hD : ∀ x x', |G.pref x x' - 1 / 2| ≤ D / 2) (hπ1 : IsPolicy π) (hπ : ∀ h x y, 0 < π h x y)
    (hf : ∀ h < G.horizon, ∀ x y y',
      |α * log (π h x y / μ h x y) - α * log (π h x y' / μ h x y')| ≤ oscBound G α m D h) :
    ∀ h < G.horizon, ∀ x y y',
      |qValue G α μ π (prefAgainst G π) h x y - qValue G α μ π (prefAgainst G π) h x y'| ≤
        oscBound G α m D h := by
  intro h hh x y y'
  have hd := stateLaw_spec G hπ1 G.horizon
  have hr : ∀ x, 1 / 2 - D / 2 ≤ prefAgainst G π x ∧ prefAgainst G π x ≤ 1 / 2 - D / 2 + D :=
      fun x ↦ by
    have hP : ∀ x', 1 / 2 - D / 2 ≤ G.pref x x' ∧ G.pref x x' ≤ 1 / 2 - D / 2 + D := fun x' ↦ by
      have := abs_le.1 (hD x x')
      constructor <;> linarith [this.1, this.2]
    have := sum_mul_mem (hd.1) hd.2 hP
    have e : prefAgainst G π x = ∑ x', stateLaw G π G.horizon x' * G.pref x x' :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [e]
    exact this
  set k : ℕ → ℝ := fun h' ↦ min (oscBound G α m D h') (α * log (1 / m))
  have hk : ∀ h' < G.horizon, ∀ x, α * kl (π h' x) (μ h' x) ≤ k h' := fun h' hh' x ↦
    le_min (mul_kl_le_of_osc hα (hπ h' x) (hμ h' x) ((hπ1.2 h' x).trans (hμ1.2 h' x).symm)
      (hπ1.2 h' x) (hf h' hh' x))
      (mul_le_mul_of_nonneg_left (kl_le_log hm (hπ1.1 h' x) (hπ1.2 h' x) (hmμ h' hh' x))
        hα.le)
  have hV := value_mem G hα.le hμ1 hμ hπ1 hr hk (G.horizon - (h + 1)) (h + 1) (by omega)
  have hQ : ∀ y, 1 / 2 - D / 2 - ∑ h' ∈ Ico (h + 1) G.horizon, k h' ≤
      qValue G α μ π (prefAgainst G π) h x y ∧
        qValue G α μ π (prefAgainst G π) h x y ≤ 1 / 2 - D / 2 + D :=
    fun y ↦ sum_mul_mem (G.trans_nonneg h x y) (G.sum_trans h x y) hV
  have hsum : D + ∑ h' ∈ Ico (h + 1) G.horizon, k h' ≤ oscBound G α m D h := by
    refine le_min ?_ ?_
    · rw [← one_add_sum_pow (G.horizon - (h + 1)) h G.horizon (by omega), mul_add, mul_one,
        mul_sum]
      gcongr with h' hh'
      exact (min_le_left _ _).trans (min_le_left _ _)
    · calc D + ∑ h' ∈ Ico (h + 1) G.horizon, k h' ≤
            D + ∑ _h' ∈ Ico (h + 1) G.horizon, α * log (1 / m) := by
            gcongr with h' hh'
            exact min_le_right _ _
        _ = D + α * ((G.horizon - 1 - h : ℕ) : ℝ) * log (1 / m) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show G.horizon - (h + 1) =
              G.horizon - 1 - h by omega]
            ring
  rw [abs_le]
  constructor <;> linarith [(hQ y).1, (hQ y).2, (hQ y').1, (hQ y').2]

-- The logarithmic ratio to `μ` after one step.
private theorem log_step [Nonempty Y] (G : Game S Y) (α η : ℝ) {μ π : ℕ → S → Y → ℝ}
    (hμ : ∀ h x y, 0 < μ h x y) (hπ : ∀ h x y, 0 < π h x y) (h : ℕ) (x : S) (y : Y) :
    α * log (step G α η μ π h x y / μ h x y) =
      (1 - α * η) * (α * log (π h x y / μ h x y)) +
        α * η * qValue G α μ π (prefAgainst G π) h x y -
        α * log (∑ z, μ h x z ^ (α * η) * π h x z ^ (1 - α * η) *
          exp (η * qValue G α μ π (prefAgainst G π) h x z)) := by
  have hnum : ∀ z, 0 < μ h x z ^ (α * η) * π h x z ^ (1 - α * η) *
      exp (η * qValue G α μ π (prefAgainst G π) h x z) := fun z ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hμ h x z) _) (Real.rpow_pos_of_pos (hπ h x z) _))
      (Real.exp_pos _)
  have hden := sum_pos (fun z (_ : z ∈ univ) ↦ hnum z) univ_nonempty
  simp only [step]
  rw [Real.log_div (div_pos (hnum y) hden).ne' (hμ h x y).ne', Real.log_div (hnum y).ne' hden.ne',
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos (hμ h x y) _)
      (Real.rpow_pos_of_pos (hπ h x y) _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos (hμ h x y) _).ne' (Real.rpow_pos_of_pos (hπ h x y) _).ne',
    Real.log_rpow (hμ h x y), Real.log_rpow (hπ h x y), Real.log_exp,
    Real.log_div (hπ h x y).ne' (hμ h x y).ne']
  ring

-- **Item 2.** The oscillations of `α log (π_t / μ)` and of the action values of `π_t` are at most
-- `c_h`.
private theorem mtpo_osc [Nonempty Y] (G : Game S Y) {α : ℝ} (hα : 0 < α) {μ : ℕ → S → Y → ℝ}
    (hμ1 : IsPolicy μ) (hμ : ∀ h x y, 0 < μ h x y) {m : ℝ} (hm : 0 < m)
    (hmμ : ∀ h < G.horizon, ∀ x y, m ≤ μ h x y) {D : ℝ}
    (hD : ∀ x x', |G.pref x x' - 1 / 2| ≤ D / 2) :
    ∀ t, ∀ h < G.horizon, ∀ x y y',
      |α * log (mtpo G α μ t h x y / μ h x y) - α * log (mtpo G α μ t h x y' / μ h x y')| ≤
        oscBound G α m D h
  | 0, h, hh, x, y, y' => by
    simp only [mtpo, div_self (hμ h x y).ne', div_self (hμ h x y').ne', Real.log_one, mul_zero,
      sub_zero, abs_zero]
    have hm1 : m ≤ 1 := (hmμ h hh x y).trans
      ((hμ1.2 h x) ▸ single_le_sum (fun z _ ↦ hμ1.1 h x z) (mem_univ y))
    have hL : 0 ≤ log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
    have hD0 : 0 ≤ D := by linarith [abs_nonneg (G.pref x x - 1 / 2), hD x x]
    exact le_min (by positivity) (by positivity)
  | t + 1, h, hh, x, y, y' => by
    obtain ⟨hπ, hπ1⟩ := mtpo_spec G α hμ1 hμ t
    have hQ := qValue_osc G hα hμ1 hμ hm hmμ hD hπ1 hπ (mtpo_osc G hα hμ1 hμ hm hmμ hD t)
      h hh x y y'
    have hf := mtpo_osc G hα hμ1 hμ hm hmμ hD t h hh x y y'
    set a := α * (2 / (α * ((t : ℝ) + 2)))
    have ha : a = 2 / ((t : ℝ) + 2) := by
      simp only [a]
      field_simp
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have ha1 : a ≤ 1 := by
      rw [ha, div_le_one (by positivity)]
      linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
    simp only [mtpo]
    rw [log_step G α _ hμ hπ, log_step G α _ hμ hπ]
    set Qy := qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x y
    set Qy' := qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x y'
    set fy := α * log (mtpo G α μ t h x y / μ h x y)
    set fy' := α * log (mtpo G α μ t h x y' / μ h x y')
    have e : (1 - a) * fy + a * Qy - α * log (∑ z, μ h x z ^ a *
        mtpo G α μ t h x z ^ (1 - a) * exp (2 / (α * ((t : ℝ) + 2)) *
          qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x z)) -
        ((1 - a) * fy' + a * Qy' - α * log (∑ z, μ h x z ^ a *
        mtpo G α μ t h x z ^ (1 - a) * exp (2 / (α * ((t : ℝ) + 2)) *
          qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x z))) =
        (1 - a) * (fy - fy') + a * (Qy - Qy') := by ring
    rw [e]
    calc |(1 - a) * (fy - fy') + a * (Qy - Qy')| ≤ (1 - a) * |fy - fy'| + a * |Qy - Qy'| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - a), abs_of_nonneg ha0]
      _ ≤ (1 - a) * oscBound G α m D h + a * oscBound G α m D h := by
          have h1a : 0 ≤ 1 - a := by linarith
          exact add_le_add (mul_le_mul_of_nonneg_left hf h1a) (mul_le_mul_of_nonneg_left hQ ha0)
      _ = oscBound G α m D h := by ring



/-! ### The rate -/

-- `a_{t+1} ≤ t/(t+2) a_t + C/(t+2)²` gives `a_t ≤ C/(t+1)` for `t ≥ 1`.
private theorem rate_of_rec {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℕ, a (t + 1) ≤ (t / ((t : ℝ) + 2)) * a t + C / ((t : ℝ) + 2) ^ 2) :
    ∀ t, 1 ≤ t → a t ≤ C / ((t : ℝ) + 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have := h 0
    norm_num at this ⊢
    linarith
  | succ t ht ih =>
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hc : (t / ((t : ℝ) + 2)) * a t ≤ (t / ((t : ℝ) + 2)) * (C / ((t : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have key : C / (((t + 1 : ℕ) : ℝ) + 1) -
        ((t / ((t : ℝ) + 2)) * (C / ((t : ℝ) + 1)) + C / ((t : ℝ) + 2) ^ 2) =
        C / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2) := by
      push_cast
      field_simp
      ring
    have : 0 ≤ C / (((t : ℝ) + 1) * ((t : ℝ) + 2) ^ 2) := by positivity
    linarith [h t]

-- **Item 3.** The rate `2 H s² / (α² (t + 1))`.
private theorem div_mtpo_rate [Nonempty Y] (G : Game S Y) {α : ℝ} (hα : 0 < α)
    {μ : ℕ → S → Y → ℝ} (hμ1 : IsPolicy μ) (hμ : ∀ h x y, 0 < μ h x y) {m : ℝ} (hm : 0 < m)
    (hmμ : ∀ h < G.horizon, ∀ x y, m ≤ μ h x y) {D : ℝ}
    (hD : ∀ x x', |G.pref x x' - 1 / 2| ≤ D / 2) {σ : ℕ → S → Y → ℝ}
    (hσ : IsEquilibrium G α μ σ) :
    ∀ t : ℕ, 1 ≤ t → divergence G σ (mtpo G α μ t) ≤
      2 * G.horizon * oscBound G α m D 0 ^ 2 / (α ^ 2 * ((t : ℝ) + 1)) := by
  set s := oscBound G α m D 0
  have hd := stateLaw_spec G hσ.1
  have hS : Nonempty S := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := G.sum_init
    simp at this
  have hD0 : 0 ≤ D := by
    obtain ⟨x⟩ := hS
    linarith [abs_nonneg (G.pref x x - 1 / 2), hD x x]
  have hcs : ∀ h < G.horizon, oscBound G α m D h ≤ s := fun h hh ↦ by
    have hm1 : m ≤ 1 := by
      obtain ⟨x⟩ := hS
      obtain ⟨y⟩ := ‹Nonempty Y›
      exact (hmμ h hh x y).trans
        ((hμ1.2 h x) ▸ single_le_sum (fun z _ ↦ hμ1.1 h x z) (mem_univ y))
    have hL : 0 ≤ log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ hm]; linarith)
    refine min_le_min
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hD0) ?_
    gcongr
    · omega
  have hs0 : 0 ≤ s := by
    by_cases hH : 0 < G.horizon
    · exact (abs_nonneg _).trans ((mtpo_osc G hα hμ1 hμ hm hmμ hD 0 0 hH
        (Classical.arbitrary S) (Classical.arbitrary Y) (Classical.arbitrary Y)).trans
          (hcs 0 hH))
    · have : G.horizon = 0 := by omega
      simp only [s, oscBound, this]
      norm_num
      exact hD0
  intro t₀ ht₀
  have hfinal := rate_of_rec (a := fun t ↦ divergence G σ (mtpo G α μ t))
    (C := 2 * G.horizon * s ^ 2 / α ^ 2) (by positivity) ?_ t₀ ht₀
  · rw [show 2 * (G.horizon : ℝ) * s ^ 2 / α ^ 2 / ((t₀ : ℝ) + 1) =
      2 * G.horizon * s ^ 2 / (α ^ 2 * ((t₀ : ℝ) + 1)) by field_simp] at hfinal
    exact hfinal
  intro t
  obtain ⟨hπ, hπ1⟩ := mtpo_spec G α hμ1 hμ t
  set η := 2 / (α * ((t : ℝ) + 2))
  have hη : 0 ≤ η := by positivity
  have hb : ∀ h < G.horizon, ∀ x y y',
      |(qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x y -
          α * log (mtpo G α μ t h x y / μ h x y)) -
        (qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x y' -
          α * log (mtpo G α μ t h x y' / μ h x y'))| ≤ (fun _ _ ↦ 2 * s) h x := by
    intro h hh x y y'
    have hQ := qValue_osc G hα hμ1 hμ hm hmμ hD hπ1 hπ (mtpo_osc G hα hμ1 hμ hm hmμ hD t)
      h hh x y y'
    have hf := mtpo_osc G hα hμ1 hμ hm hmμ hD t h hh x y y'
    have := hcs h hh
    calc _ = |(qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x y -
          qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x y') -
          (α * log (mtpo G α μ t h x y / μ h x y) -
            α * log (mtpo G α μ t h x y' / μ h x y'))| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ 2 * s := by linarith
  have hstep := div_step_le G hμ hσ hπ1 hπ hη hb
  have hsum : ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x * (fun _ _ ↦ 2 * s) h x ^ 2 =
      G.horizon * (2 * s) ^ 2 := by
    simp only [← sum_mul, (hd _).2, one_mul, sum_const, card_range, nsmul_eq_mul]
  rw [hsum] at hstep
  have e1 : 1 - α * η = t / ((t : ℝ) + 2) := by
    simp only [η]
    field_simp
    ring
  have e2 : η ^ 2 / 8 * (G.horizon * (2 * s) ^ 2) =
      2 * G.horizon * s ^ 2 / α ^ 2 / ((t : ℝ) + 2) ^ 2 := by
    simp only [η]
    field_simp
    ring
  simp only [mtpo]
  rw [e1, e2] at hstep
  exact hstep

/-! ### Uniqueness on the states reached -/

-- **Item 4.** Two equilibria agree at every state that both reach.
private theorem eq_of_isEquilibrium [Nonempty Y] (G : Game S Y) {α : ℝ} (hα : 0 < α)
    {μ : ℕ → S → Y → ℝ} (hμ1 : IsPolicy μ) (hμ : ∀ h x y, 0 < μ h x y) {m : ℝ} (hm : 0 < m)
    (hmμ : ∀ h < G.horizon, ∀ x y, m ≤ μ h x y) {D : ℝ}
    (hD : ∀ x x', |G.pref x x' - 1 / 2| ≤ D / 2) {σ σ' : ℕ → S → Y → ℝ}
    (hσ : IsEquilibrium G α μ σ) (hσ' : IsEquilibrium G α μ σ') {h : ℕ} (hh : h < G.horizon)
    {x : S} (hd : 0 < stateLaw G σ h x) (hd' : 0 < stateLaw G σ' h x) : σ h x = σ' h x := by
  set B := 2 * G.horizon * oscBound G α m D 0 ^ 2 / α ^ 2
  have hB : 0 ≤ B := by positivity
  -- the divergence at one state is at most the divergence of the policies over its weight
  have hkl : ∀ {τ : ℕ → S → Y → ℝ}, IsEquilibrium G α μ τ → 0 < stateLaw G τ h x →
      ∀ t : ℕ, 1 ≤ t → (∑ y, |τ h x y - mtpo G α μ t h x y|) ^ 2 ≤
        2 * (B / (((t : ℝ) + 1) * stateLaw G τ h x)) := by
    intro τ hτ hdτ t ht
    obtain ⟨hπ, hπ1⟩ := mtpo_spec G α hμ1 hμ t
    have hdl := stateLaw_spec G hτ.1
    have hnn : ∀ h' x', 0 ≤ stateLaw G τ h' x' * kl (τ h' x') (mtpo G α μ t h' x') :=
      fun h' x' ↦ mul_nonneg ((hdl h').1 x')
        (kl_nonneg (hτ.1.1 h' x') (hπ h' x') ((hτ.1.2 h' x').trans (hπ1.2 h' x').symm))
    have h1 : stateLaw G τ h x * kl (τ h x) (mtpo G α μ t h x) ≤ divergence G τ (mtpo G α μ t) :=
      (single_le_sum (fun x' _ ↦ hnn h x') (mem_univ x)).trans
        (single_le_sum (f := fun h' ↦ ∑ x', stateLaw G τ h' x' * kl (τ h' x')
          (mtpo G α μ t h' x')) (fun h' _ ↦ sum_nonneg fun x' _ ↦ hnn h' x') (mem_range.2 hh))
    have h2 := div_mtpo_rate G hα hμ1 hμ hm hmμ hD hτ t ht
    have h3 : kl (τ h x) (mtpo G α μ t h x) ≤ B / (((t : ℝ) + 1) * stateLaw G τ h x) := by
      have e : 2 * G.horizon * oscBound G α m D 0 ^ 2 / (α ^ 2 * ((t : ℝ) + 1)) =
          B / ((t : ℝ) + 1) := by
        simp only [B]
        field_simp
      have h4 := h1.trans (h2.trans_eq e)
      rw [le_div_iff₀ (by positivity)] at h4
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hP := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg
      (τ h x) (mtpo G α μ t h x) (hτ.1.1 h x) (hπ h x) (hτ.1.2 h x) (hπ1.2 h x)
    exact hP.trans (by
      simpa [MathlibExt.GameTheory.RegularizedReplicator.relEntropy] using
        mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2))
  funext y₀
  by_contra hne
  set D := ∑ y, |σ h x y - σ' h x y|
  have hD : 0 < D := lt_of_lt_of_le (abs_pos.2 (sub_ne_zero.2 hne))
    (single_le_sum (fun y _ ↦ abs_nonneg (σ h x y - σ' h x y)) (mem_univ y₀))
  set K := 4 * (B / stateLaw G σ h x + B / stateLaw G σ' h x)
  obtain ⟨N, hN⟩ := exists_nat_gt (K / D ^ 2)
  have ht : 1 ≤ N + 1 := by omega
  set u := ∑ y, |σ h x y - mtpo G α μ (N + 1) h x y|
  set v := ∑ y, |σ' h x y - mtpo G α μ (N + 1) h x y|
  have huv : D ≤ u + v := by
    simp only [D, u, v, ← sum_add_distrib]
    exact sum_le_sum fun y _ ↦ by
      calc |σ h x y - σ' h x y| = |(σ h x y - mtpo G α μ (N + 1) h x y) -
            (σ' h x y - mtpo G α μ (N + 1) h x y)| := by ring_nf
        _ ≤ _ := abs_sub _ _
  have hu := hkl hσ hd (N + 1) ht
  have hv := hkl hσ' hd' (N + 1) ht
  have hu0 : 0 ≤ u := sum_nonneg fun y _ ↦ abs_nonneg _
  have hv0 : 0 ≤ v := sum_nonneg fun y _ ↦ abs_nonneg _
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
  have hsq : D ^ 2 * (((N + 1 : ℕ) : ℝ) + 1) ≤ K := by
    have e1 : 2 * (B / ((((N + 1 : ℕ) : ℝ) + 1) * stateLaw G σ h x)) =
        2 * (B / stateLaw G σ h x) / (((N + 1 : ℕ) : ℝ) + 1) := by
      field_simp
    have e2 : 2 * (B / ((((N + 1 : ℕ) : ℝ) + 1) * stateLaw G σ' h x)) =
        2 * (B / stateLaw G σ' h x) / (((N + 1 : ℕ) : ℝ) + 1) := by
      field_simp
    rw [e1, le_div_iff₀ hNpos] at hu
    rw [e2, le_div_iff₀ hNpos] at hv
    have : D ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
    simp only [K]
    nlinarith
  rw [div_lt_iff₀ (by positivity)] at hN
  push_cast at hsq
  nlinarith

/-! ### The theorem -/

/-- **For $\alpha > 0$ and a reference policy bounded below by $m > 0$, the divergence of every
equilibrium of a multi-turn preference game from the iterate $t \ge 1$ of self-play mirror descent
is at most $2 H s^2 / (\alpha^2 (t + 1))$.** Consider a game with finite sets of states and actions,
$H$ turns $h = 0, \dots, H - 1$, an initial law, transition probabilities $p_h(x' \mid x, y)$ and a
preference $P(x, x')$ between final states with $P(x, x') + P(x', x) = 1$ and
$|P(x, x') - 1/2| \le D/2$; one may take $D = 1$ when $0 \le P \le 1$. A policy $\pi$ chooses the
action in the state $x$ at the turn $h$ with the probabilities $\pi_h(y \mid x)$, and $d^\pi_h$ is
the law of the state at the turn $h$ when the actions are drawn from $\pi$. Let $\mu$ be a reference
policy with $\mu_h(y \mid x) > 0$ and let $\alpha > 0$.

The divergence of two policies is $\mathcal{D}(\pi \,\|\, \pi') = \sum_{h < H} \sum_x d^\pi_h(x)\,
\mathrm{KL}(\pi_h(\cdot \mid x) \,\|\, \pi'_h(\cdot \mid x))$. Let $\mathcal{P}(\pi \succ \pi')$ be
the expected preference score of the final state of $\pi$ over the final state of an independent
trajectory of $\pi'$, a probability when $P$ takes values in $[0, 1]$, and
$\mathcal{P}_\alpha(\pi \succ \pi') = \mathcal{P}(\pi \succ \pi') -
\alpha \mathcal{D}(\pi \,\|\, \mu) + \alpha \mathcal{D}(\pi' \,\|\, \mu)$ the regularized
preference. An equilibrium is a policy $\pi^\star$ with
$\mathcal{P}_\alpha(\pi^\star \succ \pi') \ge 1/2$ for every policy $\pi'$.

For a policy $\pi$ let $Q^\pi_h(x, y)$ be the expected preference of the final state over the final
state of an independent trajectory of $\pi$, minus $\alpha$ times the divergences of $\pi$ from
$\mu$ at the later turns, after the action $y$ in the state $x$ at the turn $h$ when $\pi$ is
followed afterwards. The step of size $\eta$ from $\pi$ is the policy
$$\pi'_h(y \mid x) = \frac{\mu_h(y \mid x)^{\alpha \eta}\, \pi_h(y \mid x)^{1 - \alpha \eta}\,
  e^{\eta Q^\pi_h(x, y)}}{\sum_{y'} \mu_h(y' \mid x)^{\alpha \eta}\, \pi_h(y' \mid x)^{1 - \alpha
  \eta}\, e^{\eta Q^\pi_h(x, y')}}.$$

The iterates are $\pi_0 = \mu$ and the step $\pi_{t+1}$ of size $\eta_t = 2 / (\alpha (t + 2))$ from
$\pi_t$. Let $m > 0$ with $m \le \mu_h(y \mid x)$ for every $h < H$, $x$ and $y$, and let
$s = \min(D\, 2^{H-1}, D + \alpha (H - 1) \log(1/m))$. Then:

1. for an equilibrium $\pi^\star$, a policy $\pi$ with positive probabilities, $\eta \ge 0$ and
   numbers $b_h(x)$ that bound the oscillation of
   $y \mapsto Q^\pi_h(x, y) - \alpha \log(\pi_h(y \mid x) / \mu_h(y \mid x))$, the step $\pi'$ of
   size $\eta$ from $\pi$ satisfies $\mathcal{D}(\pi^\star \,\|\, \pi') \le (1 - \alpha \eta)
   \mathcal{D}(\pi^\star \,\|\, \pi) + \frac{\eta^2}{8} \sum_{h < H} \sum_x d^{\pi^\star}_h(x)\,
   b_h(x)^2$;
2. for every $t$, $h < H$ and $x$, the oscillation of $Q^{\pi_t}_h(x, \cdot)$ is at most
   $\min(D\, 2^{H-1-h}, D + \alpha (H - 1 - h) \log(1/m))$;
3. for every equilibrium $\pi^\star$ and $t \ge 1$,
   $\mathcal{D}(\pi^\star \,\|\, \pi_t) \le 2 H s^2 / (\alpha^2 (t + 1))$;
4. two equilibria agree at every turn $h < H$ and every state that both reach with positive
   probability at the turn $h$.

For one turn, $s = D$ and the bound of item 3 is $2 D^2 / (\alpha^2 (t + 1))$, whatever $\mu$ and
the number of actions. The existence of an equilibrium is assumed, not proved.

Source: L. Shani, A. Rosenberg, A. Cassel, O. Lang, D. Calandriello, A. Zipori, H. Noga, O. Keller,
B. Piot, I. Szpektor, A. Hassidim, Y. Matias and R. Munos, *Multi-turn Reinforcement Learning from
Preference Human Feedback*, arXiv:2405.14655, version of 2 December 2024 (Theorem 4.2 and Lemma 3.2;
read: Sections 3 and 4 and their proofs in the appendix). The game, the equilibrium and the
algorithm are theirs, and the proof follows the plan of theirs: one step of mirror descent at every
state, the identity for the difference of two values (their Lemma 4.1), then the recursion for these
steps. For $0 \le P \le 1$ they prove item 1 with $2 \eta^2$ times the squared largest absolute
value of $Q^\pi_h - \alpha \log(\pi_h / \mu_h)$ in place of $\eta^2 b_h^2 / 8$, item 3 with $32 H
Q^2$ in place of $2 H s^2$, where $Q$ is a bound of the regularized action values, and the explicit
bound $32 H \max(1/\alpha^2, H^2 \log^2 m) / (t + 1)$. Their Lemma 3.2 states that the equilibrium
exists and is unique, and its proof (Appendix A.2) obtains the uniqueness from the convergence of
the iterates in divergence; item 4 follows that proof. Derived here: the bounds by oscillations and
their constants, item 2 with the bound $D\, 2^{H-1-h}$, which does not depend on $\mu$, the
parameter $D$, and the proofs of items 1 to 3. -/
theorem divergence_mtpo_le (G : Game S Y) {α : ℝ} (hα : 0 < α) {μ : ℕ → S → Y → ℝ}
    (hμ1 : IsPolicy μ) (hμ : ∀ h x y, 0 < μ h x y) {m : ℝ} (hm : 0 < m)
    (hmμ : ∀ h < G.horizon, ∀ x y, m ≤ μ h x y) {D : ℝ}
    (hD : ∀ x x', |G.pref x x' - 1 / 2| ≤ D / 2) :
    (∀ σ, IsEquilibrium G α μ σ → ∀ π, IsPolicy π → (∀ h x y, 0 < π h x y) → ∀ η, 0 ≤ η →
      ∀ b : ℕ → S → ℝ, (∀ h < G.horizon, ∀ x y y',
        |(qValue G α μ π (prefAgainst G π) h x y - α * log (π h x y / μ h x y)) -
          (qValue G α μ π (prefAgainst G π) h x y' - α * log (π h x y' / μ h x y'))| ≤ b h x) →
      divergence G σ (step G α η μ π) ≤ (1 - α * η) * divergence G σ π +
        η ^ 2 / 8 * ∑ h ∈ range G.horizon, ∑ x, stateLaw G σ h x * b h x ^ 2) ∧
    (∀ t, ∀ h < G.horizon, ∀ x y y',
      |qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x y -
        qValue G α μ (mtpo G α μ t) (prefAgainst G (mtpo G α μ t)) h x y'| ≤
        min (D * 2 ^ (G.horizon - 1 - h)) (D + α * ((G.horizon - 1 - h : ℕ) : ℝ) * log (1 / m))) ∧
    (∀ σ, IsEquilibrium G α μ σ → ∀ t : ℕ, 1 ≤ t → divergence G σ (mtpo G α μ t) ≤
      2 * G.horizon *
          min (D * 2 ^ (G.horizon - 1)) (D + α * ((G.horizon - 1 : ℕ) : ℝ) * log (1 / m)) ^ 2 /
        (α ^ 2 * ((t : ℝ) + 1))) ∧
    (∀ σ σ', IsEquilibrium G α μ σ → IsEquilibrium G α μ σ' → ∀ h < G.horizon, ∀ x,
      0 < stateLaw G σ h x → 0 < stateLaw G σ' h x → σ h x = σ' h x) := by
  have : Nonempty Y := by
    obtain ⟨x⟩ : Nonempty S := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := G.sum_init
      simp at this
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hμ1.2 0 x
    simp at this
  refine ⟨fun σ hσ π hπ1 hπ η hη b hb ↦ div_step_le G hμ hσ hπ1 hπ hη hb,
    fun t h hh x y y' ↦ ?_, fun σ hσ t ht ↦ ?_,
    fun σ σ' hσ hσ' h hh x hd hd' ↦ eq_of_isEquilibrium G hα hμ1 hμ hm hmμ hD hσ hσ' hh hd hd'⟩
  · obtain ⟨hπ, hπ1⟩ := mtpo_spec G α hμ1 hμ t
    exact qValue_osc G hα hμ1 hμ hm hmμ hD hπ1 hπ (mtpo_osc G hα hμ1 hμ hm hmμ hD t) h hh x y y'
  · have := div_mtpo_rate G hα hμ1 hμ hm hmμ hD hσ t ht
    simpa [oscBound] using this

end Cslib.MachineLearning.PreferenceGame.MultiTurn
