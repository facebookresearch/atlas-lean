/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mirror descent on a tree of decisions, with one small update per state

In a game with imperfect information a player meets a tree of decisions: at each state the player
picks an action, and the state and the action lead to the next states. A policy gives a law on the
actions at every state. Mirror descent over the policies, with the divergence of the dilated
entropy, asks at every round for the policy that minimizes the loss plus the divergence to the
current policy, a minimization over all the policies of the tree. Can it be done with one small
update per state, and what regret does it have?

The setting: finite sets $X_0, X_1, \dots$ of states, a finite set $A$ of actions, and for every
state of level $h + 1$ a parent, a state of level $h$ and an action; only the first $H$ levels
count. For a policy $\sigma$, $\rho_\sigma(x)$ is the product of the probabilities of its actions
on the way to $x$, the loss is $\langle \mu_\sigma, \ell \rangle = \sum_{h < H} \sum_x \sum_a
\rho_\sigma(x) \sigma_h(x, a) \ell_h(x, a)$ and the divergence is $D(\pi \,\|\, \sigma) =
\sum_{h < H} \sum_x \rho_\pi(x) \sum_a \pi_h(x, a) \log(\pi_h(x, a) / \sigma_h(x, a))$. The update
computes $Z(x) = \sum_a \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y)$ from the last level up,
the product over the states $y$ that $(x, a)$ leads to, and sets
$\sigma^+_h(x, a) = \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y) / Z(x)$.

* `next`: the states that a state and an action lead to.
* `fromBelow`: values computed from the last level up.
* `IsPolicy`: a law on the actions at every state of the first $H$ levels.
* `reach`: the probability $\rho_\sigma(x)$ that the actions of a policy lead to $x$.
* `planLoss`: the expected loss $\langle \mu_\sigma, \ell \rangle$.
* `treeKL`: the divergence $D(\pi \,\|\, \sigma)$.
* `normalizer`: the normalizer $Z$ of the update.
* `update`: the update $\sigma^+$ from the last level up.
* `planMax`: the largest total of a cost over the states that one plan, a choice of one action at
  every state, can reach from a state on.
* `run`: the policies $\sigma_0, \sigma_1, \dots$ of mirror descent with one update per round.
* `update_spec`: for a positive policy $\sigma$,
  $\eta \langle \mu_\pi, \ell \rangle + D(\pi \,\|\, \sigma) = D(\pi \,\|\, \sigma^+) -
  \sum_x \log Z(x)$ over the states of level $0$, and $\sigma^+$ is the only minimizer on the
  first $H$ levels.
* `sum_log_normalizer_le`: for a policy $\sigma$, at least one action, nonnegative losses and
  every real $\eta$, $\sum_x \log Z(x) \le -\eta \langle \mu_\sigma, \ell \rangle +
  \eta^2 M^2 / 8$, with $M$ the largest total loss of a plan.
* `regret_le`: for a positive start policy $\sigma_0$, at least one action, $\eta > 0$ and
  nonnegative losses whose largest total over a plan is at most $M$ in every round, the regret after
  $T$ rounds is at most $D(\pi \,\|\, \sigma_0) / \eta + \eta T M^2 / 8$.
* `uniform_start`: from the uniform start, with at least one action, $D(\pi \,\|\, \sigma_0) \le N
  \log |A|$, with $N$ the largest number of states that one plan can reach; with at least two
  actions, $N > 0$, $T \ge 1$, $M > 0$, losses as for `regret_le` and the rate $\eta = \sqrt{8 N
  \log |A| / (T M^2)}$, the regret is at most $M \sqrt{T N \log |A| / 2}$.

**Reading.** One update per state, from the last level up, solves the minimization over all the
policies of the tree. From the uniform start, the regret bound depends on the tree only through the
largest total loss $M$ of a plan, the largest number $N$ of states that one plan can reach and the
number of actions, and grows with $\sqrt{N}$. Learning from the losses on the observed path only is
not treated here: every loss of every state is known in every round.

## References

* T. Kozuno, P. Ménard, R. Munos and M. Valko, *Learning in two-player zero-sum partially
  observable Markov games with perfect recall*, Advances in Neural Information Processing Systems
  34 (NeurIPS 2021).
* S. Hoda, A. Gilpin, J. Peña and T. Sandholm, *Smoothing techniques for computing Nash equilibria
  of sequential games*, Mathematics of Operations Research 35 (2010).
* Y. Shoham and K. Leyton-Brown, *Multiagent Systems*, Cambridge University Press (2009),
  Revision 1.1 (2010), §5.2.3.
* S. R. S. Varadhan, *Large deviations*, Annals of Probability 36 (2008).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963).
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press
  (2006).
-/

@[expose] public section

namespace MathlibExt.GameTheory.TreeMirrorDescent

open Finset
open Real (log exp)

variable {A : Type*} {X : ℕ → Type*}

/-- **Values computed from the last level up.** For a real number $b$ and, at every level $h$
and state $x$ of level $h$, a rule $F_h(x, g)$ that gives a real number from a real function $g$
on the states of level $h + 1$, the value with $0$ levels left is $b$ at every state, and the value
with $k + 1$ levels left at a state $x$ of level $h$ is $F_h(x, g)$, where $g$ is the value with
$k$ levels left on the level $h + 1$.

Source: introduced here as notation. -/
def fromBelow (b : ℝ) (F : ∀ h, X h → (X (h + 1) → ℝ) → ℝ) : ℕ → ∀ h, X h → ℝ
  | 0, _, _ => b
  | k + 1, h, x => F h x (fromBelow b F k (h + 1))


/-! ### Recursions from the last level up -/

-- A statement on every state that holds from the level `H` on and passes from the level `h + 1`
-- to the level `h` holds at every level.
private theorem down_induction (H : ℕ) {P : ∀ h, X h → Prop} (base : ∀ h, H ≤ h → ∀ x, P h x)
    (step : ∀ h, h < H → (∀ y, P (h + 1) y) → ∀ x, P h x) : ∀ h x, P h x := by
  suffices ∀ k h, H - h ≤ k → ∀ x, P h x from fun h => this _ h le_rfl
  intro k
  induction k with
  | zero => exact fun h hk => base h (by omega)
  | succ k ih =>
    intro h hk
    by_cases hh : H ≤ h
    · exact base h hh
    · exact step h (by omega) (ih (h + 1) (by omega))

-- The same for a statement on the levels.
private theorem down_induction' (H : ℕ) {P : ℕ → Prop} (base : ∀ h, H ≤ h → P h)
    (step : ∀ h, h < H → P (h + 1) → P h) : ∀ h, P h := by
  suffices ∀ k h, H - h ≤ k → P h from fun h => this _ h le_rfl
  intro k
  induction k with
  | zero => exact fun h hk => base h (by omega)
  | succ k ih =>
    intro h hk
    by_cases hh : H ≤ h
    · exact base h hh
    · exact step h (by omega) (ih (h + 1) (by omega))

-- Unfolding a value computed from the last level up, below the level `H`.
private theorem fromBelow_of_lt (b : ℝ) (F : ∀ h, X h → (X (h + 1) → ℝ) → ℝ) {H h : ℕ}
    (hh : h < H) (x : X h) :
    fromBelow b F (H - h) h x = F h x (fromBelow b F (H - (h + 1)) (h + 1)) := by
  rw [show H - h = H - (h + 1) + 1 by omega]
  rfl

-- From the level `H` on, the value is the base value.
private theorem fromBelow_of_le (b : ℝ) (F : ∀ h, X h → (X (h + 1) → ℝ) → ℝ) {H h : ℕ}
    (hh : H ≤ h) (x : X h) : fromBelow b F (H - h) h x = b := by
  rw [show H - h = 0 by omega]
  rfl


variable [Fintype A] (p : ∀ h, X (h + 1) → X h × A)

/-- **A policy on the first $H$ levels.** A function $\sigma$ that gives a real number
$\sigma_h(x, a)$ for every level $h$, state $x$ of level $h$ and action $a$ is a policy on the first
$H$ levels when, for every $h < H$ and every state $x$ of level $h$, $\sigma_h(x, \cdot)$ is a
probability law on the actions: $\sigma_h(x, a) \ge 0$ and $\sum_a \sigma_h(x, a) = 1$.

Source: introduced here as notation. -/
def IsPolicy (H : ℕ) (σ : ∀ h, X h → A → ℝ) : Prop :=
  ∀ h < H, ∀ x, (∀ a, 0 ≤ σ h x a) ∧ ∑ a, σ h x a = 1

/-- **The probability that a policy's own actions lead to a state.** For a function $\sigma$ that
gives a real number $\sigma_h(x, a)$ for every level $h$, state $x$ of level $h$ and action $a$, and
for states with one parent each, $\rho_\sigma(x) = 1$ at the level $0$, and
$\rho_\sigma(y) = \rho_\sigma(x)\, \sigma_h(x, a)$ for a state $y$ of level $h + 1$ with parent
$(x, a)$: the product of the probabilities of the actions of the policy on the way to $y$.

Source: the realization probability of the sequence that leads to a state, in the sequence form:
Y. Shoham and K. Leyton-Brown, *Multiagent Systems*, Revision 1.1 (2010), §5.2.3; written here for
a tree of states with one parent each. -/
def reach (σ : ∀ h, X h → A → ℝ) : ∀ h, X h → ℝ
  | 0, _ => 1
  | h + 1, y => reach σ h (p h y).1 * σ h (p h y).1 (p h y).2

-- The probabilities of reaching the states of the first `H` levels are nonnegative.
private theorem reach_nonneg {H : ℕ} {σ : ∀ h, X h → A → ℝ} (hσ : IsPolicy H σ) :
    ∀ h ≤ H, ∀ x, 0 ≤ reach p σ h x := by
  intro h
  induction h with
  | zero => intro _ _; exact zero_le_one
  | succ h ih =>
    intro hh y
    exact mul_nonneg (ih (by omega) _) ((hσ h (by omega) _).1 _)

-- A law on the actions charges some action.
private theorem exists_pos_of_sum_eq_one {w : A → ℝ} (hw : ∑ a, w a = 1) : ∃ a, 0 < w a := by
  have h : ∑ _a : A, (0 : ℝ) < ∑ a, w a := by rw [hw]; simp
  obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt h
  exact ⟨a, ha⟩


variable [∀ h, Fintype (X h)]

/-- **The expected loss of a policy on the first $H$ levels.** For a policy $\sigma$ and losses
$\ell_h(x, a)$, real numbers for every level $h$, state $x$ of level $h$ and action $a$,
$$\langle \mu_\sigma, \ell \rangle = \sum_{h < H} \sum_x \sum_a \rho_\sigma(x)\, \sigma_h(x, a)\,
\ell_h(x, a),$$ where $\rho_\sigma(x)$ is the product of the probabilities of the actions of
$\sigma$ on the way to $x$.

Source: the expected payoff of the sequence form, the sum of the payoffs weighted by the realization
probabilities of the sequences: Y. Shoham and K. Leyton-Brown, *Multiagent Systems*, Cambridge
University Press (2009), Revision 1.1 (2010), §5.2.3; written here for the losses of one player on a
tree of states with one parent each. -/
noncomputable def planLoss (H : ℕ) (σ ℓ : ∀ h, X h → A → ℝ) : ℝ :=
  ∑ h ∈ range H, ∑ x, ∑ a, reach p σ h x * σ h x a * ℓ h x a

/-- **The divergence of two policies on a tree of decisions.** For two functions $\pi$ and $\sigma$
that give real numbers $\pi_h(x, a)$ and $\sigma_h(x, a)$ for every level $h$, state $x$ of level
$h$ and action $a$, $$D(\pi \,\|\, \sigma) = \sum_{h < H} \sum_x \rho_\pi(x) \sum_a \pi_h(x, a) \log
\frac{\pi_h(x, a)}{\sigma_h(x, a)},$$ where $\rho_\pi(x)$ is the product of the probabilities of the
actions of $\pi$ on the way to $x$, with $\log 0 = 0$, $\log t = \log |t|$ for $t < 0$ and $t / 0 =
0$.

Source: the divergence of the dilated entropy of S. Hoda, A. Gilpin, J. Peña and T. Sandholm,
*Smoothing techniques for computing Nash equilibria of sequential games*, Mathematics of Operations
Research 35 (2010), used with the update from the last level up by T. Kozuno, P. Ménard, R. Munos
and M. Valko, *Learning in two-player zero-sum partially observable Markov games with perfect
recall*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021); written here as a sum
over the states, weighted by the probabilities of reaching them. -/
noncomputable def treeKL (H : ℕ) (π σ : ∀ h, X h → A → ℝ) : ℝ :=
  ∑ h ∈ range H, ∑ x, reach p π h x * ∑ a, π h x a * log (π h x a / σ h x a)

-- The divergence of a policy from itself is `0`.
private theorem treeKL_self (H : ℕ) (σ : ∀ h, X h → A → ℝ) : treeKL p H σ σ = 0 := by
  refine sum_eq_zero fun h _ => sum_eq_zero fun x _ => ?_
  rw [sum_eq_zero fun a _ => ?_, mul_zero]
  by_cases h0 : σ h x a = 0
  · simp [h0]
  · rw [div_self h0, Real.log_one, mul_zero]

-- The divergence from a positive policy is nonnegative, and it is `0` exactly when the two
-- policies agree at every state of positive probability.
private theorem treeKL_nonneg_eq_zero_iff {H : ℕ} {π σ : ∀ h, X h → A → ℝ} (hπ : IsPolicy H π)
    (hσ : IsPolicy H σ) (hpos : ∀ h < H, ∀ x a, 0 < σ h x a) :
    0 ≤ treeKL p H π σ ∧ (treeKL p H π σ = 0 ↔
      ∀ h < H, ∀ x, 0 < reach p π h x → ∀ a, π h x a = σ h x a) := by
  have hG : ∀ h < H, ∀ x, 0 ≤ ∑ a, π h x a * log (π h x a / σ h x a) ∧
      (∑ a, π h x a * log (π h x a / σ h x a) = 0 ↔ ∀ a, π h x a = σ h x a) := fun h hh x =>
    Real.sum_mul_log_div_nonneg_eq_zero_iff _ _ (hπ h hh x).1 (fun a => (hpos h hh x a).le)
      (fun a ha => absurd ha (hpos h hh x a).ne') ((hπ h hh x).2.trans (hσ h hh x).2.symm)
  have hterm : ∀ h ∈ range H, ∀ x ∈ (univ : Finset (X h)),
      0 ≤ reach p π h x * ∑ a, π h x a * log (π h x a / σ h x a) := fun h hh x _ =>
    mul_nonneg (reach_nonneg p hπ h (mem_range.1 hh).le x) (hG h (mem_range.1 hh) x).1
  refine ⟨sum_nonneg fun h hh => sum_nonneg (hterm h hh), ?_⟩
  rw [treeKL, sum_eq_zero_iff_of_nonneg fun h hh => sum_nonneg (hterm h hh)]
  simp only [mem_range]
  refine ⟨fun H0 h hh x hx => ?_, fun H0 h hh => ?_⟩
  · have := (sum_eq_zero_iff_of_nonneg (hterm h (mem_range.2 hh))).1 (H0 h hh) x (mem_univ x)
    exact (hG h hh x).2.1 ((mul_eq_zero.1 this).resolve_left hx.ne')
  · refine sum_eq_zero fun x _ => ?_
    rcases (reach_nonneg p hπ h hh.le x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · rw [(hG h hh x).2.2 (H0 h hh x h0), mul_zero]


variable [DecidableEq A] [∀ h, DecidableEq (X h)]

/-- **The states that a state and an action lead to.** For finite sets $X_0, X_1, \dots$ of
states, a finite set $A$ of actions and, for every state $y$ of level $h + 1$, its parent
$(x, a)$, a state of level $h$ and an action, the states that $(x, a)$ leads to are the states of
level $h + 1$ whose parent is $(x, a)$.

Source: introduced here as notation. -/
def next (h : ℕ) (x : X h) (a : A) : Finset (X (h + 1)) :=
  univ.filter fun y => p h y = (x, a)

/-- **The normalizer of the update from the last level up.** For a policy $\sigma$, losses
$\ell_h(x, a)$ and a real rate $\eta$, $Z(x) = 1$ at the levels $h \ge H$, and, for a state $x$ of
a level $h < H$,
$$Z(x) = \sum_a \sigma_h(x, a)\, e^{-\eta \ell_h(x, a)} \prod_{y} Z(y),$$ the product over the
states $y$ of level $h + 1$ that $(x, a)$ leads to.

Source: the normalizer of the update of T. Kozuno, P. Ménard, R. Munos and M. Valko, *Learning in
two-player zero-sum partially observable Markov games with perfect recall*, Advances in Neural
Information Processing Systems 34 (NeurIPS 2021); written here for the first $H$ levels of a tree
of states with one parent each. -/
noncomputable def normalizer (H : ℕ) (η : ℝ) (σ ℓ : ∀ h, X h → A → ℝ) (h : ℕ) : X h → ℝ :=
  fromBelow 1 (fun h x g => ∑ a, σ h x a * exp (-(η * ℓ h x a)) * ∏ y ∈ next p h x a, g y)
    (H - h) h

/-- **The update of a policy from the last level up.** For a policy $\sigma$, losses
$\ell_h(x, a)$, a real rate $\eta$ and the normalizer $Z$, with $Z(x) = 1$ at the levels
$h \ge H$ and $Z(x) = \sum_a \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y)$ at a state $x$ of
a level $h < H$, the product over the states $y$ that $(x, a)$ leads to,
$$\sigma^+_h(x, a) = \frac{\sigma_h(x, a)\, e^{-\eta \ell_h(x, a)} \prod_y Z(y)}{Z(x)}.$$

Source: the update of T. Kozuno, P. Ménard, R. Munos and M. Valko, *Learning in two-player
zero-sum partially observable Markov games with perfect recall*, Advances in Neural Information
Processing Systems 34 (NeurIPS 2021); written here for the first $H$ levels of a tree of states
with one parent each. -/
noncomputable def update (H : ℕ) (η : ℝ) (σ ℓ : ∀ h, X h → A → ℝ) : ∀ h, X h → A → ℝ :=
  fun h x a => σ h x a * exp (-(η * ℓ h x a)) *
    (∏ y ∈ next p h x a, normalizer p H η σ ℓ (h + 1) y) / normalizer p H η σ ℓ h x
-- A sum over the states of level `h + 1` grouped by their parents.
private theorem sum_next (h : ℕ) (f : X h → A → ℝ) (g : X (h + 1) → ℝ) :
    ∑ y, f (p h y).1 (p h y).2 * g y = ∑ x, ∑ a, f x a * ∑ y ∈ next p h x a, g y := by
  rw [← Finset.sum_fiberwise univ (fun y => p h y), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [next, mem_filter] at hy
  rw [hy.2]

-- A sum over the states of level `h + 1` weighted by the probabilities of reaching them.
private theorem sum_reach_succ (σ : ∀ h, X h → A → ℝ) (h : ℕ) (g : X (h + 1) → ℝ) :
    ∑ y, reach p σ (h + 1) y * g y =
      ∑ x, ∑ a, reach p σ h x * σ h x a * ∑ y ∈ next p h x a, g y :=
  sum_next p h (fun x a => reach p σ h x * σ h x a) g

/-! ### The normalizer and the update -/

-- The normalizer below the level `H`.
private theorem normalizer_of_lt {H h : ℕ} (hh : h < H) (η : ℝ) (σ ℓ : ∀ h, X h → A → ℝ)
    (x : X h) : normalizer p H η σ ℓ h x =
      ∑ a, σ h x a * exp (-(η * ℓ h x a)) * ∏ y ∈ next p h x a, normalizer p H η σ ℓ (h + 1) y :=
  fromBelow_of_lt _ _ hh x

-- The normalizer from the level `H` on.
private theorem normalizer_of_le {H h : ℕ} (hh : H ≤ h) (η : ℝ) (σ ℓ : ∀ h, X h → A → ℝ)
    (x : X h) : normalizer p H η σ ℓ h x = 1 :=
  fromBelow_of_le _ _ hh x

-- The normalizer of a policy is positive.
private theorem normalizer_pos {H : ℕ} (η : ℝ) {σ : ∀ h, X h → A → ℝ} (hσ : IsPolicy H σ)
    (ℓ : ∀ h, X h → A → ℝ) : ∀ h x, 0 < normalizer p H η σ ℓ h x := by
  refine down_induction H (fun h hh x => ?_) (fun h hh ih x => ?_)
  · rw [normalizer_of_le p hh]; exact one_pos
  · rw [normalizer_of_lt p hh]
    obtain ⟨a, ha⟩ := exists_pos_of_sum_eq_one (hσ h hh x).2
    refine sum_pos' (fun b _ => ?_) ⟨a, mem_univ a, ?_⟩
    · exact mul_nonneg (mul_nonneg ((hσ h hh x).1 b) (Real.exp_pos _).le)
        (prod_nonneg fun y _ => (ih y).le)
    · exact mul_pos (mul_pos ha (Real.exp_pos _)) (prod_pos fun y _ => ih y)

-- The update of a positive policy is a positive policy.
private theorem update_isPolicy {H : ℕ} (η : ℝ) {σ : ∀ h, X h → A → ℝ} (hσ : IsPolicy H σ)
    (ℓ : ∀ h, X h → A → ℝ) : IsPolicy H (update p H η σ ℓ) := by
  intro h hh x
  have hZ := normalizer_pos p η hσ ℓ
  refine ⟨fun a => ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg ((hσ h hh x).1 a) (Real.exp_pos _).le)
      (prod_nonneg fun y _ => (hZ _ y).le)) (hZ h x).le
  · simp only [update]
    rw [← sum_div, ← normalizer_of_lt p hh]
    exact div_self (hZ h x).ne'

-- The update of a positive policy is positive below the level `H`.
private theorem update_pos {H : ℕ} (η : ℝ) {σ : ∀ h, X h → A → ℝ} (hσ : IsPolicy H σ)
    (hpos : ∀ h < H, ∀ x a, 0 < σ h x a) (ℓ : ∀ h, X h → A → ℝ) :
    ∀ h < H, ∀ x a, 0 < update p H η σ ℓ h x a := by
  intro h hh x a
  have hZ := normalizer_pos p η hσ ℓ
  exact div_pos (mul_pos (mul_pos (hpos h hh x a) (Real.exp_pos _))
    (prod_pos fun y _ => hZ _ y)) (hZ h x)

-- One term of the divergence from the update.
private theorem mul_log_div_update {H h : ℕ} (hh : h < H) (η : ℝ) {σ : ∀ h, X h → A → ℝ}
    (hσ : IsPolicy H σ) (hpos : ∀ h < H, ∀ x a, 0 < σ h x a) (ℓ : ∀ h, X h → A → ℝ) (x : X h)
    (a : A) {q : ℝ} (hq : 0 ≤ q) :
    q * log (q / update p H η σ ℓ h x a) = q * log (q / σ h x a) + η * (q * ℓ h x a) +
      q * (log (normalizer p H η σ ℓ h x) -
        ∑ y ∈ next p h x a, log (normalizer p H η σ ℓ (h + 1) y)) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have hZ := normalizer_pos p η hσ ℓ
  have hσa := hpos h hh x a
  have hP : ∏ y ∈ next p h x a, normalizer p H η σ ℓ (h + 1) y ≠ 0 :=
    (prod_pos fun y _ => hZ _ y).ne'
  have hlogP : log (∏ y ∈ next p h x a, normalizer p H η σ ℓ (h + 1) y) =
      ∑ y ∈ next p h x a, log (normalizer p H η σ ℓ (h + 1) y) :=
    Real.log_prod fun y _ => (hZ _ y).ne'
  have hu : update p H η σ ℓ h x a ≠ 0 := (update_pos p η hσ hpos ℓ h hh x a).ne'
  rw [Real.log_div hq.ne' hu, Real.log_div hq.ne' hσa.ne']
  simp only [update]
  rw [Real.log_div (mul_ne_zero (mul_ne_zero hσa.ne' (Real.exp_pos _).ne') hP) (hZ h x).ne',
    Real.log_mul (mul_ne_zero hσa.ne' (Real.exp_pos _).ne') hP,
    Real.log_mul hσa.ne' (Real.exp_pos _).ne', Real.log_exp, hlogP]
  ring

/-- **For a positive policy $\sigma$ on the first $H$ levels of a tree of decisions, real losses
and a real rate $\eta$, the update from the last level up is the only minimizer of
$\eta \langle \mu_\pi, \ell \rangle + D(\pi \,\|\, \sigma)$ over the policies $\pi$ on these
levels.**

Let $X_0, X_1, \dots$ be finite sets of states and $A$ a finite set of actions, and give every
state $y$ of level $h + 1$ a parent $(x, a)$, a state $x$ of level $h$ and an action $a$; $(x, a)$
leads to the states of level $h + 1$ whose parent is $(x, a)$. A policy $\sigma$ on the first $H$
levels gives a probability law $\sigma_h(x, \cdot)$ on the actions at every state $x$ of every
level $h < H$; $\rho_\sigma(x)$ is the product of the probabilities of the actions of $\sigma$ on
the way to $x$, with $\rho_\sigma(x) = 1$ at the level $0$. For real losses $\ell_h(x, a)$,
$\langle \mu_\sigma, \ell \rangle = \sum_{h < H} \sum_x \sum_a \rho_\sigma(x)\, \sigma_h(x, a)\,
\ell_h(x, a)$, and
$D(\pi \,\|\, \sigma) = \sum_{h < H} \sum_x \rho_\pi(x) \sum_a \pi_h(x, a) \log(\pi_h(x, a) /
\sigma_h(x, a))$.
For a real rate $\eta$, the normalizer is $Z(x) = 1$ at the levels $h \ge H$ and
$Z(x) = \sum_a \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y)$ at a state $x$ of a level
$h < H$, the product over the states $y$ that $(x, a)$ leads to, and the update is
$\sigma^+_h(x, a) = \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y) / Z(x)$.

Let $\sigma$ be a policy on the first $H$ levels with $\sigma_h(x, a) > 0$ for every $h < H$ and
all $x$ and $a$. Then:

1. for every policy $\pi$ on the first $H$ levels,
   $\eta \langle \mu_\pi, \ell \rangle + D(\pi \,\|\, \sigma) = D(\pi \,\|\, \sigma^+) -
   \sum_x \log Z(x)$, the sum over the states of level $0$;
2. $\sigma^+$ is a policy on the first $H$ levels;
3. $\sigma^+_h(x, a) > 0$ for every $h < H$ and all $x$ and $a$;
4. $\eta \langle \mu_{\sigma^+}, \ell \rangle + D(\sigma^+ \,\|\, \sigma) \le
   \eta \langle \mu_\pi, \ell \rangle + D(\pi \,\|\, \sigma)$ for every policy $\pi$ on the first
   $H$ levels;
5. for a policy $\pi$ on the first $H$ levels, equality holds in item 4 if and only if
   $\pi_h(x, a) = \sigma^+_h(x, a)$ for every $h < H$ and all $x$ and $a$.

Source: in substance, items 1 and 4 are the property of the update from the last level up of
T. Kozuno, P. Ménard, R. Munos and M. Valko, *Learning in two-player zero-sum partially observable
Markov games with perfect recall*, Advances in Neural Information Processing Systems 34
(NeurIPS 2021), with the divergence of the dilated entropy of S. Hoda, A. Gilpin, J. Peña and
T. Sandholm, *Smoothing techniques for computing Nash equilibria of sequential games*, Mathematics
of Operations Research 35 (2010). For one state and $H = 1$, items 1 and 4 give the Gibbs
variational principle for the law $\sigma$ and the function $-\eta \ell$, the Legendre dual of the
Donsker–Varadhan formula: S. R. S. Varadhan, *Large deviations*, Annals of Probability 36 (2008),
Section 2. Derived here: the statement in this form on a tree, for every real rate and all real
losses, with its proof. -/
theorem update_spec (H : ℕ) (η : ℝ) {σ : ∀ h, X h → A → ℝ} (hσ : IsPolicy H σ)
    (hpos : ∀ h < H, ∀ x a, 0 < σ h x a) (ℓ : ∀ h, X h → A → ℝ) :
    (∀ π, IsPolicy H π → η * planLoss p H π ℓ + treeKL p H π σ =
      treeKL p H π (update p H η σ ℓ) - ∑ x, log (normalizer p H η σ ℓ 0 x)) ∧
    IsPolicy H (update p H η σ ℓ) ∧ (∀ h < H, ∀ x a, 0 < update p H η σ ℓ h x a) ∧
    (∀ π, IsPolicy H π →
      η * planLoss p H (update p H η σ ℓ) ℓ + treeKL p H (update p H η σ ℓ) σ ≤
        η * planLoss p H π ℓ + treeKL p H π σ) ∧
    ∀ π, IsPolicy H π → (η * planLoss p H π ℓ + treeKL p H π σ =
        η * planLoss p H (update p H η σ ℓ) ℓ + treeKL p H (update p H η σ ℓ) σ ↔
      ∀ h < H, ∀ x a, π h x a = update p H η σ ℓ h x a) := by
  set σ' := update p H η σ ℓ with hσ'
  have hpol' := update_isPolicy p η hσ ℓ
  have hpos' := update_pos p η hσ hpos ℓ
  have key : ∀ π, IsPolicy H π → η * planLoss p H π ℓ + treeKL p H π σ =
      treeKL p H π σ' - ∑ x, log (normalizer p H η σ ℓ 0 x) := by
    intro π hπ
    set S : ℕ → ℝ := fun h => ∑ x, reach p π h x * log (normalizer p H η σ ℓ h x) with hS
    have hstep : ∀ h ∈ range H, ∑ x, reach p π h x * ∑ a, π h x a * log (π h x a / σ' h x a) =
        ∑ x, reach p π h x * ∑ a, π h x a * log (π h x a / σ h x a) +
          η * ∑ x, ∑ a, reach p π h x * π h x a * ℓ h x a + (S h - S (h + 1)) := by
      intro h hh
      have hh' := mem_range.1 hh
      have hS1 : S (h + 1) = ∑ x, ∑ a, reach p π h x * π h x a *
          ∑ y ∈ next p h x a, log (normalizer p H η σ ℓ (h + 1) y) :=
        sum_reach_succ p π h _
      rw [hS1]
      simp only [hS, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hsum : ∑ a, π h x a = 1 := (hπ h hh' x).2
      have e : ∀ a, π h x a * log (π h x a / σ' h x a) = π h x a * log (π h x a / σ h x a) +
          η * (π h x a * ℓ h x a) + π h x a * (log (normalizer p H η σ ℓ h x) -
            ∑ y ∈ next p h x a, log (normalizer p H η σ ℓ (h + 1) y)) := fun a =>
        mul_log_div_update p hh' η hσ hpos ℓ x a ((hπ h hh' x).1 a)
      simp only [e, sum_add_distrib, mul_add]
      have hZx : ∑ a, reach p π h x * (π h x a * log (normalizer p H η σ ℓ h x)) =
          reach p π h x * log (normalizer p H η σ ℓ h x) := by
        rw [← mul_sum, ← sum_mul, hsum, one_mul]
      simp only [mul_sub, sum_sub_distrib, hZx, mul_sum]
      ring_nf
    have htel : ∑ h ∈ range H, (S h - S (h + 1)) = ∑ x, log (normalizer p H η σ ℓ 0 x) := by
      rw [sum_range_sub']
      have h0 : S 0 = ∑ x, log (normalizer p H η σ ℓ 0 x) := by
        simp only [hS]; exact sum_congr rfl fun x _ => by rw [show reach p π 0 x = 1 from rfl,
          one_mul]
      have hH : S H = 0 := by
        simp only [hS]
        exact sum_eq_zero fun x _ => by rw [normalizer_of_le p le_rfl, Real.log_one, mul_zero]
      rw [h0, hH, sub_zero]
    have hsplit := sum_congr rfl hstep
    rw [sum_add_distrib, sum_add_distrib, htel, ← mul_sum] at hsplit
    simp only [treeKL, planLoss]
    rw [hsplit]
    ring
  have hself : η * planLoss p H σ' ℓ + treeKL p H σ' σ = -∑ x, log (normalizer p H η σ ℓ 0 x) := by
    rw [key σ' hpol', treeKL_self, zero_sub]
  refine ⟨key, hpol', hpos', fun π hπ => ?_, fun π hπ => ?_⟩
  · rw [hself, key π hπ]
    linarith [(treeKL_nonneg_eq_zero_iff p hπ hpol' hpos').1]
  · have hiff : η * planLoss p H π ℓ + treeKL p H π σ = η * planLoss p H σ' ℓ + treeKL p H σ' σ ↔
        ∀ h < H, ∀ x, 0 < reach p π h x → ∀ a, π h x a = σ' h x a := by
      rw [hself, key π hπ, ← (treeKL_nonneg_eq_zero_iff p hπ hpol' hpos').2]
      constructor <;> intro h <;> linarith
    rw [hiff]
    refine ⟨fun hag => ?_, fun hag h hh x _ a => hag h hh x a⟩
    have hreach : ∀ h < H, ∀ x, 0 < reach p π h x := by
      intro h
      induction h with
      | zero => exact fun _ _ => one_pos
      | succ h ih =>
        intro hh y
        have hx := ih (by omega) (p h y).1
        refine mul_pos hx ?_
        rw [hag h (by omega) _ hx]
        exact hpos' h (by omega) _ _
    exact fun h hh x a => hag h hh x (hreach h hh x) a

/-! ### The largest loss of a plan and the chord bound -/

/-- **The largest total of a cost over the states that one plan can reach, from a state on.** For a
real cost $c_h(x, a)$ at every level $h$, state $x$ of level $h$ and action $a$, with at least one
action, $m(x) = 0$ at the levels $h \ge H$, and, for a state $x$ of a level $h < H$, $$m(x) = \max_a
\Bigl(c_h(x, a) + \sum_y m(y)\Bigr),$$ the sum over the states $y$ of level $h + 1$ that $(x, a)$
leads to. It stands for the largest total of the cost over the states that a plan, a choice of one
action at every state, can reach from $x$ on within the first $H$ levels, and for $c = 1$ for the
largest number of these states.

Source: introduced here as notation. -/
noncomputable def planMax [Nonempty A] (H : ℕ) (c : ∀ h, X h → A → ℝ) (h : ℕ) : X h → ℝ :=
  fromBelow 0 (fun h x g => univ.sup' univ_nonempty fun a => c h x a + ∑ y ∈ next p h x a, g y)
    (H - h) h

-- The mean total of a cost under a policy, from a state on.
private noncomputable def planMean (H : ℕ) (σ c : ∀ h, X h → A → ℝ) (h : ℕ) : X h → ℝ :=
  fromBelow 0 (fun h x g => ∑ a, σ h x a * (c h x a + ∑ y ∈ next p h x a, g y)) (H - h) h

-- The largest total below the level `H`.
private theorem planMax_of_lt [Nonempty A] {H h : ℕ} (hh : h < H) (c : ∀ h, X h → A → ℝ)
    (x : X h) : planMax p H c h x =
      univ.sup' univ_nonempty fun a => c h x a + ∑ y ∈ next p h x a, planMax p H c (h + 1) y :=
  fromBelow_of_lt _ _ hh x

-- The largest total from the level `H` on.
private theorem planMax_of_le [Nonempty A] {H h : ℕ} (hh : H ≤ h) (c : ∀ h, X h → A → ℝ)
    (x : X h) : planMax p H c h x = 0 :=
  fromBelow_of_le _ _ hh x

-- The mean total below the level `H`.
private theorem planMean_of_lt {H h : ℕ} (hh : h < H) (σ c : ∀ h, X h → A → ℝ) (x : X h) :
    planMean p H σ c h x =
      ∑ a, σ h x a * (c h x a + ∑ y ∈ next p h x a, planMean p H σ c (h + 1) y) :=
  fromBelow_of_lt _ _ hh x

-- The mean total from the level `H` on.
private theorem planMean_of_le {H h : ℕ} (hh : H ≤ h) (σ c : ∀ h, X h → A → ℝ) (x : X h) :
    planMean p H σ c h x = 0 :=
  fromBelow_of_le _ _ hh x

-- The mean totals at the level `h`, weighted by the probabilities of reaching the states, add up
-- the mean costs of the levels from `h` to `H - 1`.
private theorem sum_reach_mul_planMean (H : ℕ) (σ c : ∀ h, X h → A → ℝ) :
    ∀ h, ∑ x, reach p σ h x * planMean p H σ c h x =
      ∑ k ∈ Ico h H, ∑ x, ∑ a, reach p σ k x * σ k x a * c k x a := by
  refine down_induction' H (fun h hh => ?_) (fun h hh ih => ?_)
  · rw [Ico_eq_empty_of_le hh, sum_empty]
    exact sum_eq_zero fun x _ => by rw [planMean_of_le p hh, mul_zero]
  · rw [sum_eq_sum_Ico_succ_bot hh, ← ih, sum_reach_succ p σ h, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [planMean_of_lt p hh, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring

-- At the level `0` the mean totals add up to the expected loss.
private theorem sum_planMean_zero (H : ℕ) (σ c : ∀ h, X h → A → ℝ) :
    ∑ x, planMean p H σ c 0 x = planLoss p H σ c := by
  have h := sum_reach_mul_planMean p H σ c 0
  simp only [show ∀ x : X 0, reach p σ 0 x = 1 from fun _ => rfl, one_mul] at h
  rw [h, planLoss, range_eq_Ico]

-- The mean total of a nonnegative cost under a policy is nonnegative.
private theorem planMean_nonneg {H : ℕ} {σ c : ∀ h, X h → A → ℝ} (hσ : IsPolicy H σ)
    (hc : ∀ h < H, ∀ x a, 0 ≤ c h x a) : ∀ h x, 0 ≤ planMean p H σ c h x := by
  refine down_induction H (fun h hh x => ?_) (fun h hh ih x => ?_)
  · rw [planMean_of_le p hh]
  · rw [planMean_of_lt p hh]
    exact sum_nonneg fun a _ => mul_nonneg ((hσ h hh x).1 a)
      (add_nonneg (hc h hh x a) (sum_nonneg fun y _ => ih y))

-- The mean total under a policy is at most the largest total.
private theorem planMean_le_planMax [Nonempty A] {H : ℕ} {σ : ∀ h, X h → A → ℝ}
    (hσ : IsPolicy H σ) (c : ∀ h, X h → A → ℝ) :
    ∀ h x, planMean p H σ c h x ≤ planMax p H c h x := by
  refine down_induction H (fun h hh x => ?_) (fun h hh ih x => ?_)
  · rw [planMean_of_le p hh, planMax_of_le p hh]
  · rw [planMean_of_lt p hh, planMax_of_lt p hh]
    calc ∑ a, σ h x a * (c h x a + ∑ y ∈ next p h x a, planMean p H σ c (h + 1) y)
        ≤ ∑ a, σ h x a * univ.sup' univ_nonempty
            (fun a => c h x a + ∑ y ∈ next p h x a, planMax p H c (h + 1) y) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ((hσ h hh x).1 a)
          exact (add_le_add le_rfl (sum_le_sum fun y _ => ih y)).trans
            (le_sup' (fun a => c h x a + ∑ y ∈ next p h x a, planMax p H c (h + 1) y)
              (mem_univ a))
      _ = _ := by rw [← sum_mul, (hσ h hh x).2, one_mul]

-- The chord of `w ↦ e^{-η w}` on `[0, M]` at `W`.
private noncomputable def chord (η M W : ℝ) : ℝ := 1 - (1 - exp (-(η * M))) * W / M

-- Below its chord: `e^{-η W} ≤ 1 - (1 - e^{-η M}) W / M` for `0 ≤ W ≤ M`.
private theorem exp_le_chord (η : ℝ) {M W : ℝ} (hW : 0 ≤ W) (hWM : W ≤ M) :
    exp (-(η * W)) ≤ chord η M W := by
  rcases (hW.trans hWM).eq_or_lt with hM | hM
  · obtain rfl : W = 0 := by linarith
    simp [chord, ← hM]
  set t := W / M with ht
  have ht0 : 0 ≤ t := div_nonneg hW hM.le
  have ht1 : t ≤ 1 := (div_le_one hM).2 hWM
  have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-(η * M))) (sub_nonneg.2 ht1)
    ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hWt : W = t * M := by rw [ht, div_mul_cancel₀ W hM.ne']
  have e1 : -(η * W) = t * -(η * M) := by rw [hWt]; ring
  have e2 : chord η M W = 1 - t + t * exp (-(η * M)) := by
    simp only [chord, ht]
    ring
  rw [e1, e2]
  exact hconv

-- The chord is positive between `0` and `M`.
private theorem chord_pos (η : ℝ) {M W : ℝ} (hW : 0 ≤ W) (hWM : W ≤ M) : 0 < chord η M W :=
  (Real.exp_pos _).trans_le (exp_le_chord η hW hWM)

-- The chord at `M` is `e^{-η M}`.
private theorem chord_self (η M : ℝ) : chord η M M = exp (-(η * M)) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [chord]
  · simp only [chord, mul_div_assoc, div_self hM, mul_one]
    ring

-- The chord at `0` is `1`.
private theorem chord_zero (η M : ℝ) : chord η M 0 = 1 := by simp [chord]

-- On a larger interval the chord is higher.
private theorem chord_mono (η : ℝ) {M M' W : ℝ} (hW : 0 ≤ W) (hWM : W ≤ M) (hMM : M ≤ M') :
    chord η M W ≤ chord η M' W := by
  rcases (hW.trans hWM).eq_or_lt with hM | hM
  · obtain rfl : W = 0 := by linarith
    rw [chord_zero, chord_zero]
  have hM' : 0 < M' := hM.trans_le hMM
  have h := exp_le_chord η hM.le hMM
  simp only [chord] at h ⊢
  have hk : (1 - exp (-(η * M'))) / M' ≤ (1 - exp (-(η * M))) / M := by
    rw [div_le_div_iff₀ hM' hM]
    have : (1 - exp (-(η * M'))) * M / M' ≤ 1 - exp (-(η * M)) := by linarith
    rw [div_le_iff₀ hM'] at this
    linarith
  have e1 : (1 - exp (-(η * M))) * W / M = (1 - exp (-(η * M))) / M * W := by ring
  have e2 : (1 - exp (-(η * M'))) * W / M' = (1 - exp (-(η * M'))) / M' * W := by ring
  rw [e1, e2]
  nlinarith

-- The algebra of the product of two chords.
private theorem chord_mul_aux {E₁ E₂ u v L : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (hα : E₁ ≤ 1 - (1 - E₁ * E₂) * L) (hβ : E₂ ≤ 1 - (1 - E₁ * E₂) * (1 - L)) :
    (1 - (1 - E₁) * u) * (1 - (1 - E₂) * v) ≤ 1 - (1 - E₁ * E₂) * (L * u + (1 - L) * v) := by
  have key : 1 - (1 - E₁ * E₂) * (L * u + (1 - L) * v) - (1 - (1 - E₁) * u) * (1 - (1 - E₂) * v) =
      (1 - (1 - E₁ * E₂) * L - E₁) * (u * (1 - v)) +
        (1 - (1 - E₁ * E₂) * (1 - L) - E₂) * (v * (1 - u)) := by ring
  have h1 : 0 ≤ (1 - (1 - E₁ * E₂) * L - E₁) * (u * (1 - v)) :=
    mul_nonneg (by linarith) (mul_nonneg hu0 (by linarith))
  have h2 : 0 ≤ (1 - (1 - E₁ * E₂) * (1 - L) - E₂) * (v * (1 - u)) :=
    mul_nonneg (by linarith) (mul_nonneg hv0 (by linarith))
  linarith

-- The product of two chords is at most the chord of the sums.
private theorem chord_mul (η : ℝ) {M₁ M₂ W₁ W₂ : ℝ} (hW₁ : 0 ≤ W₁) (hWM₁ : W₁ ≤ M₁)
    (hW₂ : 0 ≤ W₂) (hWM₂ : W₂ ≤ M₂) :
    chord η M₁ W₁ * chord η M₂ W₂ ≤ chord η (M₁ + M₂) (W₁ + W₂) := by
  rcases (hW₁.trans hWM₁).eq_or_lt with hM₁ | hM₁
  · obtain rfl : W₁ = 0 := by linarith
    rw [← hM₁, chord_zero, one_mul, zero_add, zero_add]
  rcases (hW₂.trans hWM₂).eq_or_lt with hM₂ | hM₂
  · obtain rfl : W₂ = 0 := by linarith
    rw [← hM₂, chord_zero, mul_one, add_zero, add_zero]
  have hS : 0 < M₁ + M₂ := add_pos hM₁ hM₂
  have hE : exp (-(η * (M₁ + M₂))) = exp (-(η * M₁)) * exp (-(η * M₂)) := by
    rw [← Real.exp_add]; ring_nf
  have hα := exp_le_chord η hM₁.le (le_add_of_nonneg_right hM₂.le)
  have hβ := exp_le_chord η hM₂.le (le_add_of_nonneg_left hM₁.le)
  simp only [chord, hE] at hα hβ ⊢
  have hL : M₂ / (M₁ + M₂) = 1 - M₁ / (M₁ + M₂) := by field_simp; ring
  have e1 : (1 - exp (-(η * M₁)) * exp (-(η * M₂))) * M₁ / (M₁ + M₂) =
      (1 - exp (-(η * M₁)) * exp (-(η * M₂))) * (M₁ / (M₁ + M₂)) := by ring
  have e2 : (1 - exp (-(η * M₁)) * exp (-(η * M₂))) * M₂ / (M₁ + M₂) =
      (1 - exp (-(η * M₁)) * exp (-(η * M₂))) * (1 - M₁ / (M₁ + M₂)) := by rw [← hL]; ring
  rw [e1] at hα
  rw [e2] at hβ
  have h := chord_mul_aux (div_nonneg hW₁ hM₁.le) ((div_le_one hM₁).2 hWM₁)
    (div_nonneg hW₂ hM₂.le) ((div_le_one hM₂).2 hWM₂) hα hβ
  have e3 : (1 - exp (-(η * M₁)) * exp (-(η * M₂))) * (W₁ + W₂) / (M₁ + M₂) =
      (1 - exp (-(η * M₁)) * exp (-(η * M₂))) *
        (M₁ / (M₁ + M₂) * (W₁ / M₁) + (1 - M₁ / (M₁ + M₂)) * (W₂ / M₂)) := by
    rw [← hL]; field_simp
  rw [e3, mul_div_assoc, mul_div_assoc]
  exact h

-- A product of chords is at most the chord of the sums.
private theorem chord_prod {ι : Type*} (η : ℝ) (s : Finset ι) (M W : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ W i ∧ W i ≤ M i) :
    ∏ i ∈ s, chord η (M i) (W i) ≤ chord η (∑ i ∈ s, M i) (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chord_zero]
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, sum_insert hj]
    have hjs := h j (mem_insert_self j s)
    have hs : ∀ i ∈ s, 0 ≤ W i ∧ W i ≤ M i := fun i hi => h i (mem_insert_of_mem hi)
    calc chord η (M j) (W j) * ∏ i ∈ s, chord η (M i) (W i)
        ≤ chord η (M j) (W j) * chord η (∑ i ∈ s, M i) (∑ i ∈ s, W i) :=
          mul_le_mul_of_nonneg_left (ih hs) (chord_pos η hjs.1 hjs.2).le
      _ ≤ _ := chord_mul η hjs.1 hjs.2 (sum_nonneg fun i hi => (hs i hi).1)
          (sum_le_sum fun i hi => (hs i hi).2)

-- Hoeffding's lemma for a law on two points: `log (1 + q (e^s - 1)) ≤ s q + s² / 8`.
private theorem log_two_point_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ℝ) :
    log (1 + q * (exp s - 1)) ≤ s * q + s ^ 2 / 8 := by
  classical
  have hsum : ∑ b : Bool, ENNReal.ofReal (if b then q else 1 - q) = 1 := by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add hq0 (by linarith)]
    simp
  set P : PMF Bool := PMF.ofFintype (fun b => ENNReal.ofReal (if b then q else 1 - q)) hsum
  set μ : MeasureTheory.Measure Bool := P.toMeasure
  set Y : Bool → ℝ := fun b => if b then 1 else 0
  have hb : ∀ᵐ b ∂μ, Y b ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.ae_of_all _ fun b => by cases b <;> simp [Y]
  have hX := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (measurable_of_finite Y).aemeasurable hb
  have hmgf := hX.mgf_le s
  have hP : ∀ b, (P b).toReal = if b then q else 1 - q := fun b => by
    cases b <;> simp [P, ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - q)]
  have hmean : ∫ b, Y b ∂μ = q := by
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp [hP, Y]
  have hlhs : ProbabilityTheory.mgf (fun b => Y b - ∫ b, Y b ∂μ) μ s =
      exp (-(s * q)) * (1 + q * (exp s - 1)) := by
    rw [ProbabilityTheory.mgf, PMF.integral_eq_sum, Fintype.sum_bool, hmean]
    simp only [hP, Y, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    rw [show s * (1 - q) = s + -(s * q) by ring, show s * (0 - q) = -(s * q) by ring,
      Real.exp_add]
    ring
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  rw [hlhs, hc] at hmgf
  have hpos : 0 < 1 + q * (exp s - 1) := by
    have : 1 + q * (exp s - 1) = (1 - q) + q * exp s := by ring
    rw [this]
    rcases hq0.eq_or_lt with rfl | hq
    · simp
    · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos hq (Real.exp_pos s))
  have h2 : 1 + q * (exp s - 1) ≤ exp (s * q + s ^ 2 / 8) := by
    have h3 : exp (s * q + s ^ 2 / 8) = exp (s * q) * exp (1 / 4 * s ^ 2 / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    have h4 := Real.exp_pos (s * q)
    have h5 : exp (-(s * q)) * exp (s * q) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(s * q))]
  calc log (1 + q * (exp s - 1)) ≤ log (exp (s * q + s ^ 2 / 8)) := Real.log_le_log hpos h2
    _ = s * q + s ^ 2 / 8 := Real.log_exp _

-- The normalizer of a policy is at most the chord of the largest and the mean total loss.
private theorem normalizer_le_chord [Nonempty A] {H : ℕ} (η : ℝ) {σ : ∀ h, X h → A → ℝ}
    (hσ : IsPolicy H σ) {ℓ : ∀ h, X h → A → ℝ} (hℓ : ∀ h < H, ∀ x a, 0 ≤ ℓ h x a) :
    ∀ h x, normalizer p H η σ ℓ h x ≤ chord η (planMax p H ℓ h x) (planMean p H σ ℓ h x) := by
  have hV := planMean_nonneg p hσ hℓ
  have hVm := planMean_le_planMax p hσ ℓ
  have hZ := normalizer_pos p η hσ ℓ
  refine down_induction H (fun h hh x => ?_) (fun h hh ih x => ?_)
  · rw [normalizer_of_le p hh, planMax_of_le p hh, planMean_of_le p hh, chord_zero]
  · rw [normalizer_of_lt p hh, planMean_of_lt p hh]
    set m := planMax p H ℓ h x
    have hW : ∀ a, 0 ≤ ℓ h x a + ∑ y ∈ next p h x a, planMean p H σ ℓ (h + 1) y ∧
        ℓ h x a + ∑ y ∈ next p h x a, planMean p H σ ℓ (h + 1) y ≤
          ℓ h x a + ∑ y ∈ next p h x a, planMax p H ℓ (h + 1) y := fun a =>
      ⟨add_nonneg (hℓ h hh x a) (sum_nonneg fun y _ => hV _ y),
        add_le_add le_rfl (sum_le_sum fun y _ => hVm _ y)⟩
    have hm : ∀ a, ℓ h x a + ∑ y ∈ next p h x a, planMax p H ℓ (h + 1) y ≤ m := fun a => by
      simp only [m, planMax_of_lt p hh]
      exact le_sup' (fun a => ℓ h x a + ∑ y ∈ next p h x a, planMax p H ℓ (h + 1) y) (mem_univ a)
    have hterm : ∀ a, σ h x a * exp (-(η * ℓ h x a)) *
        ∏ y ∈ next p h x a, normalizer p H η σ ℓ (h + 1) y ≤
          σ h x a * chord η m (ℓ h x a + ∑ y ∈ next p h x a, planMean p H σ ℓ (h + 1) y) := by
      intro a
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ((hσ h hh x).1 a)
      have hprod := chord_prod η (next p h x a) (fun y => planMax p H ℓ (h + 1) y)
        (fun y => planMean p H σ ℓ (h + 1) y) fun y _ => ⟨hV _ y, hVm _ y⟩
      have hle : ∏ y ∈ next p h x a, normalizer p H η σ ℓ (h + 1) y ≤
          ∏ y ∈ next p h x a, chord η (planMax p H ℓ (h + 1) y) (planMean p H σ ℓ (h + 1) y) :=
        prod_le_prod₀ (fun y _ => (hZ _ y).le) fun y _ => ih y
      calc exp (-(η * ℓ h x a)) * ∏ y ∈ next p h x a, normalizer p H η σ ℓ (h + 1) y
          ≤ chord η (ℓ h x a) (ℓ h x a) * chord η (∑ y ∈ next p h x a, planMax p H ℓ (h + 1) y)
              (∑ y ∈ next p h x a, planMean p H σ ℓ (h + 1) y) := by
            rw [chord_self]
            exact mul_le_mul_of_nonneg_left (hle.trans hprod) (Real.exp_pos _).le
        _ ≤ chord η (ℓ h x a + ∑ y ∈ next p h x a, planMax p H ℓ (h + 1) y)
              (ℓ h x a + ∑ y ∈ next p h x a, planMean p H σ ℓ (h + 1) y) :=
            chord_mul η (hℓ h hh x a) le_rfl (sum_nonneg fun y _ => hV _ y)
              (sum_le_sum fun y _ => hVm _ y)
        _ ≤ chord η m (ℓ h x a + ∑ y ∈ next p h x a, planMean p H σ ℓ (h + 1) y) :=
            chord_mono η (hW a).1 (hW a).2 (hm a)
    refine (sum_le_sum fun a _ => hterm a).trans_eq ?_
    simp only [chord, mul_sub, sum_sub_distrib, mul_one, (hσ h hh x).2]
    congr 1
    rw [mul_div_assoc, sum_div, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    ring

/-- **For a policy $\sigma$ on the first $H$ levels of a tree of decisions with at least one
action, nonnegative losses and every real rate $\eta$, the sum of $\log Z(x)$ over the states $x$
of level $0$ is at most $-\eta \langle \mu_\sigma, \ell \rangle + \eta^2 M^2 / 8$, where $M$ is the
largest total loss of a plan.**

Let $X_0, X_1, \dots$ be finite sets of states and $A$ a finite set of actions, and give every state
$y$ of level $h + 1$ a parent $(x, a)$, a state $x$ of level $h$ and an action $a$; $(x, a)$ leads
to the states of level $h + 1$ whose parent is $(x, a)$. A policy $\sigma$ on the first $H$ levels
gives a probability law $\sigma_h(x, \cdot)$ on the actions at every state $x$ of every level $h <
H$; $\rho_\sigma(x)$ is the product of the probabilities of the actions of $\sigma$ on the way to
$x$, with $\rho_\sigma(x) = 1$ at the level $0$. For real losses $\ell_h(x, a)$, $\langle
\mu_\sigma, \ell \rangle = \sum_{h < H} \sum_x \sum_a \rho_\sigma(x)\, \sigma_h(x, a)\, \ell_h(x,
a)$, and $D(\pi \,\|\, \sigma) = \sum_{h < H} \sum_x \rho_\pi(x) \sum_a \pi_h(x, a) \log(\pi_h(x, a)
/ \sigma_h(x, a))$. For a real rate $\eta$, the normalizer is $Z(x) = 1$ at the levels $h \ge H$ and
$Z(x) = \sum_a \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y)$ at a state $x$ of a level $h <
H$, the product over the states $y$ that $(x, a)$ leads to, and the update is $\sigma^+_h(x, a) =
\sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y) / Z(x)$. With at least one action, $m(x) = 0$ at
the levels $h \ge H$ and $m(x) = \max_a (\ell_h(x, a) + \sum_y m(y))$ at a state $x$ of a level $h <
H$, the sum over the states $y$ that $(x, a)$ leads to; $m(x)$ stands for the largest total loss of
a plan from $x$ on.

Let $\sigma$ be a policy on the first $H$ levels and $\ell_h(x, a) \ge 0$ for every $h < H$ and all
$x$ and $a$. Then, with $M = \sum_x m(x)$ over the states of level $0$,
$$\sum_x \log Z(x) \le -\eta \langle \mu_\sigma, \ell \rangle + \frac{\eta^2 M^2}{8},$$ the sum
over the states of level $0$.

Source: for one state and $H = 1$ the bound is Hoeffding's lemma for the law $\sigma$ on the losses,
which lie in $[0, M]$: W. Hoeffding, *Probability inequalities for sums of bounded random
variables*, Journal of the American Statistical Association 58 (1963). On a tree the bound also
follows (not formalized) from the same lemma for the total loss $L \in [0, M]$ of a plan drawn with
independent actions of laws $\sigma_h(x, \cdot)$ at the states: the product of the $Z(x)$ over the
states of level $0$ is the mean of $e^{-\eta L}$, and the mean of $L$ is $\langle \mu_\sigma, \ell
\rangle$. Derived here: the bound on a tree, for every real rate, with its proof. -/
theorem sum_log_normalizer_le [Nonempty A] (H : ℕ) (η : ℝ) {σ : ∀ h, X h → A → ℝ}
    (hσ : IsPolicy H σ) {ℓ : ∀ h, X h → A → ℝ} (hℓ : ∀ h < H, ∀ x a, 0 ≤ ℓ h x a) :
    ∑ x, log (normalizer p H η σ ℓ 0 x) ≤
      -(η * planLoss p H σ ℓ) + η ^ 2 * (∑ x, planMax p H ℓ 0 x) ^ 2 / 8 := by
  have hZ := normalizer_pos p η hσ ℓ
  have hV := planMean_nonneg p hσ hℓ
  have hVm := planMean_le_planMax p hσ ℓ
  set M := ∑ x, planMax p H ℓ 0 x
  set L := planLoss p H σ ℓ
  have hL : ∑ x, planMean p H σ ℓ 0 x = L := sum_planMean_zero p H σ ℓ
  have hL0 : 0 ≤ L := hL ▸ sum_nonneg fun x _ => hV 0 x
  have hLM : L ≤ M := hL ▸ sum_le_sum fun x _ => hVm 0 x
  have hprod : ∏ x, normalizer p H η σ ℓ 0 x ≤ chord η M L := by
    rw [← hL]
    exact (prod_le_prod₀ (fun x _ => (hZ 0 x).le) fun x _ =>
      normalizer_le_chord p η hσ hℓ 0 x).trans
      (chord_prod η univ _ _ fun x _ => ⟨hV 0 x, hVm 0 x⟩)
  rw [← Real.log_prod fun x _ => (hZ 0 x).ne']
  refine (Real.log_le_log (prod_pos fun x _ => hZ 0 x) hprod).trans ?_
  rcases (hL0.trans hLM).eq_or_lt with hM | hM
  · have hL' : L = 0 := by linarith
    rw [hL', ← hM, chord_zero, Real.log_one]
    simp
  have e : chord η M L = 1 + L / M * (exp (-(η * M)) - 1) := by
    simp only [chord]
    ring
  rw [e]
  have h := log_two_point_le (div_nonneg hL0 hM.le) ((div_le_one hM).2 hLM) (-(η * M))
  have e2 : -(η * M) * (L / M) + (-(η * M)) ^ 2 / 8 = -(η * L) + η ^ 2 * M ^ 2 / 8 := by
    field_simp
  linarith

/-! ### Mirror descent on the tree -/

/-- **The policies of mirror descent on a tree of decisions, with one update per round.** For a
start policy $\sigma_0$, a real rate $\eta$ and losses $\ell_t$ for the rounds $t = 0, 1, \dots$,
$\sigma_{t+1} = \sigma_t^+$ is the update of $\sigma_t$ from the last level up with the loss
$\ell_t$: $\sigma^+_h(x, a) = \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y) / Z(x)$, with the
normalizer $Z$ and the product over the states $y$ that $(x, a)$ leads to.

Source: the iteration of the update of T. Kozuno, P. Ménard, R. Munos and M. Valko, *Learning in
two-player zero-sum partially observable Markov games with perfect recall*, Advances in Neural
Information Processing Systems 34 (NeurIPS 2021); written here with the loss of every state known
in every round. -/
noncomputable def run (H : ℕ) (η : ℝ) (σ₀ : ∀ h, X h → A → ℝ) (ℓ : ℕ → ∀ h, X h → A → ℝ) :
    ℕ → ∀ h, X h → A → ℝ
  | 0 => σ₀
  | t + 1 => update p H η (run H η σ₀ ℓ t) (ℓ t)

-- Every policy of the run is a positive policy.
private theorem run_spec {H : ℕ} (η : ℝ) {σ₀ : ∀ h, X h → A → ℝ} (hσ₀ : IsPolicy H σ₀)
    (hpos : ∀ h < H, ∀ x a, 0 < σ₀ h x a) (ℓ : ℕ → ∀ h, X h → A → ℝ) (t : ℕ) :
    IsPolicy H (run p H η σ₀ ℓ t) ∧ ∀ h < H, ∀ x a, 0 < run p H η σ₀ ℓ t h x a := by
  induction t with
  | zero => exact ⟨hσ₀, hpos⟩
  | succ t ih =>
    have h := update_spec p H η ih.1 ih.2 (ℓ t)
    exact ⟨h.2.1, h.2.2.1⟩

/-- **For a positive start policy on the first $H$ levels of a tree of decisions with at least
one action, a rate $\eta > 0$ and nonnegative losses whose largest total over a plan is at most $M$
in every round, mirror descent with one update per state has regret at most
$D(\pi \,\|\, \sigma_0) / \eta + \eta T M^2 / 8$ after $T$ rounds against every policy $\pi$.**

Let $X_0, X_1, \dots$ be finite sets of states and $A$ a finite set of actions, and give every state
$y$ of level $h + 1$ a parent $(x, a)$, a state $x$ of level $h$ and an action $a$; $(x, a)$ leads
to the states of level $h + 1$ whose parent is $(x, a)$. A policy $\sigma$ on the first $H$ levels
gives a probability law $\sigma_h(x, \cdot)$ on the actions at every state $x$ of every level $h <
H$; $\rho_\sigma(x)$ is the product of the probabilities of the actions of $\sigma$ on the way to
$x$, with $\rho_\sigma(x) = 1$ at the level $0$. For real losses $\ell_h(x, a)$, $\langle
\mu_\sigma, \ell \rangle = \sum_{h < H} \sum_x \sum_a \rho_\sigma(x)\, \sigma_h(x, a)\, \ell_h(x,
a)$, and $D(\pi \,\|\, \sigma) = \sum_{h < H} \sum_x \rho_\pi(x) \sum_a \pi_h(x, a) \log(\pi_h(x, a)
/ \sigma_h(x, a))$. For a real rate $\eta$, the normalizer is $Z(x) = 1$ at the levels $h \ge H$ and
$Z(x) = \sum_a \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y)$ at a state $x$ of a level $h <
H$, the product over the states $y$ that $(x, a)$ leads to, and the update is $\sigma^+_h(x, a) =
\sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y) / Z(x)$. For a start policy $\sigma_0$ and losses
$\ell_0, \ell_1, \dots$, the policy of the round $t + 1$ is $\sigma_{t+1} = \sigma_t^+$, the update
of $\sigma_t$ with the loss $\ell_t$. For a loss $\ell$ and at least one action, $m(x) = 0$ at the
levels $h \ge H$ and $m(x) = \max_a (\ell_h(x, a) + \sum_y m(y))$ at a state $x$ of a level $h < H$,
the sum over the states $y$ that $(x, a)$ leads to; $m(x)$ stands for the largest total loss of a
plan from $x$ on.

Let $\sigma_0$ be a policy on the first $H$ levels with $\sigma_{0,h}(x, a) > 0$ for every $h < H$
and all $x$ and $a$, let $\eta > 0$, and for every round $t < T$ let $\ell_{t,h}(x, a) \ge 0$ for
every $h < H$ and all $x$ and $a$, and let the sum of $m(x)$ for the loss $\ell_t$ over the states
of level $0$ be at most $M$. Then, for every policy $\pi$ on the first $H$ levels,
$$\sum_{t < T} \bigl(\langle \mu_{\sigma_t}, \ell_t \rangle - \langle \mu_\pi, \ell_t \rangle\bigr)
\le \frac{D(\pi \,\|\, \sigma_0)}{\eta} + \frac{\eta T M^2}{8}.$$

Source: for one state, $H = 1$, the uniform start, losses in $[0, 1]$, $M = 1$ and a policy $\pi$
that plays one action, the bound is the regret bound of the exponentially weighted forecaster: N.
Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press (2006).
The update is that of T. Kozuno, P. Ménard, R. Munos and M. Valko, *Learning in two-player zero-sum
partially observable Markov games with perfect recall*, Advances in Neural Information Processing
Systems 34 (NeurIPS 2021). Derived here: the bound on a tree with the constant $M^2 / 8$, for losses
known at every state, with its proof. -/
theorem regret_le [Nonempty A] (H : ℕ) {η : ℝ} (hη : 0 < η) {σ₀ : ∀ h, X h → A → ℝ}
    (hσ₀ : IsPolicy H σ₀) (hpos : ∀ h < H, ∀ x a, 0 < σ₀ h x a) {ℓ : ℕ → ∀ h, X h → A → ℝ}
    {T : ℕ} {M : ℝ} (hℓ : ∀ t < T, ∀ h < H, ∀ x a, 0 ≤ ℓ t h x a)
    (hM : ∀ t < T, ∑ x, planMax p H (ℓ t) 0 x ≤ M) {π : ∀ h, X h → A → ℝ} (hπ : IsPolicy H π) :
    ∑ t ∈ range T, (planLoss p H (run p H η σ₀ ℓ t) (ℓ t) - planLoss p H π (ℓ t)) ≤
      treeKL p H π σ₀ / η + η * T * M ^ 2 / 8 := by
  have hstep : ∀ t ∈ range T,
      η * (planLoss p H (run p H η σ₀ ℓ t) (ℓ t) - planLoss p H π (ℓ t)) ≤
        treeKL p H π (run p H η σ₀ ℓ t) - treeKL p H π (run p H η σ₀ ℓ (t + 1)) +
          η ^ 2 * M ^ 2 / 8 := by
    intro t ht
    have ht' := mem_range.1 ht
    have hr := run_spec p η hσ₀ hpos ℓ t
    have h1 := (update_spec p H η hr.1 hr.2 (ℓ t)).1 π hπ
    have h2 := sum_log_normalizer_le p H η hr.1 (hℓ t ht')
    have hM0 : 0 ≤ ∑ x, planMax p H (ℓ t) 0 x := sum_nonneg fun x _ =>
      (planMean_nonneg p hr.1 (hℓ t ht') 0 x).trans (planMean_le_planMax p hr.1 (ℓ t) 0 x)
    have hM2 : (∑ x, planMax p H (ℓ t) 0 x) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hM0 (hM t ht') 2
    have h3 := mul_le_mul_of_nonneg_left hM2 (sq_nonneg η)
    change η * planLoss p H π (ℓ t) + treeKL p H π (run p H η σ₀ ℓ t) =
      treeKL p H π (run p H η σ₀ ℓ (t + 1)) - _ at h1
    nlinarith
  have hsum := sum_le_sum hstep
  rw [← mul_sum, sum_add_distrib, sum_range_sub', sum_const, card_range, nsmul_eq_mul] at hsum
  have hT := (treeKL_nonneg_eq_zero_iff p hπ (run_spec p η hσ₀ hpos ℓ T).1
    (run_spec p η hσ₀ hpos ℓ T).2).1
  rw [div_add' _ _ _ hη.ne', le_div_iff₀ hη]
  change η * _ ≤ treeKL p H π σ₀ - _ + _ at hsum
  nlinarith

omit [DecidableEq A] in
-- The tuned constant: `a / r + r b = 2 √(a b)` for `r = √(a / b)`, written for the regret.
private theorem tuned_eq {a T M : ℝ} (ha : 0 < a) (hT : 0 < T) (hM : 0 < M) :
    a / √(8 * a / (T * M ^ 2)) + √(8 * a / (T * M ^ 2)) * T * M ^ 2 / 8 = M * √(T * a / 2) := by
  have hs : 0 < √(T * a / 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(T * a / 2) ^ 2 = T * a / 2 := Real.sq_sqrt (by positivity)
  have hr : √(8 * a / (T * M ^ 2)) = 4 * √(T * a / 2) / (T * M) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    generalize √(T * a / 2) = s at hs2 ⊢
    rw [show 4 * s / (T * M) * (4 * s / (T * M)) = 16 * s ^ 2 / (T * M) ^ 2 by ring, hs2]
    field_simp
    ring
  rw [hr]
  generalize √(T * a / 2) = s at hs hs2 ⊢
  have ha' : a = 2 * s ^ 2 / T := by
    rw [hs2]
    field_simp
  rw [ha']
  field_simp
  ring

/-- **From the uniform start on the first $H$ levels of a tree of decisions with at least one
action, the divergence to every policy is at most $N \log |A|$, where $N$ is the largest number of
states that one plan can reach; the regret after $T$ rounds is at most $N \log |A| / \eta + \eta T
M^2 / 8$ for a rate $\eta > 0$ and nonnegative losses whose largest total over a plan is at most
$M$; and with at least two actions, $N > 0$, $T \ge 1$, $M > 0$ and $\eta = \sqrt{8 N \log |A| / (T
M^2)}$, it is at most $M \sqrt{T N \log |A| / 2}$.**

Let $X_0, X_1, \dots$ be finite sets of states and $A$ a finite set of actions, and give every
state $y$ of level $h + 1$ a parent $(x, a)$, a state $x$ of level $h$ and an action $a$; $(x, a)$
leads to the states of level $h + 1$ whose parent is $(x, a)$. A policy $\sigma$ on the first $H$
levels gives a probability law $\sigma_h(x, \cdot)$ on the actions at every state $x$ of every
level $h < H$; $\rho_\sigma(x)$ is the product of the probabilities of the actions of $\sigma$ on
the way to $x$, with $\rho_\sigma(x) = 1$ at the level $0$. For real losses $\ell_h(x, a)$,
$\langle \mu_\sigma, \ell \rangle = \sum_{h < H} \sum_x \sum_a \rho_\sigma(x)\, \sigma_h(x, a)\,
\ell_h(x, a)$, and
$D(\pi \,\|\, \sigma) = \sum_{h < H} \sum_x \rho_\pi(x) \sum_a \pi_h(x, a) \log(\pi_h(x, a) /
\sigma_h(x, a))$.
For a real rate $\eta$, the normalizer is $Z(x) = 1$ at the levels $h \ge H$ and
$Z(x) = \sum_a \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y)$ at a state $x$ of a level
$h < H$, the product over the states $y$ that $(x, a)$ leads to, and the update is
$\sigma^+_h(x, a) = \sigma_h(x, a) e^{-\eta \ell_h(x, a)} \prod_y Z(y) / Z(x)$.
For a start policy $\sigma_0$ and losses $\ell_0, \ell_1, \dots$, $\sigma_{t+1} = \sigma_t^+$ is
the update of $\sigma_t$ with the loss $\ell_t$. For a cost $c$, $m_c(x) = 0$ at the levels
$h \ge H$ and $m_c(x) = \max_a (c_h(x, a) + \sum_y m_c(y))$ at a state $x$ of a level $h < H$,
the sum over the states $y$ that $(x, a)$ leads to; $N = \sum_x m_1(x)$ over the states of
level $0$, for the cost $1$. The uniform start is $\sigma_{0,h}(x, a) = 1 / |A|$. Then:

1. $D(\pi \,\|\, \sigma_0) \le N \log |A|$ for every policy $\pi$ on the first $H$ levels;
2. for every $\eta > 0$ and losses with $\ell_{t,h}(x, a) \ge 0$ for every $t < T$, $h < H$ and all
   $x$ and $a$, and with $\sum_x m_{\ell_t}(x) \le M$ over the states of level $0$ for every
   $t < T$, and for every policy $\pi$ on the first $H$ levels,
   $\sum_{t < T} (\langle \mu_{\sigma_t}, \ell_t \rangle - \langle \mu_\pi, \ell_t \rangle) \le
   N \log |A| / \eta + \eta T M^2 / 8$;
3. if $|A| \ge 2$, $N > 0$, $T \ge 1$ and $M > 0$, then for such losses, for every policy $\pi$ on
   the first $H$ levels and for $\eta = \sqrt{8 N \log |A| / (T M^2)}$,
   $\sum_{t < T} (\langle \mu_{\sigma_t}, \ell_t \rangle - \langle \mu_\pi, \ell_t \rangle) \le
   M \sqrt{T N \log |A| / 2}$.

Source: for one state, $H = 1$, losses in $[0, 1]$, $M = 1$ and a policy $\pi$ that plays one
action, item 2 is the regret bound of the exponentially weighted forecaster: N. Cesa-Bianchi and G.
Lugosi, *Prediction, Learning, and Games*, Cambridge University Press (2006). Derived here: the
statement on a tree, with its proof. -/
theorem uniform_start [Nonempty A] (H : ℕ) :
    (∀ π : ∀ h, X h → A → ℝ, IsPolicy H π →
      treeKL p H π (fun _ _ _ => (Fintype.card A : ℝ)⁻¹) ≤
        (∑ x, planMax p H (fun _ _ _ => 1) 0 x) * log (Fintype.card A)) ∧
    (∀ η > 0, ∀ (ℓ : ℕ → ∀ h, X h → A → ℝ) (T : ℕ) (M : ℝ),
      (∀ t < T, ∀ h < H, ∀ x a, 0 ≤ ℓ t h x a) → (∀ t < T, ∑ x, planMax p H (ℓ t) 0 x ≤ M) →
      ∀ π : ∀ h, X h → A → ℝ, IsPolicy H π →
        ∑ t ∈ range T, (planLoss p H (run p H η (fun _ _ _ => (Fintype.card A : ℝ)⁻¹) ℓ t) (ℓ t) -
          planLoss p H π (ℓ t)) ≤
          (∑ x, planMax p H (fun _ _ _ => 1) 0 x) * log (Fintype.card A) / η +
            η * T * M ^ 2 / 8) ∧
    (1 < Fintype.card A → 0 < ∑ x, planMax p H (fun _ _ _ => 1) 0 x →
      ∀ (ℓ : ℕ → ∀ h, X h → A → ℝ) (T : ℕ) (M : ℝ), 0 < T → 0 < M →
      (∀ t < T, ∀ h < H, ∀ x a, 0 ≤ ℓ t h x a) → (∀ t < T, ∑ x, planMax p H (ℓ t) 0 x ≤ M) →
      ∀ π : ∀ h, X h → A → ℝ, IsPolicy H π →
        ∑ t ∈ range T, (planLoss p H (run p H
            (√(8 * ((∑ x, planMax p H (fun _ _ _ => 1) 0 x) * log (Fintype.card A)) /
              (T * M ^ 2))) (fun _ _ _ => (Fintype.card A : ℝ)⁻¹) ℓ t) (ℓ t) -
          planLoss p H π (ℓ t)) ≤
          M * √(T * ((∑ x, planMax p H (fun _ _ _ => 1) 0 x) * log (Fintype.card A)) / 2)) := by
  set N := ∑ x, planMax p H (fun _ _ _ => 1) 0 x
  set u : ∀ h, X h → A → ℝ := fun _ _ _ => (Fintype.card A : ℝ)⁻¹
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hu : IsPolicy H u := fun h _ x =>
    ⟨fun _ => (inv_pos.2 hn).le, by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']⟩
  have hupos : ∀ h < H, ∀ x a, 0 < u h x a := fun _ _ _ _ => inv_pos.2 hn
  have hlog : 0 ≤ log (Fintype.card A) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD : ∀ π : ∀ h, X h → A → ℝ, IsPolicy H π → treeKL p H π u ≤ N * log (Fintype.card A) := by
    intro π hπ
    have hle : treeKL p H π u ≤ planLoss p H π (fun _ _ _ => 1) * log (Fintype.card A) := by
      simp only [treeKL, planLoss, sum_mul]
      refine sum_le_sum fun h hh => sum_le_sum fun x _ => ?_
      have hh' := mem_range.1 hh
      have hρ := reach_nonneg p hπ h hh'.le x
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_one, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hρ
      rcases ((hπ h hh' x).1 a).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ h0.le
        have h1 : π h x a ≤ 1 :=
          (hπ h hh' x).2 ▸ single_le_sum (fun b _ => (hπ h hh' x).1 b) (mem_univ a)
        rw [show u h x a = (Fintype.card A : ℝ)⁻¹ from rfl, div_inv_eq_mul,
          Real.log_mul h0.ne' hn.ne']
        linarith [Real.log_nonpos h0.le h1]
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ hlog)
    rw [← sum_planMean_zero p H π]
    exact sum_le_sum fun x _ => planMean_le_planMax p hπ _ 0 x
  have hreg : ∀ η > 0, ∀ (ℓ : ℕ → ∀ h, X h → A → ℝ) (T : ℕ) (M : ℝ),
      (∀ t < T, ∀ h < H, ∀ x a, 0 ≤ ℓ t h x a) → (∀ t < T, ∑ x, planMax p H (ℓ t) 0 x ≤ M) →
      ∀ π : ∀ h, X h → A → ℝ, IsPolicy H π →
        ∑ t ∈ range T, (planLoss p H (run p H η u ℓ t) (ℓ t) - planLoss p H π (ℓ t)) ≤
          N * log (Fintype.card A) / η + η * T * M ^ 2 / 8 := by
    intro η hη ℓ T M hℓ hM π hπ
    refine (regret_le p H hη hu hupos hℓ hM hπ).trans ?_
    gcongr
    exact hD π hπ
  refine ⟨hD, hreg, fun hA hN ℓ T M hT hM0 hℓ hM π hπ => ?_⟩
  have ha : 0 < N * log (Fintype.card A) :=
    mul_pos hN (Real.log_pos (by exact_mod_cast hA))
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hr : 0 < √(8 * (N * log (Fintype.card A)) / (T * M ^ 2)) :=
    Real.sqrt_pos.2 (by positivity)
  refine (hreg _ hr ℓ T M hℓ hM π hπ).trans_eq ?_
  exact tuned_eq ha hT' hM0

end MathlibExt.GameTheory.TreeMirrorDescent
