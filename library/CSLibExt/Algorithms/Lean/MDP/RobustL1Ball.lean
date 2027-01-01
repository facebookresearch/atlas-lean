/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robustness to errors of the transition laws in the $\ell^1$ distance

A planner does not trust its transition laws: at every state and action an adversary may replace
the law by any law within an $\ell^1$ distance $\beta$. What does this cost, and does it change
the decisions?

* `lawsNear`, `worstNext`, `worstNext_bounds`: the worst mean of a function $V$ over the laws within
  distance $\beta$ of a law $p$ is at least the mean under $p$ minus $(\beta/2)(\max V - \min V)$;
  when a state $s_0$ of largest $V$ on the support of $p$ has probability at least $\beta/2$, it
  equals the mean minus $(\beta/2)(V(s_0) - \min V)$.
* `robust_bellman_eq`: when every transition probability is at least $\beta/2$, the robust Bellman
  equations are the ordinary ones minus $\gamma (\beta/2)(\max V - \min V)$.
* `robust_value_eq`: then, for $0 \le \gamma < 1$, the robust value is the optimal value $V^*$ minus
  the constant $\gamma \beta (\max V^* - \min V^*)/(2(1 - \gamma))$, the robust value of a
  deterministic stationary policy is its value minus the same expression in its value, the robust
  values of deterministic stationary policies are at most the robust value, and such a policy
  reaches the robust value at every state exactly when its value is the optimal value.
* `gambleMDP`, `gamble_robust_choice`: without that condition the robust decision can differ from
  the optimal one: in an example with 4 states a planner who trusts the laws takes a fair gamble, a
  robust planner the sure option.

**Reading.** An agent at the start may move to a state that pays $9/20$ at every step, or gamble
on a fair coin between a state that pays $1$ at every step and a state that pays nothing. With
discount $1/2$ the action values prefer the gamble ($1/2$ against $9/20$); against an adversary
who may move a mass up to $1/5$ in every law ($\beta = 2/5$) the robust action values prefer the
sure option ($3/10$ against $1/4$). When instead every transition probability is at least
$\beta/2$, the robust action values are the optimal action values minus a constant, so the robust
planner prefers the same actions, and the price of robustness is the same at every state.

Nothing is claimed on the optimality of the robust value among policies that are not deterministic
and stationary.

## References

* G. N. Iyengar, *Robust dynamic programming*, Mathematics of Operations Research 30 (2005).
* A. Nilim and L. El Ghaoui, *Robust control of Markov decision processes with uncertain
  transition matrices*, Operations Research 53 (2005).
* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
  Journal of Machine Learning Research 11 (2010).
* E. Derman, M. Geist and S. Mannor, *Twice regularized MDPs and the equivalence between
  robustness and regularization*, Advances in Neural Information Processing Systems 34 (2021).
* N. Kumar, K. Levy, K. Wang and S. Mannor, *Efficient policy iteration for robust Markov decision
  processes via regularization* (2022).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RobustL1Ball

open Finset

variable {S A : Type*} [Fintype S]

/-- **Laws within an $\ell^1$ distance of a vector.** For a finite set $S$, a vector
$p : S \to \mathbb{R}$ and a real number $\beta$, the set of the laws $q$ on $S$, with
$q(s) \ge 0$ and $\sum_s q(s) = 1$, such that $\sum_s |q(s) - p(s)| \le \beta$.

Source: the sets of transition laws within an $\ell^1$ distance of an estimate of
T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), in substance; written here as a set of
vectors. -/
def lawsNear (p : S → ℝ) (β : ℝ) : Set (S → ℝ) :=
  {q | (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 ∧ ∑ s, |q s - p s| ≤ β}

/-- **Worst mean of a function over the laws within an $\ell^1$ distance of a vector.** For a
finite set $S$, vectors $p, V : S \to \mathbb{R}$ and a real number $\beta$, the infimum of
$\sum_s q(s) V(s)$ over the laws $q$ on $S$ with $\sum_s |q(s) - p(s)| \le \beta$. The infimum of
the empty set is taken to be $0$; the set is not empty when $p$ is a law and $\beta \ge 0$.

Source: the inner problem of robust dynamic programming with transition laws chosen separately
for every state and action, in substance in G. N. Iyengar, *Robust dynamic programming*,
Mathematics of Operations Research 30 (2005), and A. Nilim and L. El Ghaoui, *Robust control of
Markov decision processes with uncertain transition matrices*, Operations Research 53 (2005);
written here for $\ell^1$ sets. -/
noncomputable def worstNext (p V : S → ℝ) (β : ℝ) : ℝ :=
  sInf ((fun q => ∑ s, q s * V s) '' lawsNear p β)

-- a law is within every nonnegative distance of itself
private lemma self_mem_lawsNear {p : S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1) {β : ℝ}
    (hβ : 0 ≤ β) : p ∈ lawsNear p β :=
  ⟨hp0, hp1, by simpa using hβ⟩

-- the mean of `V` under a law is at least the least value of `V`
private lemma inf'_le_sum_mul [Nonempty S] {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s)
    (hq1 : ∑ s, q s = 1) (V : S → ℝ) : univ.inf' univ_nonempty V ≤ ∑ s, q s * V s := by
  calc univ.inf' univ_nonempty V = ∑ s, q s * univ.inf' univ_nonempty V := by
        rw [← Finset.sum_mul, hq1, one_mul]
    _ ≤ ∑ s, q s * V s :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ s))
          (hq0 s)

-- the means of `V` over the laws near `p` are bounded below
private lemma bddBelow_means (p V : S → ℝ) (β : ℝ) :
    BddBelow ((fun q => ∑ s, q s * V s) '' lawsNear p β) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, by rintro _ ⟨_, ⟨-, hq1, -⟩, rfl⟩; simp at hq1⟩
  · exact ⟨univ.inf' univ_nonempty V, by
      rintro _ ⟨q, ⟨hq0, hq1, -⟩, rfl⟩; exact inf'_le_sum_mul hq0 hq1 V⟩

-- the worst mean is at most the mean under every law near `p`
private lemma worstNext_le {p V q : S → ℝ} {β : ℝ} (hq : q ∈ lawsNear p β) :
    worstNext p V β ≤ ∑ s, q s * V s :=
  csInf_le (bddBelow_means p V β) ⟨q, hq, rfl⟩

-- a lower bound of the means under all laws near `p` bounds the worst mean
private lemma le_worstNext {p V : S → ℝ} {β c : ℝ} (hne : (lawsNear p β).Nonempty)
    (h : ∀ q ∈ lawsNear p β, c ≤ ∑ s, q s * V s) : c ≤ worstNext p V β :=
  le_csInf (hne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact h q hq)

-- the worst mean does not decrease when `V` increases
private lemma worstNext_mono {p V W : S → ℝ} {β : ℝ} (hne : (lawsNear p β).Nonempty)
    (hVW : V ≤ W) : worstNext p V β ≤ worstNext p W β :=
  le_worstNext hne fun _ hq => (worstNext_le hq).trans
    (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hVW s) (hq.1 s))

-- adding a constant to `V` adds it to the worst mean
private lemma worstNext_add_const {p V : S → ℝ} {β : ℝ} (hne : (lawsNear p β).Nonempty)
    (c : ℝ) : worstNext p (fun s => V s + c) β = worstNext p V β + c := by
  have hsum : ∀ q ∈ lawsNear p β, ∑ s, q s * (V s + c) = ∑ s, q s * V s + c := by
    intro q hq
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq.2.1, one_mul]
  refine le_antisymm ?_ ?_
  · have h : worstNext p (fun s => V s + c) β - c ≤ worstNext p V β :=
      le_worstNext hne fun q hq => by
        have := worstNext_le (V := fun s => V s + c) hq
        rw [hsum q hq] at this
        linarith
    linarith
  · exact le_worstNext hne fun q hq => by
      rw [hsum q hq]
      linarith [worstNext_le (V := V) hq]

-- the mean under a law near `p` loses at most `β / 2` times a bound of `V - min V` on the states
-- where it puts less mass than `p`
private lemma sum_mul_ge [Nonempty S] {p q V : S → ℝ} {β : ℝ} (hp1 : ∑ s, p s = 1)
    (hq : q ∈ lawsNear p β) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s, q s < p s → V s - univ.inf' univ_nonempty V ≤ B) :
    ∑ s, p s * V s - β / 2 * B ≤ ∑ s, q s * V s := by
  set m := univ.inf' univ_nonempty V
  have hd : ∑ s, (q s - p s) = 0 := by rw [Finset.sum_sub_distrib, hq.2.1, hp1, sub_self]
  have hpt : ∀ s, -B * ((|q s - p s| - (q s - p s)) / 2) ≤ (q s - p s) * (V s - m) := by
    intro s
    have hVm : 0 ≤ V s - m := sub_nonneg.2 (Finset.inf'_le _ (mem_univ s))
    rcases le_or_gt 0 (q s - p s) with h | h
    · rw [abs_of_nonneg h, sub_self, zero_div, mul_zero]
      exact mul_nonneg h hVm
    · rw [abs_of_neg h]
      have := hB s (by linarith)
      nlinarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ univ) => hpt s
  have h1 : ∑ s, (q s - p s) * (V s - m) = ∑ s, q s * V s - ∑ s, p s * V s := by
    have : ∑ s, (q s - p s) * (V s - m) =
        ∑ s, (q s * V s - p s * V s) - (∑ s, (q s - p s)) * m := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, hd, zero_mul, sub_zero, Finset.sum_sub_distrib]
  have h2 : ∑ s, -B * ((|q s - p s| - (q s - p s)) / 2) = -B * ((∑ s, |q s - p s|) / 2) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, hd, sub_zero]
  rw [h1, h2] at hsum
  have := hq.2.2
  nlinarith

/-- **The worst mean over the laws within an $\ell^1$ distance $\beta \ge 0$ of a law $p$ loses at
most $\beta/2$ times the span of $V$, and exactly $\beta/2$ times $V(s_0) - \min V$ when a state
$s_0$ of largest value on the support of $p$ has probability at least $\beta/2$.** Let $S$ be a
finite nonempty set, $p$ a law on $S$ ($p(s) \ge 0$, $\sum_s p(s) = 1$), $V : S \to \mathbb{R}$
and $\beta \ge 0$, and let $W$ be the infimum of $\sum_s q(s) V(s)$ over the laws $q$ with
$\sum_s |q(s) - p(s)| \le \beta$. Then:

1. $W \ge \sum_s p(s) V(s) - (\beta/2)(\max V - \min V)$;
2. for every state $s_0$ with $p(s_0) \ge \beta/2$ and $V(s) \le V(s_0)$ for all $s$ with
   $p(s) > 0$, $W = \sum_s p(s) V(s) - (\beta/2)(V(s_0) - \min V)$.

Source: in substance, the maximization version, where mass is moved to a state of largest value,
is the inner step of extended value iteration in T. Jaksch, R. Ortner and P. Auer, *Near-optimal
regret bounds for reinforcement learning*, Journal of Machine Learning Research 11 (2010).
Derived here: the statement for the minimization, with its proof. -/
theorem worstNext_bounds [Nonempty S] {p : S → ℝ} (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    {β : ℝ} (hβ : 0 ≤ β) (V : S → ℝ) :
    ∑ s, p s * V s - β / 2 * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V)
        ≤ worstNext p V β ∧
      ∀ s₀, β / 2 ≤ p s₀ → (∀ s, 0 < p s → V s ≤ V s₀) →
        worstNext p V β = ∑ s, p s * V s - β / 2 * (V s₀ - univ.inf' univ_nonempty V) := by
  classical
  have hne : (lawsNear p β).Nonempty := ⟨p, self_mem_lawsNear hp0 hp1 hβ⟩
  refine ⟨le_worstNext hne fun q hq => sum_mul_ge hp1 hq ?_ fun s _ => ?_, fun s₀ hs₀ hsupp => ?_⟩
  · exact sub_nonneg.2 ((Finset.inf'_le _ (mem_univ (Classical.arbitrary S))).trans
      (Finset.le_sup' _ (mem_univ _)))
  · exact sub_le_sub_right (Finset.le_sup' _ (mem_univ s)) _
  obtain ⟨s₁, -, hs₁⟩ := Finset.exists_min_image univ V univ_nonempty
  have hm : univ.inf' univ_nonempty V = V s₁ :=
    le_antisymm (Finset.inf'_le _ (mem_univ s₁)) (Finset.le_inf' _ _ fun s _ => hs₁ s (mem_univ s))
  set q : S → ℝ := fun s => p s - (if s = s₀ then β / 2 else 0) + (if s = s₁ then β / 2 else 0)
  have hq : q ∈ lawsNear p β := by
    refine ⟨fun s => ?_, ?_, ?_⟩
    · have h1 : (0 : ℝ) ≤ if s = s₁ then β / 2 else 0 := by split_ifs <;> linarith
      have h0 : (if s = s₀ then β / 2 else 0) ≤ p s := by
        split_ifs with h
        · subst h; exact hs₀
        · exact hp0 s
      simp only [q]
      linarith
    · simp only [q, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        mem_univ, ↓reduceIte, hp1]
      ring
    · calc ∑ s, |q s - p s|
          ≤ ∑ s, ((if s = s₀ then β / 2 else 0) + (if s = s₁ then β / 2 else 0)) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have e : q s - p s = -(if s = s₀ then β / 2 else 0) + (if s = s₁ then β / 2 else 0) :=
              by simp only [q]; ring
            rw [e]
            refine (abs_add_le _ _).trans ?_
            rw [abs_neg]
            gcongr <;> split_ifs <;> simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ β / 2)]
        _ = β := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp only [mem_univ, ↓reduceIte]
            ring
  refine le_antisymm ?_ ?_
  · calc worstNext p V β ≤ ∑ s, q s * V s := worstNext_le hq
      _ = ∑ s, p s * V s - β / 2 * (V s₀ - univ.inf' univ_nonempty V) := by
          simp only [q, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, hm]
          ring
  · refine le_worstNext hne fun q' hq' => sum_mul_ge hp1 hq' (sub_nonneg.2
      (Finset.inf'_le _ (mem_univ s₀))) fun s hs => ?_
    exact sub_le_sub_right (hsupp s (lt_of_le_of_lt (hq'.1 s) hs)) _

-- subtracting a constant commutes with the largest value
private lemma sup'_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    s.sup' hs (fun i => f i - c) = s.sup' hs f - c :=
  (Finset.apply_sup'_eq_sup'_comp hs (fun x => x - c)
    fun x y => (max_sub_sub_right x y c).symm).symm

-- subtracting a constant commutes with the least value
private lemma inf'_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    s.inf' hs (fun i => f i - c) = s.inf' hs f - c :=
  (Finset.apply_inf'_eq_inf'_comp hs (fun x => x - c)
    fun x y => (min_sub_sub_right x y c).symm).symm

-- the span does not change when a constant is subtracted
private lemma span_sub_const [Nonempty S] (V : S → ℝ) (c : ℝ) :
    univ.sup' univ_nonempty (fun s => V s - c) - univ.inf' univ_nonempty (fun s => V s - c) =
      univ.sup' univ_nonempty V - univ.inf' univ_nonempty V := by
  rw [sup'_sub_const, inf'_sub_const]
  ring

-- the robust action values when every transition probability is at least `β / 2`
private lemma robust_qValue [Nonempty S] {M : MDP S A ℝ} (hM : M.Stochastic) {β : ℝ}
    (hβ : 0 ≤ β) (hmin : ∀ s a s', β / 2 ≤ M.prob s a s') (γ : ℝ) (V : S → ℝ) (s : S) (a : A) :
    M.reward s a + γ * worstNext (M.prob s a) V β =
      qValue M γ V s a - γ * (β / 2) * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) :=
  by
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image univ V univ_nonempty
  have hsup : univ.sup' univ_nonempty V = V s₀ :=
    le_antisymm (Finset.sup'_le _ _ fun s _ => hs₀ s (mem_univ s)) (Finset.le_sup' _ (mem_univ s₀))
  rw [(worstNext_bounds (hM.1 s a) (hM.2 s a) hβ V).2 s₀ (hmin s a s₀)
    (fun s' _ => hs₀ s' (mem_univ s')), hsup, qValue]
  ring

variable [Fintype A] [Nonempty A]

/-- **When every transition probability is at least $\beta/2$, with $\beta \ge 0$, the robust
Bellman equations are the ordinary ones minus $\gamma (\beta/2)(\max V - \min V)$.** Let $M$ be a
Markov decision process with a finite nonempty set of states, a finite nonempty set of actions,
real rewards $r(s, a)$ and transition laws $P(s, a, \cdot)$, let $\beta \ge 0$ with
$P(s, a, s') \ge \beta/2$ for all $s, a, s'$, and let $\gamma$ and $V : S \to \mathbb{R}$ be
given. Write $W_\beta(s, a)$ for the infimum of $\sum_{s'} q(s') V(s')$ over the laws $q$ with
$\sum_{s'} |q(s') - P(s, a, s')| \le \beta$, and $\delta = \gamma (\beta/2)(\max V - \min V)$.
Then:

1. for every state $s$,
   $\max_a \big(r(s, a) + \gamma W_\beta(s, a)\big) =
   \max_a \big(r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\big) - \delta$;
2. for every deterministic stationary policy $\pi$ and every state $s$,
   $r(s, \pi(s)) + \gamma W_\beta(s, \pi(s)) =
   r(s, \pi(s)) + \gamma \sum_{s'} P(s, \pi(s), s') V(s') - \delta$.

Source: in substance, for perturbations of the transition laws of sum zero in a ball of the $\ell^1$
norm, chosen separately for every state and action, the robust Bellman operator is the ordinary one
minus $\gamma (\beta/2)(\max V - \min V)$ in N. Kumar, K. Levy, K. Wang and S. Mannor, *Efficient
policy iteration for robust Markov decision processes via regularization* (2022). Derived here: the
condition that every transition probability is at least $\beta/2$, under which every such
perturbation of a transition law is a law, and the statement under it, with its proof. -/
theorem robust_bellman_eq [Nonempty S] {M : MDP S A ℝ} (hM : M.Stochastic) {β : ℝ} (hβ : 0 ≤ β)
    (hmin : ∀ s a s', β / 2 ≤ M.prob s a s') (γ : ℝ) (V : S → ℝ) :
    (∀ s, univ.sup' univ_nonempty (fun a => M.reward s a + γ * worstNext (M.prob s a) V β) =
      bellman M γ V s -
        γ * (β / 2) * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V)) ∧
    ∀ (π : S → A) (s : S), M.reward s (π s) + γ * worstNext (M.prob s (π s)) V β =
      policyBellman M γ π V s -
        γ * (β / 2) * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) := by
  refine ⟨fun s => ?_, fun π s => robust_qValue hM hβ hmin γ V s (π s)⟩
  simp only [robust_qValue hM hβ hmin γ V s, sup'_sub_const, bellman]

omit [Fintype S] in
-- a monotone map with `F (V + c) ≤ F V + γ c`, `γ < 1`: every subsolution lies below every
-- fixed point
private lemma le_of_le_fixed [Finite S] {F : (S → ℝ) → S → ℝ} {γ : ℝ} (hγ1 : γ < 1)
    (hmono : ∀ V W, V ≤ W → F V ≤ F W)
    (htrans : ∀ V (c : ℝ), F (fun s => V s + c) ≤ fun s => F V s + γ * c)
    {W W' : S → ℝ} (hW : W ≤ F W) (hW' : F W' = W') : W ≤ W' := by
  have := Fintype.ofFinite S
  rcases isEmpty_or_nonempty S with hS | hS
  · exact fun s => isEmptyElim s
  set c := univ.sup' univ_nonempty (fun s => W s - W' s)
  have hc : ∀ s, W s - W' s ≤ c := fun s => Finset.le_sup' (fun s => W s - W' s) (mem_univ s)
  have hstep : ∀ s, W s - W' s ≤ γ * c := by
    intro s
    have h1 : W ≤ fun s => W' s + c := fun s => by linarith [hc s]
    have h2 := (hW s).trans ((hmono _ _ h1 s).trans (htrans W' c s))
    rw [hW'] at h2
    linarith
  have hcc : c ≤ γ * c := Finset.sup'_le _ _ fun s _ => hstep s
  have hc0 : c ≤ 0 := by nlinarith
  exact fun s => by linarith [hc s]

-- the robust optimality operator is monotone and shifts by `γ c`
private lemma robust_op_props {M : MDP S A ℝ} (hM : M.Stochastic) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ0 : 0 ≤ γ) :
    (∀ V W : S → ℝ, V ≤ W →
      (fun s => univ.sup' univ_nonempty (fun a => M.reward s a + γ * worstNext (M.prob s a) V β))
        ≤ fun s => univ.sup' univ_nonempty
          (fun a => M.reward s a + γ * worstNext (M.prob s a) W β)) ∧
    ∀ (V : S → ℝ) (c : ℝ),
      (fun s => univ.sup' univ_nonempty
        (fun a => M.reward s a + γ * worstNext (M.prob s a) (fun s' => V s' + c) β))
        ≤ fun s => univ.sup' univ_nonempty
          (fun a => M.reward s a + γ * worstNext (M.prob s a) V β) + γ * c := by
  have hne : ∀ s a, (lawsNear (M.prob s a) β).Nonempty :=
    fun s a => ⟨_, self_mem_lawsNear (hM.1 s a) (hM.2 s a) hβ⟩
  refine ⟨fun V W hVW s => Finset.sup'_mono_fun fun a _ => ?_, fun V c s => ?_⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (worstNext_mono (hne s a) hVW) hγ0)
  · refine Finset.sup'_le _ _ fun a _ => ?_
    rw [worstNext_add_const (hne s a)]
    have := Finset.le_sup' (fun a => M.reward s a + γ * worstNext (M.prob s a) V β) (mem_univ a)
    linarith

omit [Fintype A] [Nonempty A] in
-- the robust Bellman operator of a policy is monotone and shifts by `γ c`
private lemma robust_policy_op_props {M : MDP S A ℝ} (hM : M.Stochastic) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ0 : 0 ≤ γ) (π : S → A) :
    (∀ V W : S → ℝ, V ≤ W →
      (fun s => M.reward s (π s) + γ * worstNext (M.prob s (π s)) V β)
        ≤ fun s => M.reward s (π s) + γ * worstNext (M.prob s (π s)) W β) ∧
    ∀ (V : S → ℝ) (c : ℝ),
      (fun s => M.reward s (π s) + γ * worstNext (M.prob s (π s)) (fun s' => V s' + c) β)
        ≤ fun s => M.reward s (π s) + γ * worstNext (M.prob s (π s)) V β + γ * c := by
  have hne : ∀ s a, (lawsNear (M.prob s a) β).Nonempty :=
    fun s a => ⟨_, self_mem_lawsNear (hM.1 s a) (hM.2 s a) hβ⟩
  refine ⟨fun V W hVW s => ?_, fun V c s => ?_⟩
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (worstNext_mono (hne _ _) hVW) hγ0)
  · change M.reward s (π s) + γ * worstNext (M.prob s (π s)) (fun s' => V s' + c) β ≤
      M.reward s (π s) + γ * worstNext (M.prob s (π s)) V β + γ * c
    rw [worstNext_add_const (hne _ _)]
    linarith

-- the robust optimality equation has at most one solution
private lemma robust_unique {M : MDP S A ℝ} (hM : M.Stochastic) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {W W' : S → ℝ}
    (hW : ∀ s, W s = univ.sup' univ_nonempty
      (fun a => M.reward s a + γ * worstNext (M.prob s a) W β))
    (hW' : ∀ s, W' s = univ.sup' univ_nonempty
      (fun a => M.reward s a + γ * worstNext (M.prob s a) W' β)) : W = W' := by
  obtain ⟨hmono, htrans⟩ := robust_op_props hM (γ := γ) hβ hγ0
  exact le_antisymm
    (le_of_le_fixed hγ1 hmono htrans (fun s => (hW s).le) (funext fun s => (hW' s).symm))
    (le_of_le_fixed hγ1 hmono htrans (fun s => (hW' s).le) (funext fun s => (hW s).symm))

omit [Fintype A] [Nonempty A] in
-- the robust Bellman equation of a policy has at most one solution
private lemma robust_policy_unique {M : MDP S A ℝ} (hM : M.Stochastic) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) {W W' : S → ℝ}
    (hW : ∀ s, W s = M.reward s (π s) + γ * worstNext (M.prob s (π s)) W β)
    (hW' : ∀ s, W' s = M.reward s (π s) + γ * worstNext (M.prob s (π s)) W' β) : W = W' := by
  obtain ⟨hmono, htrans⟩ := robust_policy_op_props hM (γ := γ) hβ hγ0 π
  exact le_antisymm
    (le_of_le_fixed hγ1 hmono htrans (fun s => (hW s).le) (funext fun s => (hW' s).symm))
    (le_of_le_fixed hγ1 hmono htrans (fun s => (hW' s).le) (funext fun s => (hW s).symm))

omit [Fintype A] [Nonempty A] in
-- subtracting a constant from `V` subtracts `γ` times it from every action value
private lemma qValue_sub_const {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ) (V : S → ℝ) (c : ℝ)
    (s : S) (a : A) : qValue M γ (fun s' => V s' - c) s a = qValue M γ V s a - γ * c := by
  simp only [qValue, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hM.2 s a, one_mul]
  ring

-- the optimality operator commutes with subtracting a constant, up to the factor `γ`
private lemma bellman_sub_const {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ) (V : S → ℝ) (c : ℝ)
    (s : S) : bellman M γ (fun s' => V s' - c) s = bellman M γ V s - γ * c := by
  simp only [bellman, qValue_sub_const hM, sup'_sub_const]

/-- **When every transition probability is at least $\beta/2$, with $\beta \ge 0$ and
$0 \le \gamma < 1$, the robust value is the optimal value minus
$\kappa(V^*) = \gamma \beta (\max V^* - \min V^*)/(2(1 - \gamma))$, the robust action values are the
optimal action values minus $\kappa(V^*)$, the robust value of a deterministic stationary policy
$\pi$ is $V^\pi - \kappa(V^\pi)$, at most the robust value, and equal to it exactly when
$V^\pi = V^*$.** Let $M$ be a Markov decision process with a finite nonempty set of states $S$, a
finite nonempty set of actions, real rewards $r(s, a)$ and transition laws $P(s, a, \cdot)$, let
$\beta \ge 0$ with $P(s, a, s') \ge \beta/2$ for all $s, a, s'$, and $0 \le \gamma < 1$. For
$V : S \to \mathbb{R}$ write $W_\beta(V)(s, a)$ for the infimum of $\sum_{s'} q(s') V(s')$ over the
laws $q$ with $\sum_{s'} |q(s') - P(s, a, s')| \le \beta$, and
$\kappa(V) = \gamma \beta (\max V - \min V)/(2(1 - \gamma))$. Let $V^*$ satisfy
$V^*(s) = \max_a (r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*(s'))$ for every $s$ (the optimal
value). Then:

1. a function $W : S \to \mathbb{R}$ satisfies the robust optimality equation
   $W(s) = \max_a (r(s, a) + \gamma W_\beta(W)(s, a))$ for every $s$ exactly when
   $W = V^* - \kappa(V^*)$;
2. for all $s$ and $a$,
   $r(s, a) + \gamma W_\beta(V^* - \kappa(V^*))(s, a) =
   r(s, a) + \gamma \sum_{s'} P(s, a, s') V^*(s') - \kappa(V^*)$;
3. for every deterministic stationary policy $\pi$ and every $U$ with
   $U(s) = r(s, \pi(s)) + \gamma \sum_{s'} P(s, \pi(s), s') U(s')$ for every $s$ (the value of
   $\pi$), a function $W$ satisfies the robust equation of $\pi$,
   $W(s) = r(s, \pi(s)) + \gamma W_\beta(W)(s, \pi(s))$ for every $s$, exactly when
   $W = U - \kappa(U)$; moreover $U(s) - \kappa(U) \le V^*(s) - \kappa(V^*)$ for every $s$, with
   equality at every state exactly when $U = V^*$.

Source: in substance, for sets of transition laws chosen separately for every state and action, the
robust optimality equation and the robust equation of a policy have one solution each, and the
robust value is at least the robust value of every deterministic stationary policy: G. N. Iyengar,
*Robust dynamic programming*, Mathematics of Operations Research 30 (2005), and A. Nilim and L. El
Ghaoui, *Robust control of Markov decision processes with uncertain transition matrices*, Operations
Research 53 (2005). Derived here: under the condition that every transition probability is at least
$\beta/2$, the solutions $V^* - \kappa(V^*)$ and $V^\pi - \kappa(V^\pi)$, the robust action values
and the case of equality, with their proofs. -/
theorem robust_value_eq [Nonempty S] {M : MDP S A ℝ} (hM : M.Stochastic) {β γ : ℝ} (hβ : 0 ≤ β)
    (hmin : ∀ s a s', β / 2 ≤ M.prob s a s') (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {V : S → ℝ}
    (hV : bellman M γ V = V) :
    (∀ W : S → ℝ, (∀ s, W s = univ.sup' univ_nonempty
        (fun a => M.reward s a + γ * worstNext (M.prob s a) W β)) ↔
      W = fun s => V s - γ * β *
        (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) / (2 * (1 - γ))) ∧
    (∀ s a, M.reward s a + γ * worstNext (M.prob s a) (fun s' => V s' - γ * β *
        (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) / (2 * (1 - γ))) β =
      qValue M γ V s a - γ * β *
        (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) / (2 * (1 - γ))) ∧
    ∀ (π : S → A) (U : S → ℝ), policyBellman M γ π U = U →
      (∀ W : S → ℝ, (∀ s, W s = M.reward s (π s) + γ * worstNext (M.prob s (π s)) W β) ↔
        W = fun s => U s - γ * β *
          (univ.sup' univ_nonempty U - univ.inf' univ_nonempty U) / (2 * (1 - γ))) ∧
      (∀ s, U s - γ * β * (univ.sup' univ_nonempty U - univ.inf' univ_nonempty U) /
          (2 * (1 - γ)) ≤
        V s - γ * β * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) /
          (2 * (1 - γ))) ∧
      ((∀ s, U s - γ * β * (univ.sup' univ_nonempty U - univ.inf' univ_nonempty U) /
          (2 * (1 - γ)) =
        V s - γ * β * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) /
          (2 * (1 - γ))) ↔ U = V) := by
  have h1γ : (0 : ℝ) < 1 - γ := by linarith
  -- the price `κ` of a value function and its defining identity
  have hκ : ∀ X : S → ℝ, γ * β * (univ.sup' univ_nonempty X - univ.inf' univ_nonempty X) /
      (2 * (1 - γ)) = γ * (γ * β * (univ.sup' univ_nonempty X - univ.inf' univ_nonempty X) /
      (2 * (1 - γ))) + γ * (β / 2) * (univ.sup' univ_nonempty X - univ.inf' univ_nonempty X) := by
    intro X
    field_simp
    ring
  -- the shifted optimal value solves the robust optimality equation
  have hex : ∀ s, (fun s => V s - γ * β *
      (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) / (2 * (1 - γ))) s =
      univ.sup' univ_nonempty (fun a => M.reward s a + γ * worstNext (M.prob s a) (fun s => V s -
        γ * β * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) / (2 * (1 - γ))) β) := by
    intro s
    rw [(robust_bellman_eq hM hβ hmin γ _).1 s, bellman_sub_const hM, span_sub_const,
      congrFun hV s]
    linarith [hκ V]
  -- the shifted value of a policy solves its robust equation
  have hexπ : ∀ (π : S → A) (U : S → ℝ), policyBellman M γ π U = U → ∀ s,
      (fun s => U s - γ * β *
        (univ.sup' univ_nonempty U - univ.inf' univ_nonempty U) / (2 * (1 - γ))) s =
      M.reward s (π s) + γ * worstNext (M.prob s (π s)) (fun s => U s - γ * β *
        (univ.sup' univ_nonempty U - univ.inf' univ_nonempty U) / (2 * (1 - γ))) β := by
    intro π U hU s
    rw [(robust_bellman_eq hM hβ hmin γ _).2 π s, policyBellman, qValue_sub_const hM,
      span_sub_const, ← policyBellman, congrFun hU s]
    linarith [hκ U]
  refine ⟨fun W => ⟨fun hW => robust_unique hM hβ hγ0 hγ1 hW hex, fun hW => hW ▸ hex⟩,
    fun s a => ?_, fun π U hU => ⟨fun W => ⟨fun hW => robust_policy_unique hM hβ hγ0 hγ1 π hW
      (hexπ π U hU), fun hW => hW ▸ hexπ π U hU⟩, ?_, ?_⟩⟩
  · rw [robust_qValue hM hβ hmin, qValue_sub_const hM, span_sub_const]
    linarith [hκ V]
  · -- the robust value of the policy is a subsolution of the robust optimality equation
    obtain ⟨hmono, htrans⟩ := robust_op_props hM (γ := γ) hβ hγ0
    have hle := le_of_le_fixed (W := fun s => U s - γ * β *
        (univ.sup' univ_nonempty U - univ.inf' univ_nonempty U) / (2 * (1 - γ))) hγ1 hmono
      htrans (fun s => (hexπ π U hU s).le.trans (Finset.le_sup'
        (fun a => M.reward s a + γ * worstNext (M.prob s a) (fun s => U s - γ * β *
          (univ.sup' univ_nonempty U - univ.inf' univ_nonempty U) / (2 * (1 - γ))) β)
        (mem_univ (π s)))) (funext fun s => (hex s).symm)
    exact fun s => hle s
  · refine ⟨fun h => ?_, fun h => by subst h; exact fun s => rfl⟩
    set κU := γ * β * (univ.sup' univ_nonempty U - univ.inf' univ_nonempty U) / (2 * (1 - γ))
    set κV := γ * β * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) / (2 * (1 - γ))
    have hUV : U = fun s => V s - (κV - κU) := funext fun s => by linarith [h s]
    have hspan := span_sub_const V (κV - κU)
    rw [← hUV] at hspan
    have hκeq : κU = κV := by simp only [κU, κV, hspan]
    rw [hUV, hκeq]
    funext s
    ring

/-- **The Markov decision process of the gamble.** The states are $0, 1, 2, 3$ and two actions $0$
(safe) and $1$ (gamble). From state $0$ the safe action leads to state $1$ and the gamble to state
$2$ or $3$ with probability $1/2$ each; states $1, 2, 3$ are absorbing whatever the action. The
reward is $9/20$ in state $1$, $1$ in state $2$ and $0$ in states $0$ and $3$, whatever the
action.

Source: introduced here as notation. -/
noncomputable def gambleMDP : MDP (Fin 4) (Fin 2) ℝ where
  reward s _ := ![0, 9 / 20, 1, 0] s
  prob s a s' :=
    if s = 0 then
      (if a = 0 then (if s' = 1 then 1 else 0) else (if s' = 2 ∨ s' = 3 then 1 / 2 else 0))
    else if s' = s then 1 else 0

-- a sum over the states `0, 1, 2, 3`
private lemma sum_fin4 (f : Fin 4 → ℝ) : ∑ s, f s = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring_nf
  rfl

-- the largest of two values over two actions
private lemma sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => by fin_cases a <;> simp)
    (max_le (Finset.le_sup' f (mem_univ 0)) (Finset.le_sup' f (mem_univ 1)))

-- the gamble process is stochastic
private lemma gambleMDP_stochastic : gambleMDP.Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · simp only [gambleMDP]
    split_ifs <;> norm_num
  · fin_cases s <;> fin_cases a <;> norm_num [gambleMDP, sum_fin4]

-- the least robust value of the gamble process
private lemma inf'_gamble :
    univ.inf' univ_nonempty (![3 / 10, 3 / 4, 5 / 3, 0] : Fin 4 → ℝ) = 0 := by
  refine le_antisymm (Finset.inf'_le _ (mem_univ 3)) (Finset.le_inf' _ _ fun s _ => ?_)
  fin_cases s <;> norm_num

-- the worst means of the robust value of the gamble process
private lemma worstNext_gamble (s : Fin 4) (a : Fin 2) :
    worstNext (gambleMDP.prob s a) ![3 / 10, 3 / 4, 5 / 3, 0] (2 / 5) =
      if s = 0 then (if a = 0 then 3 / 5 else 1 / 2) else ![0, 3 / 5, 4 / 3, 0] s := by
  have hb := fun (s₀ : Fin 4) => (worstNext_bounds (gambleMDP_stochastic.1 s a)
    (gambleMDP_stochastic.2 s a) (by norm_num : (0 : ℝ) ≤ 2 / 5)
    (![3 / 10, 3 / 4, 5 / 3, 0] : Fin 4 → ℝ)).2 s₀
  -- the state of largest value on the support of each transition law
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin 4, s₀ = if s = 0 then (if a = 0 then 1 else 2) else s := ⟨_, rfl⟩
  have hp : 2 / 5 / 2 ≤ gambleMDP.prob s a s₀ := by
    subst hs₀
    fin_cases s <;> fin_cases a <;> norm_num [gambleMDP]
  have hsupp : ∀ s', 0 < gambleMDP.prob s a s' →
      (![3 / 10, 3 / 4, 5 / 3, 0] : Fin 4 → ℝ) s' ≤ ![3 / 10, 3 / 4, 5 / 3, 0] s₀ := by
    intro s'
    subst hs₀
    fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [gambleMDP]
  rw [hb s₀ hp hsupp, inf'_gamble, sum_fin4]
  subst hs₀
  fin_cases s <;> fin_cases a <;> norm_num [gambleMDP]

/-- **Against errors of $\ell^1$ size $2/5$ in the transition laws of the gamble process with
discount $1/2$, the robust value at the start is $3/10$, reached by the safe action, while the
action values of the solution of the Bellman optimality equation prefer the gamble, $1/2$ against
$9/20$.** In the process of the gamble
(state $0$: a safe action to state $1$ or a fair gamble between states $2$ and $3$; states $1, 2, 3$
absorbing with rewards $9/20$, $1$ and $0$), with discount $\gamma = 1/2$ and $\beta = 2/5$, write
$W_\beta(W)(s, a)$ for the infimum of $\sum_{s'} q(s') W(s')$ over the laws $q$ within $\ell^1$
distance $\beta$ of the transition law of $(s, a)$. Then:

1. the transition laws are laws;
2. a function $W$ on the states $0, 1, 2, 3$ satisfies
   $W(s) = \max_a (r(s, a) + \gamma W_\beta(W)(s, a))$ for every $s$ exactly when
   $W = (3/10, 3/4, 5/3, 0)$;
3. at state $0$ the robust value of the safe action is $3/10$ and that of the gamble is $1/4$;
4. the function $V = (1/2, 9/10, 2, 0)$ solves the Bellman optimality equation
   $V(s) = \max_a (r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s'))$;
5. at state $0$ the action values $r(0, a) + \gamma \sum_{s'} P(0, a, s') V(s')$ of this $V$ are
   $9/20$ for the safe action and $1/2$ for the gamble.

Source: introduced here. -/
theorem gamble_robust_choice :
    gambleMDP.Stochastic ∧
    (∀ W : Fin 4 → ℝ, (∀ s, W s = univ.sup' univ_nonempty
        (fun a => gambleMDP.reward s a + 1 / 2 * worstNext (gambleMDP.prob s a) W (2 / 5))) ↔
      W = ![3 / 10, 3 / 4, 5 / 3, 0]) ∧
    gambleMDP.reward 0 0 + 1 / 2 * worstNext (gambleMDP.prob 0 0) ![3 / 10, 3 / 4, 5 / 3, 0]
      (2 / 5) = 3 / 10 ∧
    gambleMDP.reward 0 1 + 1 / 2 * worstNext (gambleMDP.prob 0 1) ![3 / 10, 3 / 4, 5 / 3, 0]
      (2 / 5) = 1 / 4 ∧
    bellman gambleMDP (1 / 2) ![1 / 2, 9 / 10, 2, 0] = ![1 / 2, 9 / 10, 2, 0] ∧
    qValue gambleMDP (1 / 2) ![1 / 2, 9 / 10, 2, 0] 0 0 = 9 / 20 ∧
    qValue gambleMDP (1 / 2) ![1 / 2, 9 / 10, 2, 0] 0 1 = 1 / 2 := by
  have hsol : ∀ s, (![3 / 10, 3 / 4, 5 / 3, 0] : Fin 4 → ℝ) s = univ.sup' univ_nonempty
      (fun a => gambleMDP.reward s a + 1 / 2 *
        worstNext (gambleMDP.prob s a) ![3 / 10, 3 / 4, 5 / 3, 0] (2 / 5)) := by
    intro s
    rw [sup'_fin_two]
    simp only [worstNext_gamble]
    fin_cases s <;> simp [gambleMDP] <;> norm_num
  refine ⟨gambleMDP_stochastic, fun W => ⟨fun hW => robust_unique gambleMDP_stochastic
    (by norm_num) (by norm_num) (by norm_num) hW hsol, fun hW => hW ▸ hsol⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [worstNext_gamble]
    norm_num [gambleMDP]
  · rw [worstNext_gamble]
    norm_num [gambleMDP]
  · funext s
    simp only [bellman, sup'_fin_two]
    fin_cases s <;> norm_num [qValue, gambleMDP, sum_fin4]
  · norm_num [qValue, gambleMDP, sum_fin4]
  · norm_num [qValue, gambleMDP, sum_fin4]

end Cslib.Algorithms.Lean.MarkovDecision.RobustL1Ball
