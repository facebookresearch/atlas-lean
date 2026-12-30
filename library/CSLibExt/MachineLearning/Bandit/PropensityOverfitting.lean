/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.Distributions.CochranIndependence

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.GameTheory.EvolutionaryDynamicsModel

/-!
# Logged rewards shifted by a constant: inverse-propensity against self-normalized estimates

A policy can be learned from logged feedback: actions were chosen with given propensities $\mu$,
their rewards were recorded, and a new policy $\pi$ (a function $\pi \ge 0$ on the actions with
$\sum_a \pi(a) = 1$) is chosen to maximize an estimate of its value. Does it matter whether the
rewards are written in $[0, 1]$ or as negative losses $r_i - 1$ in $[-1, 0]$? Take a finite set $A$
of actions, propensities $\mu(a) > 0$ for every action, which need not sum to $1$, and $n \ge 1$
logs, the actions $a_i$ with the rewards $r_i$. With the weights $w_i = \pi(a_i) / \mu(a_i)$, the
inverse-propensity estimate is $\mathrm{IPS}(\pi) = \frac{1}{n} \sum_i w_i r_i$ and the
self-normalized estimate is $\mathrm{SN}(\pi) = \sum_i w_i r_i / \sum_i w_i$. Shifting every reward
by the same $c$ adds $c \cdot \frac{1}{n} \sum_i w_i$ to $\mathrm{IPS}(\pi)$, an amount that can
depend on $\pi$, and, when $\sum_i w_i \ne 0$, exactly $c$ to $\mathrm{SN}(\pi)$. When every logged
reward is negative and some action was never logged, a function $\pi \ge 0$ scores at least as high
as every policy exactly when it vanishes on the logged actions, so the maximizing policies play only
actions never logged; when every logged reward is positive, the maximizing policies play only logged
actions. For every shift $c$, the largest $\mathrm{SN}$ of the shifted rewards over the $\pi \ge 0$
with $\sum_i w_i > 0$ is the largest empirical mean of a logged action plus $c$.

* `ips` and `selfNormalized`: the two estimates; the empirical mean of the rewards logged for an
  action is `ProbabilityTheory.groupMean`, with the convention $x / 0 = 0$ for an action never
  logged.
* `shift`: for all propensities, logs and $\pi$ and every shift $c$, $\mathrm{IPS}$ moves by
  $c \cdot \frac{1}{n} \sum_i w_i$, and $\mathrm{SN}$ moves by $c$ when $\sum_i w_i \ne 0$.
* `ips_maximizers_of_negative`: for a finite set of actions, $\mu > 0$, $n \ge 1$, negative logged
  rewards and an action never logged, a function $\pi \ge 0$, not required to sum to $1$, has
  $\mathrm{IPS}$ at least that of every policy exactly when $\pi(a_i) = 0$ for every log.
* `ips_maximizers_of_positive`: for a finite set of actions, $\mu > 0$, $n \ge 1$ and positive
  logged rewards, a policy that maximizes $\mathrm{IPS}$ puts mass only on logged actions $a$ with
  the largest $\sum_{i : a_i = a} r_i / \mu(a)$.
* `selfNormalized_best`: for $\mu > 0$ and a logged action $a_0$ of largest empirical mean among
  the logged actions, for every shift $c$ the shifted $\mathrm{SN}$ of every $\pi \ge 0$ with
  $\sum_i w_i > 0$ is at most the mean of $a_0$ plus $c$, with equality at the point mass on $a_0$.

**Reading.** For a finite set of actions, $\mu > 0$, $n \ge 1$ logs with rewards $0 < r_i < 1$ and
an action never logged, the policies that maximize $\mathrm{IPS}$ for the rewards $r_i$ play only
logged actions, while those that maximize it for the shifted rewards $r_i - 1 < 0$ play only actions
never logged: writing the same data as losses changes the decision. The self-normalized estimate of
every $\pi$ with $\sum_i w_i \ne 0$ moves by exactly $c$ under a shift by $c$.

## References

* D. G. Horvitz and D. J. Thompson, *A generalization of sampling without replacement from a finite
  universe*, Journal of the American Statistical Association 47 (1952).
* A. Swaminathan and T. Joachims, *The self-normalized estimator for counterfactual learning*,
  Advances in Neural Information Processing Systems 28 (2015).
* T. Joachims, A. Swaminathan and M. de Rijke, *Deep learning with logged bandit feedback*,
  International Conference on Learning Representations (2018).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.PropensityOverfitting

open Finset
open ProbabilityTheory (groupMean)

variable {A : Type*} {n : ℕ}

/-- **The inverse-propensity estimate of a policy from logs with propensities $\mu$.** For a real
function $\mu$ on a set of actions, $n$ logs with the actions $a_i$ and the rewards $r_i$, and a
real function $\pi$ on the actions (a policy when $\pi \ge 0$ and $\sum_a \pi(a) = 1$),
$$
\mathrm{IPS}(\pi) = \frac{1}{n} \sum_{i} \frac{\pi(a_i)}{\mu(a_i)}\, r_i.
$$
With the convention $x / 0 = 0$, a log whose action has $\mu(a_i) = 0$ contributes $0$, and the
estimate is $0$ when $n = 0$.

Source: the inverse-propensity average of logged bandit feedback, which uses the principle of
weighting each observation by the inverse of its probability of D. G. Horvitz and D. J. Thompson,
*A generalization of sampling without replacement from a finite universe*, Journal of the American
Statistical Association 47 (1952). -/
noncomputable def ips (μ : A → ℝ) (acts : Fin n → A) (rews : Fin n → ℝ) (π : A → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k, π (acts k) / μ (acts k) * rews k

/-- **The self-normalized estimate of a policy from logs with propensities $\mu$.** For a real
function $\mu$ on a set of actions, $n$ logs with the actions $a_i$ and the rewards $r_i$, a real
function $\pi$ on the actions and the weights $w_i = \pi(a_i) / \mu(a_i)$,
$$
\mathrm{SN}(\pi) = \frac{\sum_i w_i r_i}{\sum_i w_i}.
$$
With the convention $x / 0 = 0$, the weight of a log with $\mu(a_i) = 0$ is $0$, and the estimate is
$0$ when $\sum_i w_i = 0$.

Source: the estimate studied for learning in A. Swaminathan and T. Joachims, *The self-normalized
estimator for counterfactual learning*, Advances in Neural Information Processing Systems 28 (2015).
-/
noncomputable def selfNormalized (μ : A → ℝ) (acts : Fin n → A) (rews : Fin n → ℝ)
    (π : A → ℝ) : ℝ :=
  (∑ k, π (acts k) / μ (acts k) * rews k) / ∑ k, π (acts k) / μ (acts k)

-- Sums over the logs, grouped by action over a set of actions that contains every logged action.
private lemma regroup [DecidableEq A] (acts : Fin n → A) (s : Finset A) (hs : ∀ t, acts t ∈ s)
    (f : A → ℝ) (g : Fin n → ℝ) :
    ∑ t, f (acts t) * g t = ∑ a ∈ s, f a * ∑ t, if acts t = a then g t else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp [mul_ite, hs t]

-- The empirical mean of an action as a quotient of sums over all logs.
private lemma groupMean_eq [DecidableEq A] (acts : Fin n → A) (rews : Fin n → ℝ) (a : A) :
    groupMean acts rews a =
      (∑ k, if acts k = a then rews k else 0) / ∑ k, if acts k = a then (1 : ℝ) else 0 := by
  rw [ProbabilityTheory.groupMean, sum_filter, card_filter]
  push_cast
  rfl

/-- **For all propensities, logs and functions $\pi$, shifting every logged reward by $c$ adds
$c \cdot \frac{1}{n} \sum_i \pi(a_i)/\mu(a_i)$ to the inverse-propensity estimate and, when
$\sum_i \pi(a_i)/\mu(a_i) \ne 0$, exactly $c$ to the self-normalized estimate.** Let $\mu$ be a real
function on the actions, $a_i$ and $r_i$ the actions and rewards of $n$ logs, $\pi$ a real function
on the actions and $c$ real, and write $w_i = \pi(a_i) / \mu(a_i)$. Then:

1. the inverse-propensity estimate of the rewards $r_i + c$ is
   $\mathrm{IPS}(\pi) + c \cdot \frac{1}{n} \sum_i w_i$;
2. if $\sum_i w_i \ne 0$, the self-normalized estimate of the rewards $r_i + c$ is
   $\mathrm{SN}(\pi) + c$.

Source: in substance, both items, the shift of the first estimate and the translation equivariance
of the second, are in A. Swaminathan and T. Joachims, *The self-normalized estimator for
counterfactual learning*, Advances in Neural Information Processing Systems 28 (2015); the shift of
the first estimate in the learning objective is also in T. Joachims, A. Swaminathan and M. de Rijke,
*Deep learning with logged bandit feedback*, International Conference on Learning Representations
(2018). -/
theorem shift (μ : A → ℝ) (acts : Fin n → A) (rews : Fin n → ℝ) (π : A → ℝ) (c : ℝ) :
    ips μ acts (fun k => rews k + c) π =
      ips μ acts rews π + c * ((n : ℝ)⁻¹ * ∑ k, π (acts k) / μ (acts k)) ∧
    (∑ k, π (acts k) / μ (acts k) ≠ 0 →
      selfNormalized μ acts (fun k => rews k + c) π = selfNormalized μ acts rews π + c) := by
  refine ⟨?_, fun hD => ?_⟩
  · simp only [ips, mul_add, sum_add_distrib, ← sum_mul]
    ring
  · simp only [selfNormalized, mul_add, sum_add_distrib, ← sum_mul]
    field_simp

/-- **For a finite set of actions, propensities $\mu > 0$, $n \ge 1$ logs with negative rewards and
an action never logged, a function $\pi \ge 0$, not required to sum to $1$, has an
inverse-propensity estimate at least that of every policy exactly when it vanishes on the logged
actions.** Let $A$ be a finite set, $\mu(a) > 0$ for every $a \in A$, $n \ge 1$, and let the logs
have the actions $a_i$ and the rewards $r_i < 0$, with some action $b$ different from every $a_i$.
Then a function $\pi \ge 0$ on $A$, $\pi = 0$ included, satisfies
$\mathrm{IPS}(\pi') \le \mathrm{IPS}(\pi)$ for every policy $\pi'$ (every $\pi' \ge 0$ with
$\sum_a \pi'(a) = 1$) exactly when $\pi(a_i) = 0$ for every log $i$.

Source: in substance, propensity overfitting is described in A. Swaminathan and T. Joachims, *The
self-normalized estimator for counterfactual learning*, Advances in Neural Information Processing
Systems 28 (2015). Derived here: this characterization for negative rewards, with its proof. -/
theorem ips_maximizers_of_negative [Fintype A] {μ : A → ℝ} (hμ : ∀ a, 0 < μ a) (hn : 0 < n)
    {acts : Fin n → A} {rews : Fin n → ℝ} (hneg : ∀ k, rews k < 0) (hun : ∃ b, ∀ k, acts k ≠ b)
    {π : A → ℝ} (hπ : ∀ a, 0 ≤ π a) :
    (∀ π' : A → ℝ, (∀ a, 0 ≤ π' a) → ∑ a, π' a = 1 → ips μ acts rews π' ≤ ips μ acts rews π) ↔
      ∀ k, π (acts k) = 0 := by
  let _ : DecidableEq A := (Fintype.equivFin A).decidableEq
  obtain ⟨b, hb⟩ := hun
  have hterm : ∀ π' : A → ℝ, (∀ a, 0 ≤ π' a) → ∀ t, π' (acts t) / μ (acts t) * rews t ≤ 0 :=
    fun π' h t => mul_nonpos_of_nonneg_of_nonpos (div_nonneg (h _) (hμ _).le) (hneg t).le
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hle : ∀ π' : A → ℝ, (∀ a, 0 ≤ π' a) → ips μ acts rews π' ≤ 0 := fun π' h =>
    mul_nonpos_of_nonneg_of_nonpos hn'.le (sum_nonpos fun t _ => hterm π' h t)
  constructor
  · intro hmax t
    -- the point mass on an action that was never logged has the estimate `0`
    set δ : A → ℝ := fun a => if a = b then 1 else 0 with hδ
    have hδ0 : ∀ a, 0 ≤ δ a := fun a => by
      simp only [hδ]
      split_ifs <;> norm_num
    have hδ1 : ∑ a, δ a = 1 := by simp [hδ]
    have hδips : ips μ acts rews δ = 0 := by
      simp only [ips, hδ]
      rw [sum_eq_zero fun j _ => by simp [hb j], mul_zero]
    have h0 : 0 ≤ ips μ acts rews π := hδips ▸ hmax δ hδ0 hδ1
    have hsum : ∑ t, π (acts t) / μ (acts t) * rews t = 0 := by
      have hips0 : ips μ acts rews π = 0 := le_antisymm (hle π hπ) h0
      simp only [ips] at hips0
      rcases mul_eq_zero.1 hips0 with h | h
      · exact absurd h hn'.ne'
      · exact h
    have hi := (sum_eq_zero_iff_of_nonpos fun j _ => hterm π hπ j).1 hsum t (mem_univ t)
    rcases mul_eq_zero.1 hi with h | h
    · rcases div_eq_zero_iff.1 h with h' | h'
      · exact h'
      · exact absurd h' (hμ _).ne'
    · exact absurd h (hneg t).ne
  · intro h0 π' hπ' _
    have : ips μ acts rews π = 0 := by simp [ips, h0]
    rw [this]
    exact hle π' hπ'

/-- **For a finite set of actions, propensities $\mu > 0$ and $n \ge 1$ logs with positive rewards,
every policy that maximizes the inverse-propensity estimate over the policies plays only logged
actions $a$ with the largest $\sum_{i : a_i = a} r_i / \mu(a)$.** Let $A$ be a finite set,
$\mu(a) > 0$ for every $a \in A$, $n \ge 1$, and let the logs have the actions $a_i$ and the rewards
$r_i > 0$. Let $\pi$ be a policy ($\pi \ge 0$ with $\sum_a \pi(a) = 1$) with
$\mathrm{IPS}(\pi') \le \mathrm{IPS}(\pi)$ for every policy $\pi'$, and let $\pi(a) > 0$. Then:

1. $a = a_i$ for some log $i$;
2. $\sum_{i : a_i = a'} r_i / \mu(a') \le \sum_{i : a_i = a} r_i / \mu(a)$ for every action $a'$.

Source: derived here, with its proof: this necessary condition on the support of a maximizing policy
for positive rewards. -/
theorem ips_maximizers_of_positive [Fintype A] [DecidableEq A] {μ : A → ℝ} (hμ : ∀ a, 0 < μ a)
    (hn : 0 < n) {acts : Fin n → A} {rews : Fin n → ℝ} (hpos : ∀ k, 0 < rews k) {π : A → ℝ}
    (hπ : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    (hmax : ∀ π' : A → ℝ, (∀ a, 0 ≤ π' a) → ∑ a, π' a = 1 →
      ips μ acts rews π' ≤ ips μ acts rews π) (a : A) (ha : 0 < π a) :
    (∃ k, acts k = a) ∧ ∀ a', (∑ k, if acts k = a' then rews k else 0) / μ a' ≤
      (∑ k, if acts k = a then rews k else 0) / μ a := by
  set G : A → ℝ := fun a => (∑ t, if acts t = a then rews t else 0) / μ a with hG
  have hips : ∀ π' : A → ℝ, ips μ acts rews π' = (n : ℝ)⁻¹ * ∑ a, π' a * G a := fun π' => by
    simp only [ips, hG]
    rw [regroup acts univ (fun t => mem_univ _) (fun a => π' a / μ a) rews]
    congr 1
    exact sum_congr rfl fun a _ => by ring
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  -- `π` is a best response to `G` over the simplex, read along a numbering of the actions
  set e := Fintype.equivFin A with he
  have hbr : (fun j => π (e.symm j)) ∈
      MathlibExt.GameTheory.EvolutionaryDynamicsModel.bestResponses (fun j => G (e.symm j)) := by
    refine ⟨⟨fun j => hπ _, by rw [e.symm.sum_comp π, hπ1]⟩, fun y hy => ?_⟩
    have h := hmax (fun x => y (e x)) (fun x => hy.1 _) (by rw [e.sum_comp y, hy.2])
    rw [hips, hips] at h
    have h' := le_of_mul_le_mul_left h hn'
    simp only [dotProduct]
    rw [← e.sum_comp (fun j => y j * G (e.symm j)), ← e.sum_comp (fun j => π (e.symm j) *
      G (e.symm j))]
    simpa only [Equiv.symm_apply_apply] using h'
  have hbest : ∀ a', G a' ≤ G a := by
    intro a'
    have h := (MathlibExt.GameTheory.EvolutionaryDynamicsModel.mem_bestResponses_iff.1 hbr).2
      (e a) (by simpa only [Equiv.symm_apply_apply] using ha) (e a')
    simpa only [Equiv.symm_apply_apply] using h
  refine ⟨?_, hbest⟩
  by_contra hnot
  push Not at hnot
  -- the first log gives its action a positive estimate, which `a` would have to beat
  set i₀ : Fin n := ⟨0, hn⟩
  have hS : rews i₀ ≤ ∑ t, if acts t = acts i₀ then rews t else 0 := by
    have := single_le_sum (f := fun t => if acts t = acts i₀ then rews t else 0)
      (fun t _ => by split_ifs <;> linarith [hpos t]) (mem_univ i₀)
    simpa using this
  have hG0 : 0 < G (acts i₀) := div_pos (lt_of_lt_of_le (hpos i₀) hS) (hμ _)
  have hGa : G a = 0 := by
    simp only [hG]
    rw [sum_eq_zero fun t _ => by simp [hnot t], zero_div]
  linarith [hbest (acts i₀)]

/-- **For propensities $\mu > 0$ and a logged action $a_0$ of best empirical mean among the logged
actions, the self-normalized estimate of the rewards shifted by any $c$, for every $\pi \ge 0$ with
$\sum_i \pi(a_i)/\mu(a_i) > 0$, is at most the mean of $a_0$ plus $c$, with equality at the point
mass on $a_0$.** Let $\mu(a) > 0$ for every action $a$, let the logs have the actions $a_i$ and the
rewards $r_i$, let $a_0 = a_i$ for some log $i$, and let the empirical mean $m(a_0)$ of the rewards
logged for $a_0$ (their sum divided by their number) be at least the empirical mean $m(a)$ of every
logged action $a$. Then for every real $c$:

1. every function $\pi \ge 0$ on the actions with $\sum_i \pi(a_i) / \mu(a_i) > 0$ has
   self-normalized estimate at most $m(a_0) + c$ for the rewards $r_i + c$;
2. the point mass on $a_0$ has self-normalized estimate $m(a_0) + c$ for the rewards $r_i + c$.

Source: derived here, with its proof: this upper bound for finitely many logs and its attainment.
The estimate is that of A. Swaminathan and T. Joachims, *The self-normalized estimator for
counterfactual learning*, Advances in Neural Information Processing Systems 28 (2015). -/
theorem selfNormalized_best [DecidableEq A] {μ : A → ℝ} (hμ : ∀ a, 0 < μ a) {acts : Fin n → A}
    {rews : Fin n → ℝ} {a₀ : A} (h₀ : ∃ k, acts k = a₀)
    (hbest : ∀ a, (∃ k, acts k = a) → groupMean acts rews a ≤ groupMean acts rews a₀) (c : ℝ) :
    (∀ π : A → ℝ, (∀ a, 0 ≤ π a) → 0 < ∑ k, π (acts k) / μ (acts k) →
      selfNormalized μ acts (fun k => rews k + c) π ≤ groupMean acts rews a₀ + c) ∧
    selfNormalized μ acts (fun k => rews k + c) (fun a => if a = a₀ then 1 else 0) =
      groupMean acts rews a₀ + c := by
  set S : A → ℝ := fun a => ∑ t, if acts t = a then rews t else 0 with hS
  set N : A → ℝ := fun a => ∑ t, if acts t = a then (1 : ℝ) else 0 with hN
  set s := univ.image acts with hs
  have hmem : ∀ t, acts t ∈ s := fun t => mem_image_of_mem _ (mem_univ t)
  -- a logged action has a positive count, and its sum of rewards is its mean times its count
  have hNpos : ∀ a, (∃ t, acts t = a) → 0 < N a := by
    rintro a ⟨t, rfl⟩
    have := single_le_sum (f := fun j => if acts j = acts t then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ t)
    simp only [ite_true] at this
    simp only [hN]
    linarith
  have hSN : ∀ a, (∃ t, acts t = a) → S a = groupMean acts rews a * N a :=
    fun a ha => by rw [groupMean_eq, div_mul_cancel₀ _ (hNpos a ha).ne']
  have hlog : ∀ a ∈ s, ∃ t, acts t = a := fun a ha => by
    obtain ⟨t, -, hi⟩ := mem_image.1 ha
    exact ⟨t, hi⟩
  have hnum : ∀ π : A → ℝ, ∑ t, π (acts t) / μ (acts t) * rews t = ∑ a ∈ s, π a / μ a * S a :=
    fun π => regroup acts s hmem (fun a => π a / μ a) rews
  have hden : ∀ π : A → ℝ, ∑ t, π (acts t) / μ (acts t) = ∑ a ∈ s, π a / μ a * N a := fun π => by
    rw [← regroup acts s hmem (fun a => π a / μ a) (fun _ => 1)]
    simp
  refine ⟨fun π hπ hD => ?_, ?_⟩
  · rw [(shift μ acts rews π c).2 hD.ne']
    suffices h : selfNormalized μ acts rews π ≤ groupMean acts rews a₀ by
      linarith
    rw [selfNormalized, div_le_iff₀ hD, hnum, hden, mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [hSN a (hlog a ha)]
    have h1 : 0 ≤ π a / μ a * N a :=
      mul_nonneg (div_nonneg (hπ a) (hμ a).le) (hNpos a (hlog a ha)).le
    have h2 := hbest a (hlog a ha)
    nlinarith
  · set δ : A → ℝ := fun a => if a = a₀ then 1 else 0 with hδ
    have ha₀ : a₀ ∈ s := by
      obtain ⟨t, rfl⟩ := h₀
      exact hmem t
    have hsingle : ∀ f : A → ℝ, ∑ a ∈ s, δ a / μ a * f a = f a₀ / μ a₀ := fun f => by
      rw [sum_eq_single_of_mem a₀ ha₀ fun a _ hne => by simp [hδ, hne]]
      simp only [hδ, ite_true]
      ring
    have hDδ : 0 < ∑ t, δ (acts t) / μ (acts t) := by
      rw [hden, hsingle]
      exact div_pos (hNpos a₀ h₀) (hμ a₀)
    rw [(shift μ acts rews δ c).2 hDδ.ne', selfNormalized, hnum, hden, hsingle, hsingle,
      div_div_div_cancel_right₀ (hμ a₀).ne', groupMean_eq]

end Cslib.MachineLearning.Bandit.PropensityOverfitting
