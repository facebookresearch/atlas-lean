/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
public import CSLibExt.Algorithms.Lean.MDP.OptimalPolicySets
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Several rewards at once

A policy is often judged by several rewards at once: accuracy, length, safety. Which vectors of
values can a stationary policy reach? Is every good compromise the optimum of a weighted sum of the
rewards, and are deterministic stationary policies enough?

**Setting.** $M$ is a Markov decision process with finite sets of states $S$ and actions
$A \ne \emptyset$, transition probabilities that are nonnegative and add up to $1$, and a discount
$0 \le \gamma < 1$; $\mu : S \to [0, \infty)$ are start weights, which need not add up to $1$, and
$r_i : S \times A \to \mathbb{R}$, $i \in \kappa$, are rewards indexed by a finite set $\kappa$. For
a stationary randomized policy $\pi$, $J(\pi) \in \mathbb{R}^\kappa$ is the vector with
$J_i(\pi) = \sum_s \mu(s) V^\pi_i(s)$, where $V^\pi_i$ is the discounted value of $\pi$ for $r_i$.

* `withReward`, `valueVector`: the process with another reward, and the vector $J(\pi)$.
* `valueVectors_eq_convexHull`: the vectors $J(\pi)$ of the stationary randomized policies are
  exactly the averages of the vectors $J(d)$ of the deterministic stationary policies $d : S \to A$.
* `exists_weights_of_undominated`: if no stationary randomized policy is strictly better than $\pi$
  in every reward, then $\pi$ maximizes $\sum_i w_i J_i$ over the stationary randomized policies for
  some weights $w_i \ge 0$ with $\sum_i w_i = 1$.
* `oneState`, `twoRewards`, `threeRewards`, `isRowStochastic_uniform_two`, `isRowStochastic_halves`:
  the process with one state and the examples. Both examples have start weight $1$. The mixture in
  the second example plays the first two actions with probability $1/2$ each.
* `deterministic_not_enough`: with the reward vectors $(1, 0)$ and $(0, 1)$, every deterministic
  stationary policy has $\min(J_1, J_2) = 0$ and the uniform policy has
  $J_1 = J_2 = 1/(2(1 - \gamma))$.
* `undominated_without_weights`: with the reward vectors $(1, 0)$, $(0, 1)$ and $(2/5, 2/5)$, the
  deterministic stationary policy that plays the third action is strictly beaten in both rewards by
  no deterministic stationary policy, but it maximizes $w_1 J_1 + w_2 J_2$ among the deterministic
  stationary policies for no weights $w \ge 0$ with $w_1 + w_2 = 1$; the mixture of the first two
  actions is strictly better in both rewards.

**Reading.** Every vector of values of a stationary randomized policy is an average of those of the
deterministic stationary policies, and every stationary randomized policy that no stationary
randomized policy beats strictly in every reward maximizes $\sum_i w_i J_i$ for some weights $w_i
\ge 0$ with $\sum_i w_i = 1$. For some goals that are not weighted sums, such as the smallest of the
values, the deterministic stationary policies are not enough, and among the deterministic stationary
policies alone an undominated one need not be optimal for any weights. Not claimed:
history-dependent policies, and the converse of `exists_weights_of_undominated`.

## References

* E. Altman, *Constrained Markov Decision Processes*, Chapman and Hall/CRC, 1999.
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SeveralRewards

open Finset

variable {S A κ : Type*} [Fintype S] [Fintype A]

/-- **A process with another reward.** For a Markov decision process $M$ with states $S$ and actions
$A$ and a reward $g : S \to A \to \mathbb{R}$, the process with the transition probabilities of $M$
and the reward $g$; another name for `OptimalPolicySets.withReward`.

Source: introduced here as notation. -/
abbrev withReward (M : MDP S A ℝ) (g : S → A → ℝ) : MDP S A ℝ := OptimalPolicySets.withReward M g

/-- **Vector of the values of a stationary policy for several rewards.** Let $M$ be a Markov
decision process with finite sets of states $S$ and actions $A$ whose transition probabilities
$P(s' \mid s, a)$ are nonnegative and add up to $1$, let $0 \le \gamma < 1$, let
$\mu : S \to \mathbb{R}$ be start weights, let $\kappa$ index rewards
$r_i : S \times A \to \mathbb{R}$ and let $\pi$ be a stationary randomized policy. The vector
$J(\pi) \in \mathbb{R}^\kappa$ has the coordinates $J_i(\pi) = \sum_s \mu(s) V^\pi_i(s)$, where
$V^\pi_i$ is the discounted value of $\pi$ for the reward $r_i$; the reward of $M$ itself is not
used.

Source: the vector of discounted values of a policy for several rewards, as studied in E. Altman,
*Constrained Markov Decision Processes*, Chapman and Hall/CRC, 1999; written here with start weights
$\mu$ that need not add up to $1$. -/
noncomputable def valueVector (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : S → ℝ) (r : κ → S → A → ℝ) (π : S → A → ℝ) (hπ : IsRowStochastic π) :
    κ → ℝ :=
  fun i => ∑ s, μ s * stochPolicyValue (withReward M (r i)) γ hM hγ0 hγ1 π hπ s

variable {M : MDP S A ℝ} {γ : ℝ}

section Helpers

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The value vector through the occupancy measure, by `sum_mul_stochPolicyValue`.
private theorem valueVector_eq [DecidableEq S] (μ : S → ℝ) (r : κ → S → A → ℝ) {π : S → A → ℝ}
    (hπ : IsRowStochastic π) (i : κ) :
    valueVector M γ hM hγ0 hγ1 μ r π hπ i =
      ∑ p : S × A, occupancy M γ hM hγ0 hγ1 π hπ μ p / (1 - γ) * r i p.1 p.2 := by
  unfold valueVector
  rw [sum_mul_stochPolicyValue (M := withReward M (r i)) hM hγ0 hγ1 hπ μ, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change (1 - γ)⁻¹ * (occupancy M γ hM hγ0 hγ1 π hπ μ p * r i p.1 p.2) = _
  ring

-- A weighted sum of the values is the value of the weighted reward.
private theorem sum_mul_valueVector [Fintype κ] (μ : S → ℝ) (r : κ → S → A → ℝ) {π : S → A → ℝ}
    (hπ : IsRowStochastic π) (w : κ → ℝ) :
    ∑ i, w i * valueVector M γ hM hγ0 hγ1 μ r π hπ i =
      valueVector M γ hM hγ0 hγ1 μ (fun _ : Unit => fun s a => ∑ i, w i * r i s a) π hπ () := by
  classical
  rw [valueVector_eq, sum_congr rfl fun i _ => by rw [valueVector_eq]]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun i _ => by ring

-- Every nonnegative solution of the flow equations with nonnegative weights is the rescaled
-- occupancy of a stationary policy; rows of mass `0` get a fixed action. This is the
-- correspondence of `DiscountedLP.occupancyEquiv` for weights that may vanish, through
-- `DiscountedLP.occupancy_div_eq_of_factor`.
private theorem exists_policy_of_dualFeasible [DecidableEq S] [Nonempty A] {μ : S → ℝ}
    {d : S × A → ℝ} (hd : DiscountedLP.DualFeasible M γ μ d) :
    ∃ (π : S → A → ℝ) (hπ : IsRowStochastic π),
      ∀ p, occupancy M γ hM hγ0 hγ1 π hπ μ p / (1 - γ) = d p := by
  classical
  set x : S → ℝ := fun s => ∑ a, d (s, a) with hxdef
  set a₀ := Classical.arbitrary A
  set π : S → A → ℝ := fun s a => if x s = 0 then (if a = a₀ then 1 else 0) else d (s, a) / x s
    with hπdef
  have hx0 : ∀ s, 0 ≤ x s := fun s => sum_nonneg fun a _ => hd.1 _
  have hπ : IsRowStochastic π := by
    refine ⟨fun s a => ?_, fun s => ?_⟩
    · simp only [hπdef]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact div_nonneg (hd.1 _) (hx0 s)
    · simp only [hπdef]
      split_ifs with h
      · simp
      · rw [← sum_div]; exact div_self h
  refine ⟨π, hπ, fun p => DiscountedLP.occupancy_div_eq_of_factor hM hγ0 hγ1 hπ hd x
    (fun s a => ?_) p⟩
  simp only [hπdef]
  by_cases h : x s = 0
  · have hle : d (s, a) ≤ x s :=
      single_le_sum (f := fun b => d (s, b)) (fun b _ => hd.1 (s, b)) (mem_univ a)
    rw [ite_eq_left h, h, zero_mul]
    exact le_antisymm (h ▸ hle) (hd.1 _)
  · rw [ite_eq_right h]
    exact (mul_div_cancel₀ _ h).symm

-- A convex combination of solutions of the flow equations solves them.
private theorem dualFeasible_combo {μ : S → ℝ} {d₁ d₂ : S × A → ℝ}
    (h₁ : DiscountedLP.DualFeasible M γ μ d₁) (h₂ : DiscountedLP.DualFeasible M γ μ d₂) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    DiscountedLP.DualFeasible M γ μ (fun p => a * d₁ p + b * d₂ p) := by
  refine ⟨fun p => add_nonneg (mul_nonneg ha (h₁.1 p)) (mul_nonneg hb (h₂.1 p)), fun t => ?_⟩
  have e1 : ∑ x, (a * d₁ (t, x) + b * d₂ (t, x)) = a * ∑ x, d₁ (t, x) + b * ∑ x, d₂ (t, x) := by
    rw [sum_add_distrib, mul_sum, mul_sum]
  have e2 : ∑ p, M.prob p.1 p.2 t * (a * d₁ p + b * d₂ p) =
      a * ∑ p, M.prob p.1 p.2 t * d₁ p + b * ∑ p, M.prob p.1 p.2 t * d₂ p := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [e1, e2]
  linear_combination a * h₁.2 t + b * h₂.2 t + μ t * hab

end Helpers

/-- **For a finite discounted decision process, rewards indexed by a finite set and start weights
$\mu \ge 0$, the vectors of values of the stationary randomized policies are exactly the averages of
the vectors of values of the deterministic stationary policies: they form the convex hull of these
finitely many vectors.** Let $M$ be a Markov decision process with finite sets of states $S$ and
actions $A \ne \emptyset$ whose transition probabilities are nonnegative and add up to $1$, let
$0 \le \gamma < 1$, let $\mu : S \to [0, \infty)$ be start weights, which need not add up to $1$,
and let $r_i : S \times A \to \mathbb{R}$, $i \in \kappa$, be rewards indexed by a finite set
$\kappa$. For a stationary randomized policy $\pi$ let $J(\pi) \in \mathbb{R}^\kappa$ be the vector
with $J_i(\pi) = \sum_s \mu(s) V^\pi_i(s)$, $V^\pi_i$ the discounted value of $\pi$ for $r_i$. Then
$$\{J(\pi) : \pi \text{ stationary randomized}\} =
\operatorname{conv} \{J(d) : d : S \to A \text{ deterministic stationary}\}.$$

Source: for start weights that form a probability vector, in substance E. Altman, *Constrained
Markov Decision Processes*, Chapman and Hall/CRC, 1999, where the set of the occupation measures of
the stationary policies is a polytope whose extreme points are those of deterministic stationary
policies. For strictly positive start probabilities, see also M. L. Puterman, *Markov Decision
Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994, Section 6.9, where every feasible
solution of the dual linear program is the occupation measure of a stationary randomized policy and
its basic feasible solutions are those of deterministic stationary policies. The vectors of values
are linear images of the occupation measures. The proof here uses separation and allows arbitrary
nonnegative start weights without normalization, including the all-zero vector. -/
theorem valueVectors_eq_convexHull [Finite κ] [DecidableEq A] [Nonempty A]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (r : κ → S → A → ℝ) :
    {x | ∃ (π : S → A → ℝ) (hπ : IsRowStochastic π), valueVector M γ hM hγ0 hγ1 μ r π hπ = x} =
      convexHull ℝ {x | ∃ d : S → A,
        valueVector M γ hM hγ0 hγ1 μ r (detPolicy d) (isRowStochastic_detPolicy d) = x} := by
  classical
  have := Fintype.ofFinite κ
  apply Set.Subset.antisymm
  · -- a value vector outside the hull would beat every deterministic policy for some weights
    rintro _ ⟨π, hπ, rfl⟩
    by_contra hnot
    set K := {x | ∃ d : S → A,
      valueVector M γ hM hγ0 hγ1 μ r (detPolicy d) (isRowStochastic_detPolicy d) = x} with hK
    have hKfin : K.Finite := by
      have : K = Set.range fun d : S → A =>
          valueVector M γ hM hγ0 hγ1 μ r (detPolicy d) (isRowStochastic_detPolicy d) := by
        ext x; simp [hK]
      rw [this]; exact Set.finite_range _
    obtain ⟨f, u, hfx, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K)
      (hKfin.isCompact_convexHull ℝ).isClosed hnot
    set w : κ → ℝ := fun i => -f (fun j => if i = j then 1 else 0) with hw
    have hf : ∀ v, f v = -∑ i, w i * v i := by
      intro v
      have := LinearMap.pi_apply_eq_sum_univ (f : (κ → ℝ) →ₗ[ℝ] ℝ) v
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
      rw [this, hw, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    set g : S → A → ℝ := fun s a => ∑ i, w i * r i s a with hg
    set Mg := withReward M g
    set dstar := greedy Mg γ (optimalValue Mg γ hM hγ0 hγ1)
    have hle : ∑ i, w i * valueVector M γ hM hγ0 hγ1 μ r π hπ i ≤
        ∑ i, w i * valueVector M γ hM hγ0 hγ1 μ r (detPolicy dstar)
          (isRowStochastic_detPolicy dstar) i := by
      rw [sum_mul_valueVector, sum_mul_valueVector, valueVector_eq]
      have hwd := DiscountedLP.weak_duality (M := Mg)
        (DiscountedLP.isLeast_primalFeasible (M := Mg) hM hγ0 hγ1).1
        (DiscountedLP.dualFeasible_occupancy_div (M := Mg) hM hγ0 hγ1 hπ hμ)
      change _ ≤ ∑ s, μ s * stochPolicyValue Mg γ hM hγ0 hγ1 (detPolicy dstar) _ s
      rw [stochPolicyValue_detPolicy (M := Mg) hM hγ0 hγ1 dstar,
        policyValue_greedy (M := Mg) hM hγ0 hγ1]
      exact hwd
    have h1 := hfK _ (subset_convexHull ℝ K ⟨dstar, rfl⟩)
    rw [hf] at hfx h1
    linarith
  · -- the value vectors form a convex set that contains those of the deterministic policies
    refine convexHull_min ?_ ?_
    · rintro _ ⟨d, rfl⟩
      exact ⟨_, _, rfl⟩
    · rintro _ ⟨π₁, hπ₁, rfl⟩ _ ⟨π₂, hπ₂, rfl⟩ a b ha hb hab
      have hD := dualFeasible_combo (DiscountedLP.dualFeasible_occupancy_div hM hγ0 hγ1 hπ₁ hμ)
        (DiscountedLP.dualFeasible_occupancy_div hM hγ0 hγ1 hπ₂ hμ) ha hb hab
      obtain ⟨π, hπ, hocc⟩ := exists_policy_of_dualFeasible hM hγ0 hγ1 hD
      refine ⟨π, hπ, funext fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [valueVector_eq, valueVector_eq, valueVector_eq]
      simp only [hocc, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring

/-- **For a finite discounted decision process, finitely many rewards and start weights $\mu \ge 0$,
a stationary randomized policy that is undominated, that is, no stationary randomized policy is
strictly better in every reward, maximizes over the stationary randomized policies a weighted sum of
the values, with weights $w \ge 0$ that add up to $1$.** Let $M$ be a Markov decision process with
finite sets of states $S$ and actions $A \ne \emptyset$ whose transition probabilities are
nonnegative and add up to $1$, let $0 \le \gamma < 1$, let $\mu : S \to [0, \infty)$ be start
weights, which need not add up to $1$, and let $r_i : S \times A \to \mathbb{R}$, $i \in \kappa$, be
rewards indexed by a finite set $\kappa$. For a stationary randomized policy $\pi$ let $J(\pi) \in
\mathbb{R}^\kappa$ be the vector with $J_i(\pi) = \sum_s \mu(s) V^\pi_i(s)$, $V^\pi_i$ the
discounted value of $\pi$ for $r_i$. Let $\pi$ be a stationary randomized policy such that no
stationary randomized policy $\pi'$ has $J_i(\pi') > J_i(\pi)$ for every $i \in \kappa$. Then there
are weights $w_i \ge 0$ with $\sum_i w_i = 1$ such that $$\sum_i w_i J_i(\pi') \le \sum_i w_i
J_i(\pi)$$ for every stationary randomized policy $\pi'$. Some weights may be $0$. If $\kappa$ is
empty, the condition "$J_i(\pi') > J_i(\pi)$ for every $i$" holds for every $\pi'$, so the
hypothesis fails and the statement says nothing.

Source: the scalarization argument for convex vector optimization problems in S. Boyd and L.
Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004. The proof here applies it to
the convex set of value vectors of stationary randomized policies, separating that set from the open
set of strict improvements in every reward and normalizing the weights to sum to $1$. -/
theorem exists_weights_of_undominated [Fintype κ] [Nonempty A]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (r : κ → S → A → ℝ) {π : S → A → ℝ} (hπ : IsRowStochastic π)
    (hund : ¬ ∃ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
      ∀ i, valueVector M γ hM hγ0 hγ1 μ r π hπ i < valueVector M γ hM hγ0 hγ1 μ r π' hπ' i) :
    ∃ w : κ → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
        ∑ i, w i * valueVector M γ hM hγ0 hγ1 μ r π' hπ' i ≤
          ∑ i, w i * valueVector M γ hM hγ0 hγ1 μ r π hπ i := by
  classical
  set y₀ := valueVector M γ hM hγ0 hγ1 μ r π hπ with hy₀
  set C := {x | ∃ (π' : S → A → ℝ) (hπ' : IsRowStochastic π'),
    valueVector M γ hM hγ0 hγ1 μ r π' hπ' = x} with hCdef
  have hC : Convex ℝ C := by
    rw [hCdef, valueVectors_eq_convexHull hM hγ0 hγ1 hμ r]
    exact convex_convexHull ℝ _
  set U : Set (κ → ℝ) := Set.pi Set.univ fun i => Set.Ioi (y₀ i) with hU
  have hUo : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioi
  have hUc : Convex ℝ U := convex_pi fun i _ => convex_Ioi _
  have hdisj : Disjoint U C := by
    rw [Set.disjoint_left]
    rintro y hy ⟨π', hπ', rfl⟩
    exact hund ⟨π', hπ', fun i => hy i (Set.mem_univ i)⟩
  obtain ⟨f, u, hfU, hfC⟩ := geometric_hahn_banach_open hUc hUo hC hdisj
  set e : κ → ℝ := fun i => -f (fun j => if i = j then 1 else 0) with he
  have hf : ∀ v, f v = -∑ i, e i * v i := by
    intro v
    have := LinearMap.pi_apply_eq_sum_univ (f : (κ → ℝ) →ₗ[ℝ] ℝ) v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this, he, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hy₀C : y₀ ∈ C := ⟨π, hπ, rfl⟩
  -- every direction that increases all coordinates increases `∑ e i * y i`
  have hpos : ∀ v : κ → ℝ, (∀ i, 0 < v i) → 0 < ∑ i, e i * v i := by
    intro v hv
    have h1 := hfU (y₀ + v) fun i _ => by simp [hv i]
    have h2 := hfC y₀ hy₀C
    rw [hf] at h1 h2
    simp only [Pi.add_apply, mul_add, sum_add_distrib] at h1
    linarith
  have hsum : 0 < ∑ i, e i := by simpa using hpos (fun _ => 1) fun _ => one_pos
  have he0 : ∀ i, 0 ≤ e i := by
    intro i
    by_contra hneg
    push Not at hneg
    set T := |∑ j, e j|
    set ε := -e i / (2 * (T + 1))
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have h := hpos (fun j => (if i = j then 1 else 0) + ε) fun j => by
      split_ifs <;> linarith
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      ite_true, ← sum_mul] at h
    have hT : (∑ j, e j) * ε ≤ T * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε.le
    have hTε : T * ε ≤ -e i / 2 := by
      simp only [ε]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg (∑ j, e j)]
    linarith
  refine ⟨fun i => e i / ∑ j, e j, fun i => div_nonneg (he0 i) hsum.le, ?_, fun π' hπ' => ?_⟩
  · rw [← sum_div, div_self hsum.ne']
  · simp only [div_mul_eq_mul_div, ← sum_div]
    apply div_le_div_of_nonneg_right _ hsum.le
    apply le_of_forall_pos_lt_add
    intro δ hδ
    have h1 := hfU (y₀ + fun _ => δ / ∑ j, e j) fun i _ => by
      simp [div_pos hδ hsum]
    have h2 := hfC _ ⟨π', hπ', rfl⟩
    rw [hf] at h1 h2
    simp only [Pi.add_apply, mul_add, sum_add_distrib, ← sum_mul] at h1
    rw [mul_div_cancel₀ _ hsum.ne'] at h1
    linarith

/-- **A process with one state.** The Markov decision process with one state and the actions $A$,
whose only transition stays in the state; its reward is $0$ and is not used.

Source: introduced here as notation for the examples. -/
def oneState (A : Type*) : MDP Unit A ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

/-- **The process with one state is a Markov decision process.** Its transition probabilities are
nonnegative and add up to $1$.

Source: derived here. -/
theorem oneState_stochastic (A : Type*) : (oneState A).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- **Two rewards on two actions.** On one state with the actions $0$ and $1$, the reward $i$ pays
$1$ for the action $i$ and $0$ for the other action: the actions have the reward vectors $(1, 0)$
and $(0, 1)$.

Source: introduced here as notation for the examples. -/
def twoRewards : Fin 2 → Unit → Fin 2 → ℝ := fun i _ a => if a = i then 1 else 0

/-- **Two rewards on three actions.** On one state with the actions $0$, $1$ and $2$, the actions
have the reward vectors $(1, 0)$, $(0, 1)$ and $(2/5, 2/5)$.

Source: introduced here as notation for the examples. -/
noncomputable def threeRewards : Fin 2 → Unit → Fin 3 → ℝ :=
  fun i _ a => if a = 2 then 2 / 5 else if (a : ℕ) = i then 1 else 0

/-- **Values in the process with one state.** In the process with one state and finitely many
actions, for $0 \le \gamma < 1$, start weight $1$, rewards $r_i$ and a stationary randomized policy
$\pi$, the value of $\pi$ for $r_i$ is $\sum_a \pi(a) r_i(a) / (1 - \gamma)$.

Source: discounted policy evaluation by the Bellman equation: M. L. Puterman, *Markov Decision
Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994. Here the expected one-step reward
is constant because there is only one state. -/
theorem valueVector_oneState {A : Type*} [Fintype A] (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (r : κ → Unit → A → ℝ) {π : Unit → A → ℝ} (hπ : IsRowStochastic π) (i : κ) :
    valueVector (oneState A) γ (oneState_stochastic A) hγ0 hγ1 (fun _ => 1) r π hπ i =
      (∑ a, π () a * r i () a) / (1 - γ) := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  set c := (∑ a, π () a * r i () a) / (1 - γ) with hc
  have hV : stochPolicyValue (withReward (oneState A) (r i)) γ (oneState_stochastic A) hγ0 hγ1
      π hπ = fun _ => c := by
    refine (eq_stochPolicyValue (M := withReward (oneState A) (r i)) (oneState_stochastic A)
      hγ0 hγ1 hπ fun s => ?_).symm
    have hq : ∀ a, qValue (withReward (oneState A) (r i)) γ (fun _ => c) s a = r i () a + γ * c :=
      fun a => by simp [qValue, OptimalPolicySets.withReward, oneState]
    simp only [hq, mul_add, sum_add_distrib, ← sum_mul, hπ.2 s, one_mul]
    rw [hc]
    field_simp
    ring
  simp [valueVector, hV]

/-- **The uniform policy on two actions.** The stationary policy on one state that plays each of two
actions with probability $1/2$ is a policy: its probabilities are nonnegative and add up to $1$.

Source: derived here. -/
theorem isRowStochastic_uniform_two :
    IsRowStochastic (fun (_ : Unit) (_ : Fin 2) => (1 / 2 : ℝ)) :=
  ⟨fun _ _ => by norm_num, fun _ => by simp⟩

/-- **On one state with two actions whose reward vectors are $(1, 0)$ and $(0, 1)$, every
deterministic stationary policy has $\min(J_1, J_2) = 0$, while the uniform stationary policy has
$J_1 = J_2 = 1/(2(1 - \gamma))$, for $0 \le \gamma < 1$ and start weight $1$.** So for the goal
$\min(J_1, J_2)$ the uniform stationary policy does better than every deterministic stationary
policy.

Source: derived here, with its proof. -/
theorem deterministic_not_enough (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∀ d : Unit → Fin 2,
      min (valueVector (oneState (Fin 2)) γ (oneState_stochastic _) hγ0 hγ1 (fun _ => 1)
          twoRewards (detPolicy d) (isRowStochastic_detPolicy d) 0)
        (valueVector (oneState (Fin 2)) γ (oneState_stochastic _) hγ0 hγ1 (fun _ => 1)
          twoRewards (detPolicy d) (isRowStochastic_detPolicy d) 1) = 0) ∧
    valueVector (oneState (Fin 2)) γ (oneState_stochastic _) hγ0 hγ1 (fun _ => 1) twoRewards
        (fun _ _ => 1 / 2) isRowStochastic_uniform_two = fun _ => 1 / (2 * (1 - γ)) := by
  have hpos : 0 < 1 - γ := by linarith
  refine ⟨fun d => ?_, funext fun i => ?_⟩
  · rw [valueVector_oneState, valueVector_oneState]
    simp only [detPolicy, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    generalize d () = k
    fin_cases k <;> simp [twoRewards, hpos.le]
  · rw [valueVector_oneState]
    fin_cases i <;> simp [twoRewards] <;> field_simp

/-- **A mixture of the first two of three actions.** The stationary policy on one state with the
actions $0$, $1$ and $2$ that plays each of the actions $0$ and $1$ with probability $1/2$ and never
plays action $2$ is a policy.

Source: derived here. -/
theorem isRowStochastic_halves : IsRowStochastic
    (fun (_ : Unit) (a : Fin 3) => if a = 2 then (0 : ℝ) else 1 / 2) := by
  refine ⟨fun _ a => by dsimp only; split_ifs <;> norm_num, fun _ => ?_⟩
  simp [Fin.sum_univ_three]
  norm_num

/-- **On one state with three actions whose reward vectors are $(1, 0)$, $(0, 1)$ and $(2/5, 2/5)$,
the deterministic stationary policy that plays the third action, with values $(2/5, 2/5)/(1 -
\gamma)$, is strictly beaten in both rewards by no deterministic stationary policy, maximizes the
weighted value among the deterministic stationary policies for no nonnegative weights summing to
$1$, and is strictly beaten in both rewards by the stationary policy that plays the first two
actions with probability $1/2$ each, with values $(1/2, 1/2)/(1 - \gamma)$; here $0 \le \gamma < 1$
and the start weight is $1$.** Precisely, with $x = (2/5, 2/5)/(1 - \gamma)$:

1. no deterministic stationary policy $d$ has $J_1(d) > x_1$ and $J_2(d) > x_2$;
2. for all weights $w_1, w_2 \ge 0$ with $w_1 + w_2 = 1$ some deterministic stationary policy $d$
   has $w_1 J_1(d) + w_2 J_2(d) > w_1 x_1 + w_2 x_2$;
3. the mixture of the first two actions has $J_i > x_i$ for $i = 1, 2$.

So the statement on weights for undominated policies fails when only the deterministic stationary
policies are compared.

Source: derived here, with its proof. -/
theorem undominated_without_weights (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let J := fun (π : Unit → Fin 3 → ℝ) (hπ : IsRowStochastic π) =>
      valueVector (oneState (Fin 3)) γ (oneState_stochastic _) hγ0 hγ1 (fun _ => 1)
        threeRewards π hπ
    let x := J (detPolicy fun _ => 2) (isRowStochastic_detPolicy _)
    (¬ ∃ d : Unit → Fin 3, ∀ i, x i < J (detPolicy d) (isRowStochastic_detPolicy d) i) ∧
    (∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∃ d : Unit → Fin 3,
      ∑ i, w i * x i < ∑ i, w i * J (detPolicy d) (isRowStochastic_detPolicy d) i) ∧
    ∀ i, x i < J _ isRowStochastic_halves i := by
  intro J x
  have hpos : 0 < 1 - γ := by linarith
  have hJdet : ∀ (d : Unit → Fin 3) i, J (detPolicy d) (isRowStochastic_detPolicy d) i =
      threeRewards i () (d ()) / (1 - γ) := by
    intro d i
    simp only [J]
    rw [valueVector_oneState]
    simp [detPolicy]
  have hx : ∀ i, x i = (2 / 5) / (1 - γ) := fun i => by
    simp only [x]; rw [hJdet]; simp [threeRewards]
  have hhalf : ∀ i, J _ isRowStochastic_halves i = (1 / 2) / (1 - γ) := by
    intro i
    simp only [J]
    rw [valueVector_oneState]
    fin_cases i <;> simp [threeRewards, Fin.sum_univ_three]
  refine ⟨?_, fun w hw0 hw1 => ?_, fun i => ?_⟩
  · rintro ⟨d, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    rw [hx, hJdet, div_lt_div_iff_of_pos_right hpos] at h0 h1
    generalize d () = k at h0 h1
    revert h0 h1
    fin_cases k <;> norm_num [threeRewards]
  · rw [Fin.sum_univ_two] at hw1
    have hw0' := hw0 0
    have hw1' := hw0 1
    by_cases h : w 1 ≤ w 0
    · refine ⟨fun _ => 0, ?_⟩
      simp only [Fin.sum_univ_two, hx, hJdet, threeRewards]
      norm_num
      rw [← add_mul, hw1, one_mul, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hpos)
    · refine ⟨fun _ => 1, ?_⟩
      simp only [Fin.sum_univ_two, hx, hJdet, threeRewards]
      norm_num
      rw [← add_mul, hw1, one_mul, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hpos)
  · rw [hx, hhalf]
    exact div_lt_div_of_pos_right (by norm_num) hpos

end Cslib.Algorithms.Lean.MarkovDecision.SeveralRewards
