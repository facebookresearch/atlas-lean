/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Concave utilities of the occupancy measure and mean-field equilibria

For a finite discounted Markov decision process with nonnegative initial weights, maximizing a
concave function `F` of the discounted state-action occupancy measure over stationary stochastic
policies is the same as finding a mean-field equilibrium for the reward given by the gradient of
`F`: a policy that is optimal for the reward that its own occupancy produces. Under strict
concavity, all equilibria at whose occupancies the reward field gives a gradient of `F` have the
same occupancy. When there is at least one action, a continuous `F` has a maximizer, and an
equilibrium exists as soon as the reward field gives a gradient of `F` at every occupancy. For a
concave `F`, the equivalence and, under strict concavity, the uniqueness are Theorem 1 of the work
of Geist et al. listed below and the paragraph after it (not read; unverified).

## Main definitions

* `IsRewardFieldEquilibrium`: a policy that is optimal from the initial weights for the reward
  produced, through a reward field, by its own occupancy.

## Main results

* `concaveUtility_isRewardFieldEquilibrium`: the first-order condition in both directions,
  uniqueness of the equilibrium occupancy, and existence.
* `convex_occupancySet`: for nonnegative initial weights, the occupancies of the stationary
  stochastic policies form a convex set.
* `isRewardFieldEquilibrium_iff`: an equilibrium maximizes the occupancy-weighted reward that its
  own occupancy produces, among the stationary stochastic policies.

## Implementation notes

The occupancies are those of `MarkovDecision.occupancy`. Their convexity and compactness come from
the description of the occupancies as the nonnegative solutions of the discounted flow equations
(`DiscountedLP.dualFeasible_occupancy_div` and `DiscountedLP.occupancy_div_eq_of_factor`), here for
nonnegative initial weights, some of which may vanish. A gradient of `F` relative to the set of
occupancies is a derivative within that set, which is not unique.

## References

* E. Altman, *Constrained Markov Decision Processes*, Chapman and Hall/CRC, 1999, Theorem 3.2.
* D. P. Bertsekas, *Nonlinear Programming*, 2nd ed., Athena Scientific, 1999.
* M. Geist, J. Pérolat, M. Laurière, R. Elie, S. Perrin, O. Bachem, R. Munos and O. Pietquin,
  *Concave Utility Reinforcement Learning: the Mean-Field Game Viewpoint*, International
  Conference on Autonomous Agents and Multiagent Systems, 2022, Section 2.2, and Theorem 1 in
  Section 3 with the paragraph after it.
* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, Wiley, 1994.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ConcaveUtility

open Finset Set DiscountedLP

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- At a local maximum over a convex set, the derivative within the set is nonpositive towards it.
private theorem fderiv_nonpos_of_isLocalMaxOn {D : Set E} (hD : Convex ℝ D)
    {F : E → ℝ} {L : E →L[ℝ] ℝ} {d d' : E} (hd : d ∈ D)
    (hd' : d' ∈ D) (hF : HasFDerivWithinAt F L D d) (hmax : IsLocalMaxOn F D d) :
    L (d' - d) ≤ 0 :=
  hmax.hasFDerivWithinAt_nonpos hF
    (sub_mem_posTangentConeAt_of_segment_subset (hD.segment_subset hd hd'))

-- A concave function lies below its tangent plane.
private theorem le_add_fderiv {D : Set E} {F : E → ℝ}
    {L : E →L[ℝ] ℝ} {d d' : E} (hF : ConcaveOn ℝ D F) (hd : d ∈ D)
    (hd' : d' ∈ D) (hL : HasFDerivWithinAt F L D d) : F d' ≤ F d + L (d' - d) := by
  set c := F d' - F d
  have hseg : HasDerivWithinAt (fun t : ℝ => d + t • (d' - d)) (d' - d) (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (d' - d)).const_add d).hasDerivWithinAt
  have hL0 : HasFDerivWithinAt F L D (d + (0 : ℝ) • (d' - d)) := by simpa using hL
  have hg : HasDerivWithinAt (fun t : ℝ => F (d + t • (d' - d)) - t * c) (L (d' - d) - c)
      (Icc 0 1) 0 := by
    have h1 := hL0.comp_hasDerivWithinAt (0 : ℝ) hseg fun t ht => hF.1.add_smul_sub_mem hd hd' ht
    exact (h1.sub ((hasDerivAt_id (0 : ℝ)).mul_const c).hasDerivWithinAt).congr_deriv (by simp)
  have hmin : IsLocalMinOn (fun t : ℝ => F (d + t • (d' - d)) - t * c) (Icc 0 1) 0 := by
    refine IsMinOn.isLocalMinOn fun t ht => ?_
    have hconc := hF.2 hd hd' (sub_nonneg.2 ht.2) ht.1 (by ring)
    have heq : (1 - t) • d + t • d' = d + t • (d' - d) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [heq, smul_eq_mul, smul_eq_mul] at hconc
    simp only [Set.mem_ofPred_eq, zero_smul, add_zero, zero_mul, sub_zero]
    nlinarith
  have h1 : (1 : ℝ) ∈ posTangentConeAt (Icc 0 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one])
  have h := hmin.hasFDerivWithinAt_nonneg hg.hasFDerivWithinAt h1
  norm_num at h
  rw [map_sub]
  linarith

end Generic

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {w : S → ℝ}

/-- **Set of the discounted occupancies of a Markov decision process.** Let $S$ and $A$ be finite
sets of states and actions, $P$ the transition probabilities of a Markov decision process on them,
$0 \le \gamma < 1$ and $w : S \to \mathbb{R}$ weights of the initial states. It is the set of the
discounted occupancies $d_\pi(s, a)$ from the weights $w$ of all the stationary stochastic policies
$\pi$.

Source: introduced here as notation. -/
def occupancySet (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (w : S → ℝ) : Set (S × A → ℝ) :=
  {d | ∃ π, ∃ hπ : IsRowStochastic π, occupancy M γ hM hγ0 hγ1 π hπ w = d}

/-- **Markov decision process with another reward.** For a Markov decision process and a real
function $g$ of state-action pairs, this is the process with the same transition probabilities and
the reward $g(s, a)$.

Source: introduced here as notation. -/
abbrev withReward (M : MDP S A ℝ) (g : S × A → ℝ) : MDP S A ℝ :=
  { M with reward := fun s a => g (s, a) }

/-- **Gradient relative to a set.** Let $S$ and $A$ be finite sets, $F$ a real function on
$\mathbb{R}^{S \times A}$, $D \subseteq \mathbb{R}^{S \times A}$ and $d, g \in \mathbb{R}^{S \times
A}$. The vector $g$ is a gradient of $F$ at $d$ relative to $D$ if the linear map $v \mapsto
\sum_{s, a} g(s, a) v(s, a)$ is a derivative of $F$ at $d$ within $D$: $F(d') - F(d) - \sum_{s, a}
g(s, a) (d'(s, a) - d(s, a))$ is $o(\|d' - d\|)$ as $d' \to d$ in $D$. Such a $g$ need not be
unique.

Source: introduced here. -/
def IsGradientWithin (F : (S × A → ℝ) → ℝ) (D : Set (S × A → ℝ)) (d g : S × A → ℝ) : Prop :=
  ∃ L : (S × A → ℝ) →L[ℝ] ℝ, HasFDerivWithinAt F L D d ∧ ∀ v, L v = ∑ p, g p * v p

/-- **Mean-field equilibrium for a reward field.** Let $S$ and $A$ be finite sets of states and
actions, $P(s, a, s')$ the transition probabilities of a Markov decision process on them,
$0 \le \gamma < 1$ a discount factor and $w$ real weights on the states. A stationary stochastic
policy $\pi$ chooses action $a$ in state $s$ with probability $\pi(a \mid s)$; its occupancy is
$d_\pi(s, a) = (1 - \gamma) \sum_{s_0} w(s_0) \sum_{n \ge 0} \gamma^n
\Pr_\pi(S_n = s, A_n = a \mid S_0 = s_0)$, and for a reward $g$ on state-action pairs its value
at $s$ is $V^\pi_g(s) = \mathbb{E}_\pi[\sum_{n \ge 0} \gamma^n g(S_n, A_n) \mid S_0 = s]$. A reward
field $r$ gives a reward $r(d)$ on state-action pairs for each real vector $d$ indexed by them. The
policy $\pi$ is a mean-field equilibrium for $r$ when it is optimal from $w$ for the reward
produced by its own occupancy:
$\sum_s w(s) V^{\pi'}_{r(d_\pi)}(s) \le \sum_s w(s) V^{\pi}_{r(d_\pi)}(s)$ for every stationary
stochastic policy $\pi'$.

Source: M. Geist, J. Pérolat, M. Laurière, R. Elie, S. Perrin, O. Bachem, R. Munos and
O. Pietquin, *Concave Utility Reinforcement Learning: the Mean-Field Game Viewpoint*, International
Conference on Autonomous Agents and Multiagent Systems, 2022, Section 2.2 (not read; unverified),
the Nash equilibrium of a mean-field game whose state-action reward depends on the population;
adapted: the population is the occupancy $d_\pi$ from the weights $w$, and the comparison is
between the values weighted by $w$. -/
def IsRewardFieldEquilibrium (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (w : S → ℝ) (r : (S × A → ℝ) → S × A → ℝ) (π : S → A → ℝ)
    (hπ : IsRowStochastic π) : Prop :=
  ∀ π' (hπ' : IsRowStochastic π'),
    ∑ s, w s * stochPolicyValue (withReward M (r (occupancy M γ hM hγ0 hγ1 π hπ w))) γ hM hγ0
        hγ1 π' hπ' s ≤
      ∑ s, w s * stochPolicyValue (withReward M (r (occupancy M γ hM hγ0 hγ1 π hπ w))) γ hM hγ0
        hγ1 π hπ s

include hM hγ0 hγ1 in
/-- **A mean-field equilibrium for a reward field, in terms of occupancies.** Let $S$ and $A$ be
finite sets of states and actions, $P$ the transition probabilities of a Markov decision process on
them, $0 \le \gamma < 1$ and $w : S \to \mathbb{R}$ weights of the initial states. Let $r$ give a
reward $r(d)$ on state-action pairs for each vector $d$, and let $d_\pi$ be the discounted occupancy
of a stationary stochastic policy $\pi$ from the weights $w$. Then $\pi$ is a mean-field equilibrium
for $r$ if and only if $$\sum_{s, a} r(d_\pi)(s, a) \, d_{\pi'}(s, a) \le \sum_{s, a} r(d_\pi)(s, a)
\, d_\pi(s, a)$$ for every stationary stochastic policy $\pi'$.

Source: derived here. -/
theorem isRewardFieldEquilibrium_iff {r : (S × A → ℝ) → S × A → ℝ} {π : S → A → ℝ}
    (hπ : IsRowStochastic π) :
    IsRewardFieldEquilibrium M γ hM hγ0 hγ1 w r π hπ ↔ ∀ π' (hπ' : IsRowStochastic π'),
      ∑ p, r (occupancy M γ hM hγ0 hγ1 π hπ w) p * occupancy M γ hM hγ0 hγ1 π' hπ' w p ≤
        ∑ p, r (occupancy M γ hM hγ0 hγ1 π hπ w) p * occupancy M γ hM hγ0 hγ1 π hπ w p := by
  have hv : ∀ π'' (hπ'' : IsRowStochastic π''),
      ∑ s, w s * stochPolicyValue (withReward M (r (occupancy M γ hM hγ0 hγ1 π hπ w))) γ hM hγ0
          hγ1 π'' hπ'' s =
        (1 - γ)⁻¹ * ∑ p, r (occupancy M γ hM hγ0 hγ1 π hπ w) p *
          occupancy M γ hM hγ0 hγ1 π'' hπ'' w p := fun π'' hπ'' => by
    rw [sum_mul_stochPolicyValue (M := withReward M (r (occupancy M γ hM hγ0 hγ1 π hπ w))) hM hγ0
      hγ1 hπ'' w]
    exact congrArg _ (sum_congr rfl fun p _ => mul_comm _ _)
  have hc : (0 : ℝ) < (1 - γ)⁻¹ := inv_pos.2 (by linarith)
  simp only [IsRewardFieldEquilibrium, hv, mul_le_mul_iff_right₀ hc]

include hM hγ0 hγ1 in
-- Every nonnegative solution of the flow equations, rescaled, is the occupancy of a policy.
private theorem exists_occupancy_eq {π₀ : S → A → ℝ} (hπ₀ : IsRowStochastic π₀)
    {d : S × A → ℝ} (hd : DualFeasible M γ w d) :
    ∃ π, ∃ hπ : IsRowStochastic π, occupancy M γ hM hγ0 hγ1 π hπ w = fun p => (1 - γ) * d p := by
  classical
  set π : S → A → ℝ := fun s a =>
    if ∑ b, d (s, b) = 0 then π₀ s a else d (s, a) / ∑ b, d (s, b)
  have hzero : ∀ s a, ∑ b, d (s, b) = 0 → d (s, a) = 0 := fun s a h =>
    (sum_eq_zero_iff_of_nonneg fun b _ => hd.1 (s, b)).1 h a (mem_univ a)
  have hπ : IsRowStochastic π := by
    refine ⟨fun s a => ?_, fun s => ?_⟩
    · simp only [π]
      split_ifs
      · exact hπ₀.1 s a
      · exact div_nonneg (hd.1 _) (sum_nonneg fun b _ => hd.1 _)
    · simp only [π]
      split_ifs with h
      · exact hπ₀.2 s
      · rw [← sum_div, div_self h]
  refine ⟨π, hπ, funext fun p => ?_⟩
  have h := occupancy_div_eq_of_factor hM hγ0 hγ1 hπ hd (fun s => ∑ b, d (s, b)) (fun s a => by
    simp only [π]
    split_ifs with h
    · rw [h, zero_mul, hzero s a h]
    · rw [mul_div_cancel₀ _ h]) p
  rw [← h]
  field_simp [sub_ne_zero.2 hγ1.ne']

omit [DecidableEq S] in
-- The solutions of the flow equations form a convex set.
private theorem dualFeasible_add {d₁ d₂ : S × A → ℝ} (h₁ : DualFeasible M γ w d₁)
    (h₂ : DualFeasible M γ w d₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    DualFeasible M γ w (a • d₁ + b • d₂) := by
  refine ⟨fun p => add_nonneg (mul_nonneg ha (h₁.1 p)) (mul_nonneg hb (h₂.1 p)), fun t => ?_⟩
  have e₁ := h₁.2 t
  have e₂ := h₂.2 t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
    mul_left_comm _ a, mul_left_comm _ b, ← mul_sum]
  linear_combination a * e₁ + b * e₂ + w t * hab

include hM hγ0 hγ1 in
/-- **The discounted occupancies of a finite Markov decision process form a convex set.** Let $S$
and $A$ be finite sets of states and actions, $P$ the transition probabilities of a Markov decision
process on them, $0 \le \gamma < 1$ and $w \ge 0$ weights of the initial states. The set of the
discounted occupancies $d_\pi$ of the stationary stochastic policies $\pi$ from the weights $w$ is
convex.

Source: for an initial distribution, the occupation measures of the stationary policies form a
compact convex set: E. Altman, *Constrained Markov Decision Processes*, Chapman and Hall/CRC, 1999,
Theorem 3.2. For positive weights, the occupancies are, up to a constant factor, the feasible points
of the dual linear program of the process, as in M. L. Puterman, *Markov Decision Processes:
Discrete Stochastic Dynamic Programming*, Wiley, 1994. Derived here: the statement for nonnegative
weights of any total mass, by rescaling, and its proof. -/
theorem convex_occupancySet (hw : ∀ s, 0 ≤ w s) :
    Convex ℝ (occupancySet M γ hM hγ0 hγ1 w) := by
  rintro _ ⟨π₁, h₁, rfl⟩ _ ⟨π₂, h₂, rfl⟩ a b ha hb hab
  obtain ⟨π, hπ, h⟩ := exists_occupancy_eq hM hγ0 hγ1 h₁ (dualFeasible_add
    (dualFeasible_occupancy_div hM hγ0 hγ1 h₁ hw) (dualFeasible_occupancy_div hM hγ0 hγ1 h₂ hw)
    ha hb hab)
  refine ⟨π, hπ, h.trans (funext fun p => ?_)⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [sub_ne_zero.2 hγ1.ne']

include hM hγ0 hγ1 in
/-- **Concave utilities of the occupancy and mean-field equilibria.** Let $S$ and $A$ be finite
sets of states and actions, $P(s, a, s')$ the transition probabilities of a Markov decision
process on them, $0 \le \gamma < 1$ a discount factor and $w$ nonnegative weights on the states.
A stationary stochastic policy $\pi$ chooses action $a$ in state $s$ with probability
$\pi(a \mid s)$, and its occupancy is
$d_\pi(s, a) = (1 - \gamma) \sum_{s_0} w(s_0) \sum_{n \ge 0} \gamma^n
\Pr_\pi(S_n = s, A_n = a \mid S_0 = s_0)$. Let $\mathcal D$ be the set of the occupancies of all
stationary stochastic policies, $F$ a real function on the real vectors $d$ indexed by the
state-action pairs, and $r$ a reward field, giving a reward $r(d)$ on state-action pairs for each
such $d$. Say that $r(d)$ is a gradient of $F$ at $d \in \mathcal D$ relative to $\mathcal D$ when
$F(d') = F(d) + \sum_{(s, a)} r(d)(s, a) \bigl(d'(s, a) - d(s, a)\bigr) + o(\lVert d' - d \rVert)$
as $d' \to d$ within $\mathcal D$. For a reward $g$ on state-action pairs, the value of $\pi$ at
$s$ is $V^\pi_g(s) = \mathbb{E}_\pi[\sum_{n \ge 0} \gamma^n g(S_n, A_n) \mid S_0 = s]$, and $\pi$
is a mean-field equilibrium for $r$ when
$\sum_s w(s) V^{\pi'}_{r(d_\pi)}(s) \le \sum_s w(s) V^{\pi}_{r(d_\pi)}(s)$ for every stationary
stochastic policy $\pi'$. Then:

1. if $r(d_\pi)$ is a gradient of $F$ at $d_\pi$ relative to $\mathcal D$, then:
   if $d_\pi$ is a local maximizer of $F$ on $\mathcal D$, that is, $F(d) \le F(d_\pi)$ for every
   $d \in \mathcal D$ close enough to $d_\pi$, the policy $\pi$ is a mean-field equilibrium for
   $r$; and if $F$ is concave on $\mathcal D$ and $\pi$ is a mean-field equilibrium for $r$, then
   $F(d_{\pi'}) \le F(d_\pi)$ for every stationary stochastic policy $\pi'$;
2. if $F$ is strictly concave on $\mathcal D$, then any two mean-field equilibria $\pi$ and $\pi'$
   for $r$ such that $r(d_\pi)$ and $r(d_{\pi'})$ are gradients of $F$ at $d_\pi$ and $d_{\pi'}$
   relative to $\mathcal D$ have the same occupancy;
3. suppose that $A$ is nonempty: if $F$ is continuous on $\mathcal D$, then some stationary
   stochastic policy $\pi$ satisfies $F(d_{\pi'}) \le F(d_\pi)$ for every such $\pi'$; and if
   $r(d)$ is a gradient of $F$ at every $d \in \mathcal D$ relative to $\mathcal D$, then there is
   a mean-field equilibrium for $r$.

Source: for concave $F$, both directions of item 1 and, for strictly concave $F$, item 2 are M.
Geist, J. Pérolat, M. Laurière, R. Elie, S. Perrin, O. Bachem, R. Munos and O. Pietquin, *Concave
Utility Reinforcement Learning: the Mean-Field Game Viewpoint*, International Conference on
Autonomous Agents and Multiagent Systems, 2022, Theorem 1 (Section 3) and the paragraph after it,
where every maximizer is a Nash equilibrium of the mean-field game with the gradient of $F$ as
reward, and conversely; the existence of a maximizer in item 3 is noted in the proof of that
theorem. The first direction of item 1 for a local maximizer, without concavity, is the necessary
condition for a local maximum over a convex set, D. P. Bertsekas, *Nonlinear Programming*, 2nd ed.,
Athena Scientific, 1999, applied to $\mathcal D$; with a maximizer on the compact set $\mathcal D$
it gives the existence of an equilibrium in item 3 without concavity. Derived here: the form for
nonnegative weights of any total mass and for gradients relative to $\mathcal D$ only. -/
theorem concaveUtility_isRewardFieldEquilibrium (hw : ∀ s, 0 ≤ w s) (F : (S × A → ℝ) → ℝ)
    (r : (S × A → ℝ) → S × A → ℝ) :
    (∀ π (hπ : IsRowStochastic π), IsGradientWithin F (occupancySet M γ hM hγ0 hγ1 w)
        (occupancy M γ hM hγ0 hγ1 π hπ w) (r (occupancy M γ hM hγ0 hγ1 π hπ w)) →
      (IsLocalMaxOn F (occupancySet M γ hM hγ0 hγ1 w) (occupancy M γ hM hγ0 hγ1 π hπ w) →
        IsRewardFieldEquilibrium M γ hM hγ0 hγ1 w r π hπ) ∧
      (ConcaveOn ℝ (occupancySet M γ hM hγ0 hγ1 w) F →
        IsRewardFieldEquilibrium M γ hM hγ0 hγ1 w r π hπ →
        IsMaxOn F (occupancySet M γ hM hγ0 hγ1 w) (occupancy M γ hM hγ0 hγ1 π hπ w))) ∧
    (StrictConcaveOn ℝ (occupancySet M γ hM hγ0 hγ1 w) F →
      ∀ π (hπ : IsRowStochastic π) π' (hπ' : IsRowStochastic π'),
        IsGradientWithin F (occupancySet M γ hM hγ0 hγ1 w) (occupancy M γ hM hγ0 hγ1 π hπ w)
          (r (occupancy M γ hM hγ0 hγ1 π hπ w)) →
        IsGradientWithin F (occupancySet M γ hM hγ0 hγ1 w) (occupancy M γ hM hγ0 hγ1 π' hπ' w)
          (r (occupancy M γ hM hγ0 hγ1 π' hπ' w)) →
        IsRewardFieldEquilibrium M γ hM hγ0 hγ1 w r π hπ →
        IsRewardFieldEquilibrium M γ hM hγ0 hγ1 w r π' hπ' →
        occupancy M γ hM hγ0 hγ1 π hπ w = occupancy M γ hM hγ0 hγ1 π' hπ' w) ∧
    (Nonempty A →
      (ContinuousOn F (occupancySet M γ hM hγ0 hγ1 w) → ∃ π, ∃ hπ : IsRowStochastic π,
        IsMaxOn F (occupancySet M γ hM hγ0 hγ1 w) (occupancy M γ hM hγ0 hγ1 π hπ w)) ∧
      ((∀ d ∈ occupancySet M γ hM hγ0 hγ1 w,
          IsGradientWithin F (occupancySet M γ hM hγ0 hγ1 w) d (r d)) →
        ∃ π, ∃ hπ : IsRowStochastic π, IsRewardFieldEquilibrium M γ hM hγ0 hγ1 w r π hπ)) := by
  set D := occupancySet M γ hM hγ0 hγ1 w with hDdef
  have hD : Convex ℝ D := convex_occupancySet hM hγ0 hγ1 hw
  -- item 1: the first-order condition in both directions
  have item1 : ∀ π (hπ : IsRowStochastic π),
      IsGradientWithin F D (occupancy M γ hM hγ0 hγ1 π hπ w)
        (r (occupancy M γ hM hγ0 hγ1 π hπ w)) →
      (IsLocalMaxOn F D (occupancy M γ hM hγ0 hγ1 π hπ w) →
        IsRewardFieldEquilibrium M γ hM hγ0 hγ1 w r π hπ) ∧
      (ConcaveOn ℝ D F → IsRewardFieldEquilibrium M γ hM hγ0 hγ1 w r π hπ →
        IsMaxOn F D (occupancy M γ hM hγ0 hγ1 π hπ w)) := by
    intro π hπ ⟨L, hL, hLv⟩
    set d := occupancy M γ hM hγ0 hγ1 π hπ w
    have hd : d ∈ D := ⟨π, hπ, rfl⟩
    have hLsub : ∀ x, L (x - d) = ∑ p, r d p * x p - ∑ p, r d p * d p := fun x => by
      rw [hLv, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp [mul_sub]
    refine ⟨fun hmax => (isRewardFieldEquilibrium_iff hM hγ0 hγ1 hπ).2 fun π' hπ' => ?_,
      fun hconc heq x hx => ?_⟩
    · have h := fderiv_nonpos_of_isLocalMaxOn hD hd ⟨π', hπ', rfl⟩ hL hmax
      rw [hLsub] at h
      linarith
    · obtain ⟨π', hπ', rfl⟩ := hx
      have h1 := le_add_fderiv hconc hd ⟨π', hπ', rfl⟩ hL
      have h2 := (isRewardFieldEquilibrium_iff hM hγ0 hγ1 hπ).1 heq π' hπ'
      rw [hLsub] at h1
      change F (occupancy M γ hM hγ0 hγ1 π' hπ' w) ≤ F d
      linarith
  refine ⟨item1, fun hsc π hπ π' hπ' hg hg' he he' => ?_, fun hA => ?_⟩
  · -- item 2: under strict concavity, both equilibria maximize, so they cannot differ
    have hm := (item1 π hπ hg).2 hsc.concaveOn he
    have hm' := (item1 π' hπ' hg').2 hsc.concaveOn he'
    have hd : occupancy M γ hM hγ0 hγ1 π hπ w ∈ D := ⟨π, hπ, rfl⟩
    have hd' : occupancy M γ hM hγ0 hγ1 π' hπ' w ∈ D := ⟨π', hπ', rfl⟩
    by_contra hne
    have hlt := hsc.2 hd hd' hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hmid := hm (hD hd hd' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
    have h1 := hm hd'
    have h2 := hm' hd
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hlt hmid h1 h2
    linarith
  -- item 3: the set of occupancies is compact, so a continuous `F` has a maximizer
  have hπ₀ : IsRowStochastic fun (_ : S) (_ : A) => (Fintype.card A : ℝ)⁻¹ := by
    refine ⟨fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _), fun _ => ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hγ : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 hγ1.ne'
  have hDeq : D = {d | DualFeasible M γ w fun p => d p / (1 - γ)} := by
    ext d
    refine ⟨fun ⟨π, hπ, h⟩ => h ▸ dualFeasible_occupancy_div hM hγ0 hγ1 hπ hw, fun hdf => ?_⟩
    obtain ⟨π, hπ, h⟩ := exists_occupancy_eq hM hγ0 hγ1 hπ₀ hdf
    exact ⟨π, hπ, h.trans (funext fun p => by field_simp)⟩
  have hclosed : IsClosed D := by
    have : {d : S × A → ℝ | DualFeasible M γ w fun p => d p / (1 - γ)} =
        (⋂ p, {d | 0 ≤ d p / (1 - γ)}) ∩ ⋂ t, {d : S × A → ℝ |
          (∑ a, d (t, a) / (1 - γ)) - γ * ∑ p, M.prob p.1 p.2 t * (d p / (1 - γ)) = w t} := by
      ext d
      simp [DualFeasible]
    rw [hDeq, this]
    exact (isClosed_iInter fun p => isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const)
  have hsub : D ⊆ Icc 0 fun _ => ∑ s, w s := by
    rintro _ ⟨π, hπ, rfl⟩
    have hnn := occupancy_nonneg hM hγ0 hγ1 hπ hw
    have hmass := (dualFeasible_occupancy_div hM hγ0 hγ1 hπ hw).total_mass hM hγ1
    rw [← sum_div, div_left_inj₀ hγ] at hmass
    exact ⟨hnn, fun p => hmass ▸ single_le_sum (fun q _ => hnn q) (mem_univ p)⟩
  have hmaximizer : ContinuousOn F D →
      ∃ π, ∃ hπ : IsRowStochastic π, IsMaxOn F D (occupancy M γ hM hγ0 hγ1 π hπ w) := by
    intro hcont
    obtain ⟨d, ⟨π, hπ, rfl⟩, hmax⟩ :=
      (isCompact_Icc.of_isClosed_subset hclosed hsub).exists_isMaxOn ⟨_, _, hπ₀, rfl⟩ hcont
    exact ⟨π, hπ, hmax⟩
  refine ⟨hmaximizer, fun hg => ?_⟩
  -- a function with derivatives within the set is continuous on it
  obtain ⟨π, hπ, hmax⟩ := hmaximizer fun d hd => (hg d hd).choose_spec.1.continuousWithinAt
  exact ⟨π, hπ, (item1 π hπ (hg _ ⟨π, hπ, rfl⟩)).1 hmax.isLocalMaxOn⟩

end Cslib.Algorithms.Lean.MarkovDecision.ConcaveUtility
