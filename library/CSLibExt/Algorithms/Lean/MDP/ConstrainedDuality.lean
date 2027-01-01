/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.DiscountedLP
public import MathlibExt.Analysis.Convex.LagrangeDuality
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.BigOperators.Field

/-!
# Zero duality gap for constrained Markov decision processes

A constrained Markov decision process maximizes the weighted discounted value of a reward `r`
over the stationary stochastic policies whose weighted discounted values of finitely many costs
`c k` stay below budgets `b k`. As a function of the policy this is not a convex problem, but it
has no duality gap. Under Slater's condition (some policy meets every budget strictly) there are
an optimal policy and nonnegative multipliers forming a saddle point of the Lagrangian
`L(π, ν) = J_r(π) - ∑ k, ν k (J_{c k}(π) - b k)`, and the dual function `max_π L(π, ν)` is the
optimal value of the unconstrained process with reward `r - ∑ k, ν k c k`, plus `∑ k, ν k b k`.

## Main statements

* `exists_saddlePoint_of_slater`: a feasible policy and multipliers forming a saddle point, the
  optimality of the policy, and a bound on the multipliers.
* `dualFunction_eq_optimalValue`: the dual function is the value of an unconstrained process,
  attained by a deterministic policy, and its minimum over the multipliers is the constrained
  optimum.

## Implementation notes

The weighted value of a policy for a reward `f` is the pairing of `f` with the rescaled
occupancy of the policy, and the rescaled occupancies are exactly the nonnegative solutions of
the discounted flow equations, which form a compact convex set. Lagrange duality under Slater's
condition is applied on that set. A state that the weights never reach has occupancy zero; the
policy built from a table there plays uniformly.

## References

* [E. Altman, *Constrained Markov Decision Processes*, Chapman and Hall/CRC,
  1999][altman1999constrained] (read: Chapter 3 and Section 9.4, in the author's copy).
* [S. Paternain, L. F. O. Chamon, M. Calvo-Fullana and A. Ribeiro, *Constrained Reinforcement
  Learning Has Zero Duality Gap*, Advances in Neural Information Processing Systems 32,
  2019][paternain2019constrained] (read: Sections 2 and 3).
* [D. Ding, K. Zhang, J. Duan, T. Başar and M. R. Jovanović, *Convergence and Sample Complexity of
  Natural Policy Gradient Primal-Dual Methods for Constrained MDPs*, Journal of Machine Learning
  Research 26(256), 1–76, 2025][ding2025convergence] (read: Section 2.2).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.Constrained

open DiscountedLP

variable {S A : Type*} [Fintype S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ} {w : S → ℝ}

-- The weighted value of a policy for a reward `f` is the pairing of `f` with the rescaled
-- occupancy.
private lemma sum_mul_stochPolicyValue_eq [DecidableEq S] (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {π : S → A → ℝ} (hπ : IsRowStochastic π) (f : S → A → ℝ) :
    ∑ s, w s * stochPolicyValue { M with reward := f } γ hM hγ0 hγ1 π hπ s =
      ∑ p, occupancy M γ hM hγ0 hγ1 π hπ w p / (1 - γ) * f p.1 p.2 := by
  rw [sum_mul_stochPolicyValue (M := { M with reward := f }) hM hγ0 hγ1 hπ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (1 - γ)⁻¹ * (occupancy M γ hM hγ0 hγ1 π hπ w p * f p.1 p.2) = _
  ring

-- Every feasible table is the rescaled occupancy of a stationary policy, also when some state
-- has no mass: there the row of the policy is uniform.
private lemma exists_policy_of_dualFeasible [DecidableEq S] [Nonempty A] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {d : S × A → ℝ} (hd : DualFeasible M γ w d) :
    ∃ π : {π : S → A → ℝ // IsRowStochastic π},
      ∀ p, occupancy M γ hM hγ0 hγ1 π.1 π.2 w p / (1 - γ) = d p := by
  classical
  set x : S → ℝ := fun s => ∑ b, d (s, b)
  have hx0 : ∀ s, 0 ≤ x s := fun s => Finset.sum_nonneg fun b _ => hd.1 _
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set π : S → A → ℝ := fun s a => if x s = 0 then (Fintype.card A : ℝ)⁻¹ else d (s, a) / x s
  have hπ : IsRowStochastic π := by
    refine ⟨fun s a => ?_, fun s => ?_⟩
    · simp only [π]
      split_ifs
      · positivity
      · exact div_nonneg (hd.1 _) (hx0 s)
    · simp only [π]
      split_ifs with h
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
      · rw [← Finset.sum_div]
        exact div_self h
  refine ⟨⟨π, hπ⟩, fun p => occupancy_div_eq_of_factor hM hγ0 hγ1 hπ hd x (fun s a => ?_) p⟩
  simp only [π]
  split_ifs with h
  · have h0 : d (s, a) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hd.1 (s, b)).1 h a (mem_univ a)
      exact this
    rw [h0, h, zero_mul]
  · rw [mul_div_cancel₀ _ h]

-- The feasible tables form a convex set.
private lemma convex_dualFeasible : Convex ℝ {d : S × A → ℝ | DualFeasible M γ w d} := by
  intro d hd e he a b ha hb hab
  refine ⟨fun p => ?_, fun t => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hd.1 p)) (mul_nonneg hb (he.1 p))
  · have h1 := hd.2 t
    have h2 := he.2 t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum]
    have : w t = a * w t + b * w t := by rw [← add_mul, hab, one_mul]
    rw [this]
    linear_combination a * h1 + b * h2

-- A function of the form `d ↦ ∑ p, d p * g p + e` is convex on every convex set.
private lemma convexOn_affine {D : Set (S × A → ℝ)} (hD : Convex ℝ D) (g : S × A → ℝ) (e : ℝ) :
    ConvexOn ℝ D fun d => ∑ p, d p * g p + e := by
  refine ⟨hD, fun d _ d' _ a b _ _ hab => le_of_eq ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  calc a * ∑ x, d x * g x + b * ∑ x, d' x * g x + e
      = a * ∑ x, d x * g x + b * ∑ x, d' x * g x + (a + b) * e := by rw [hab, one_mul]
    _ = a * (∑ x, d x * g x + e) + b * (∑ x, d' x * g x + e) := by ring

-- The feasible tables that satisfy finitely many linear budgets form a compact set.
private lemma isCompact_dualFeasible_budget (hM : M.Stochastic) (hγ1 : γ < 1) {K : Type*}
    (c : K → S × A → ℝ) (b : K → ℝ) :
    IsCompact {d : S × A → ℝ | DualFeasible M γ w d ∧ ∀ k, ∑ p, d p * c k p ≤ b k} := by
  set B := (∑ s, w s) / (1 - γ)
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_Icc (fun _ : S × A => (0 : ℝ)) fun _ => B).subset fun d hd => ?_)
  · have h1 : IsClosed {d : S × A → ℝ | ∀ p, 0 ≤ d p} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {d : S × A → ℝ | ∀ t, (∑ a, d (t, a)) -
        γ * ∑ p, M.prob p.1 p.2 t * d p = w t} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {d : S × A → ℝ | ∀ k, ∑ p, d p * c k p ≤ b k} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
    have := (h1.inter h2).inter h3
    convert this using 1
    ext d
    simp only [DualFeasible, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  · obtain ⟨hd, -⟩ := hd
    refine ⟨fun p => hd.1 p, fun p => ?_⟩
    change d p ≤ B
    rw [show B = ∑ q, d q from (hd.total_mass hM hγ1).symm]
    exact Finset.single_le_sum (fun q _ => hd.1 q) (mem_univ p)

/-- **Saddle point of a constrained Markov decision process.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to one over $s'$, and let $0 \le \gamma < 1$. A
stationary stochastic policy $\pi$ chooses the action $a$ in the state $s$ with probability
$\pi(a \mid s)$. For a real function $f(s, a)$ let $V^\pi_f$ be the discounted value of $\pi$ for
the reward $f$, the unique solution of
$V^\pi_f(s) = \sum_a \pi(a \mid s) \bigl(f(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi_f(s')\bigr)$,
and for weights $w \ge 0$ on the states let $J_f(\pi) = \sum_s w(s) V^\pi_f(s)$. Let $r$ be a
reward and $c_k$, for $k$ in a finite set $K$, costs with budgets $b_k$; call $\pi$ feasible if
$J_{c_k}(\pi) \le b_k$ for every $k$, and let
$$L(\pi, \nu) = J_r(\pi) - \sum_k \nu_k \bigl(J_{c_k}(\pi) - b_k\bigr)$$
for real numbers $\nu_k$. Suppose that some policy $\pi^\circ$ has $J_{c_k}(\pi^\circ) < b_k$ for
every $k$. Then there are a feasible policy $\pi^*$ and numbers $\nu^*_k \ge 0$ such that:

1. $L(\pi, \nu^*) \le L(\pi^*, \nu^*) = J_r(\pi^*) \le L(\pi^*, \nu)$ for every policy $\pi$ and
   all numbers $\nu_k \ge 0$;
2. $J_r(\pi) \le J_r(\pi^*)$ for every feasible policy $\pi$;
3. $\xi \sum_k \nu^*_k \le J_r(\pi^*) - J_r(\pi^\circ)$ for every real $\xi$ with
   $J_{c_k}(\pi^\circ) + \xi \le b_k$ for every $k$.

Source: items 1 and 2 are, in cost form, in [E. Altman, *Constrained Markov Decision Processes*,
Chapman and Hall/CRC, 1999][altman1999constrained] (read: Chapter 3 and Section 9.4). For finitely
many states, Theorem 3.3 (iii) (p. 30) gives an optimal stationary policy, and Theorem 3.6 (pp.
32–33) the equality of the inf-sup and the sup-inf of the Lagrangian, through the compact convex set
of occupation measures of Theorem 3.2 (pp. 28–29); Theorem 9.10 (pp. 130–131) gives multipliers
under Slater's condition, in his total-cost frameworks for countable state spaces. Theorem 1 of [S.
Paternain, L. F. O. Chamon, M. Calvo-Fullana and A. Ribeiro, *Constrained Reinforcement Learning Has
Zero Duality Gap*, Advances in Neural Information Processing Systems 32,
2019][paternain2019constrained] (read: Sections 2 and 3) states the zero duality gap, through the
convexity of the set of occupation measures. For one constraint, item 3 is Lemma 3 (ii) (p. 9) of
[D. Ding, K. Zhang, J. Duan, T. Başar and M. R. Jovanović, *Convergence and Sample Complexity of
Natural Policy Gradient Primal-Dual Methods for Constrained MDPs*, Journal of Machine Learning
Research 26(256), 1–76, 2025][ding2025convergence] (read: Section 2.2), with the same argument.
Derived here: item 3 for several constraints, weights of any total mass, and the proof. -/
theorem exists_saddlePoint_of_slater [Nonempty A] (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hw : ∀ s, 0 ≤ w s) (r : S → A → ℝ) {K : Type*} [Fintype K]
    (c : K → S → A → ℝ) (b : K → ℝ) :
    let J := fun (f : S → A → ℝ) (π : {π : S → A → ℝ // IsRowStochastic π}) =>
      ∑ s, w s * stochPolicyValue { M with reward := f } γ hM hγ0 hγ1 π.1 π.2 s
    let L := fun (π : {π : S → A → ℝ // IsRowStochastic π}) (ν : K → ℝ) =>
      J r π - ∑ k, ν k * (J (c k) π - b k)
    ∀ π₀, (∀ k, J (c k) π₀ < b k) → ∃ πs ν, (∀ k, J (c k) πs ≤ b k) ∧ 0 ≤ ν ∧
      (∀ π, L π ν ≤ L πs ν) ∧ L πs ν = J r πs ∧ (∀ μ : K → ℝ, 0 ≤ μ → L πs ν ≤ L πs μ) ∧
      (∀ π, (∀ k, J (c k) π ≤ b k) → J r π ≤ J r πs) ∧
      ∀ ξ : ℝ, (∀ k, J (c k) π₀ + ξ ≤ b k) → ξ * ∑ k, ν k ≤ J r πs - J r π₀ := by
  classical
  intro J L π₀ hslater
  set occ : {π : S → A → ℝ // IsRowStochastic π} → S × A → ℝ :=
    fun π p => occupancy M γ hM hγ0 hγ1 π.1 π.2 w p / (1 - γ) with hocc
  have hJ : ∀ f π, J f π = ∑ p, occ π p * f p.1 p.2 := fun f π =>
    sum_mul_stochPolicyValue_eq hM hγ0 hγ1 π.2 f
  have hocc_mem : ∀ π, DualFeasible M γ w (occ π) := fun π =>
    dualFeasible_occupancy_div hM hγ0 hγ1 π.2 hw
  set D := {d : S × A → ℝ | DualFeasible M γ w d}
  set cc : K → S × A → ℝ := fun k p => c k p.1 p.2
  set rr : S × A → ℝ := fun p => r p.1 p.2
  -- an optimal feasible table
  set F := {d : S × A → ℝ | DualFeasible M γ w d ∧ ∀ k, ∑ p, d p * cc k p ≤ b k}
  have hF : IsCompact F := isCompact_dualFeasible_budget hM hγ1 cc b
  have hFne : F.Nonempty := ⟨occ π₀, hocc_mem π₀, fun k => by
    have := hslater k
    rw [hJ] at this
    exact this.le⟩
  obtain ⟨ds, ⟨hds, hdsb⟩, hmax⟩ := hF.exists_isMaxOn hFne
    (f := fun d => ∑ p, d p * rr p) (by fun_prop)
  obtain ⟨πs, hπs⟩ := exists_policy_of_dualFeasible hM hγ0 hγ1 hds
  have hoccs : occ πs = ds := funext hπs
  -- the multipliers
  obtain ⟨ν, hν, hνL⟩ := MathlibExt.Analysis.Convex.LagrangeDuality.exists_multiplier_of_slater
    (D := D) (f₀ := fun d => ∑ p, d p * (-rr p) + 0)
    (f := fun k d => ∑ p, d p * cc k p + -b k)
    (convexOn_affine convex_dualFeasible _ _) (fun k => convexOn_affine convex_dualFeasible _ _)
    ⟨occ π₀, hocc_mem π₀, fun k => by
      have := hslater k
      rw [hJ] at this
      change ∑ p, occ π₀ p * cc k p + -b k < 0
      linarith⟩
    (-∑ p, ds p * rr p) (fun d hd hdb => by
      have := hmax ⟨hd, fun k => by have := hdb k; linarith⟩
      simp only [Set.mem_ofPred_eq] at this
      simp only [mul_neg, Finset.sum_neg_distrib, add_zero]
      linarith)
  simp only [MathlibExt.Analysis.Convex.LagrangeDuality.lagrangian, mul_neg,
    Finset.sum_neg_distrib, add_zero] at hνL
  -- the Lagrangian through the tables
  have hLocc : ∀ π μ, L π μ = ∑ p, occ π p * rr p - ∑ k, μ k * (∑ p, occ π p * cc k p - b k) :=
    fun π μ => by simp only [L, hJ]; rfl
  have hfeas : ∀ k, J (c k) πs ≤ b k := fun k => by
    rw [hJ, hoccs]
    exact hdsb k
  have hup : ∀ π, L π ν ≤ ∑ p, ds p * rr p := fun π => by
    have := hνL (occ π) (hocc_mem π)
    rw [hLocc]
    have e : ∀ k, ν k * (∑ p, occ π p * cc k p + -b k) =
        ν k * (∑ p, occ π p * cc k p - b k) := fun k => by ring
    simp only [e] at this
    linarith
  have hslack : ∑ k, ν k * (J (c k) πs - b k) = 0 := by
    refine le_antisymm (Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (hν k) (by linarith [hfeas k])) ?_
    have := hup πs
    rw [hLocc, hoccs] at this
    have e : ∑ k, ν k * (J (c k) πs - b k) = ∑ k, ν k * (∑ p, ds p * cc k p - b k) := by
      simp only [hJ, hoccs]; rfl
    linarith
  have hLs : L πs ν = J r πs := by
    simp only [L, hslack, sub_zero]
  have hJs : J r πs = ∑ p, ds p * rr p := by rw [hJ, hoccs]
  refine ⟨πs, ν, hfeas, hν, fun π => (hup π).trans_eq (hJs.symm.trans hLs.symm), hLs,
    fun μ hμ => ?_,
    fun π hπ => ?_, fun ξ hξ => ?_⟩
  · rw [hLs]
    simp only [L]
    have : ∑ k, μ k * (J (c k) πs - b k) ≤ 0 := Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (hμ k) (by linarith [hfeas k])
    linarith
  · have h1 := hup π
    have h2 : ∑ k, ν k * (J (c k) π - b k) ≤ 0 := Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (hν k) (by linarith [hπ k])
    have h3 : L π ν = J r π - ∑ k, ν k * (J (c k) π - b k) := rfl
    linarith
  · have h1 := hup π₀
    have h3 : L π₀ ν = J r π₀ - ∑ k, ν k * (J (c k) π₀ - b k) := rfl
    have h2 : ξ * ∑ k, ν k ≤ -∑ k, ν k * (J (c k) π₀ - b k) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_left (show ξ ≤ b k - J (c k) π₀ by linarith [hξ k]) (hν k)
      linarith
    linarith

omit [Fintype S] [Fintype A] in
-- Distributing a sum of multipliers over differences.
private lemma mul_sub_sum_eq {K : Type*} [Fintype K] (x : ℝ) (ν J b : K → ℝ) :
    x - ∑ k, ν k * (J k - b k) = x - ∑ k, ν k * J k + ∑ k, ν k * b k := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **The dual function of a constrained Markov decision process.** Let $M$ be a Markov decision
process with finitely many states, a nonempty finite set of actions and transition probabilities
$P(s, a, s')$ that are nonnegative and sum to one over $s'$, and let $0 \le \gamma < 1$. For a
stationary stochastic policy $\pi$ and a real function $f(s, a)$ let $V^\pi_f$ be the discounted
value of $\pi$ for the reward $f$, and for weights $w \ge 0$ on the states let
$J_f(\pi) = \sum_s w(s) V^\pi_f(s)$. Let $r$ be a reward and $c_k$, for $k$ in a finite set $K$,
costs with budgets $b_k$, call $\pi$ feasible if $J_{c_k}(\pi) \le b_k$ for every $k$, and let
$L(\pi, \nu) = J_r(\pi) - \sum_k \nu_k (J_{c_k}(\pi) - b_k)$ for real numbers $\nu_k$. For such
numbers let $V^*_\nu$ be the optimal value of the process with the reward
$r - \sum_k \nu_k c_k$, the unique solution of
$V(s) = \max_a \bigl(r(s, a) - \sum_k \nu_k c_k(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')\bigr)$,
and let $G(\nu) = \sum_s w(s) V^*_\nu(s) + \sum_k \nu_k b_k$. Then:

1. for all real numbers $\nu_k$ there is a deterministic stationary policy $\sigma$ such that
   $L(\pi, \nu) \le G(\nu) = L(\sigma, \nu)$ for every stationary stochastic policy $\pi$;
2. if some policy $\pi^\circ$ has $J_{c_k}(\pi^\circ) < b_k$ for every $k$, there are a feasible
   policy $\pi^*$ and numbers $\nu^*_k \ge 0$ such that $J_r(\pi) \le J_r(\pi^*)$ for every
   feasible policy $\pi$, $J_r(\pi^*) \le G(\nu)$ for all numbers $\nu_k \ge 0$, and
   $J_r(\pi^*) = G(\nu^*)$.

Source: in cost form, [E. Altman, *Constrained Markov Decision Processes*, Chapman and Hall/CRC,
1999][altman1999constrained] (read: Chapter 3 and Section 9.4): Theorem 3.6 (iii) (p. 33), whose
proof notes that for fixed multipliers the Lagrangian is optimized by a deterministic stationary
policy, Theorem 3.7 (p. 34), the dual linear program, and Theorem 9.10 (pp. 130–131), multipliers
under Slater's condition in his total-cost frameworks for countable state spaces. Section 3 of [S.
Paternain, L. F. O. Chamon, M. Calvo-Fullana and A. Ribeiro, *Constrained Reinforcement Learning Has
Zero Duality Gap*, Advances in Neural Information Processing Systems 32,
2019][paternain2019constrained] (read: Sections 2 and 3) relates the dual function to an
unconstrained problem with regularization parameters. Derived here: weights of any total mass, and
the proof. -/
theorem dualFunction_eq_optimalValue [DecidableEq A] [Nonempty A]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hw : ∀ s, 0 ≤ w s) (r : S → A → ℝ)
    {K : Type*} [Fintype K] (c : K → S → A → ℝ) (b : K → ℝ) :
    let J := fun (f : S → A → ℝ) (π : {π : S → A → ℝ // IsRowStochastic π}) =>
      ∑ s, w s * stochPolicyValue { M with reward := f } γ hM hγ0 hγ1 π.1 π.2 s
    let L := fun (π : {π : S → A → ℝ // IsRowStochastic π}) (ν : K → ℝ) =>
      J r π - ∑ k, ν k * (J (c k) π - b k)
    let G := fun ν : K → ℝ => ∑ s, w s * optimalValue
      { M with reward := fun s a => r s a - ∑ k, ν k * c k s a } γ hM hγ0 hγ1 s + ∑ k, ν k * b k
    (∀ ν : K → ℝ, ∃ σ : S → A, (∀ π, L π ν ≤ G ν) ∧
      L ⟨detPolicy σ, isRowStochastic_detPolicy σ⟩ ν = G ν) ∧
    ∀ π₀, (∀ k, J (c k) π₀ < b k) → ∃ πs ν, 0 ≤ ν ∧ (∀ k, J (c k) πs ≤ b k) ∧
      (∀ π, (∀ k, J (c k) π ≤ b k) → J r π ≤ J r πs) ∧
      (∀ μ : K → ℝ, 0 ≤ μ → J r πs ≤ G μ) ∧ J r πs = G ν := by
  classical
  intro J L G
  have hJ : ∀ f π, J f π = ∑ p, occupancy M γ hM hγ0 hγ1 π.1 π.2 w p / (1 - γ) * f p.1 p.2 :=
    fun f π => sum_mul_stochPolicyValue_eq hM hγ0 hγ1 π.2 f
  -- the Lagrangian is the weighted value for the combined reward, plus a constant
  have hL : ∀ π ν, L π ν = J (fun s a => r s a - ∑ k, ν k * c k s a) π + ∑ k, ν k * b k := by
    intro π ν
    have hg : J (fun s a => r s a - ∑ k, ν k * c k s a) π = J r π - ∑ k, ν k * J (c k) π := by
      simp only [hJ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring
    have e : L π ν = J r π - ∑ k, ν k * (J (c k) π - b k) := rfl
    rw [e, hg, mul_sub_sum_eq]
  have part1 : ∀ ν : K → ℝ, ∃ σ : S → A, (∀ π, L π ν ≤ G ν) ∧
      L ⟨detPolicy σ, isRowStochastic_detPolicy σ⟩ ν = G ν := by
    intro ν
    set M' : MDP S A ℝ := { M with reward := fun s a => r s a - ∑ k, ν k * c k s a }
    have hM' : M'.Stochastic := hM
    set V := optimalValue M' γ hM' hγ0 hγ1
    refine ⟨greedy M' γ V, fun π => ?_, ?_⟩
    · rw [hL]
      change J M'.reward π + _ ≤ ∑ s, w s * V s + _
      refine add_le_add ?_ le_rfl
      rw [hJ]
      exact weak_duality (isLeast_primalFeasible hM' hγ0 hγ1).1
        (dualFeasible_occupancy_div hM' hγ0 hγ1 π.2 hw)
    · rw [hL]
      change ∑ s, w s * stochPolicyValue M' γ hM' hγ0 hγ1 _ _ s + _ = ∑ s, w s * V s + _
      rw [stochPolicyValue_detPolicy hM' hγ0 hγ1, policyValue_greedy hM' hγ0 hγ1]
  refine ⟨part1, fun π₀ hslater => ?_⟩
  obtain ⟨πs, ν, hfeas, hν, hsad, hLs, hmin, hopt, -⟩ :=
    exists_saddlePoint_of_slater hM hγ0 hγ1 hw r c b π₀ hslater
  have hfeas' : ∀ k, J (c k) πs ≤ b k := hfeas
  have hsad' : ∀ π, L π ν ≤ L πs ν := hsad
  have hLs' : L πs ν = J r πs := hLs
  have hmin' : ∀ μ : K → ℝ, 0 ≤ μ → L πs ν ≤ L πs μ := hmin
  have hopt' : ∀ π, (∀ k, J (c k) π ≤ b k) → J r π ≤ J r πs := hopt
  refine ⟨πs, ν, hν, hfeas', hopt', fun μ hμ => ?_, ?_⟩
  · obtain ⟨σ, hσ, -⟩ := part1 μ
    calc J r πs = L πs ν := hLs'.symm
      _ ≤ L πs μ := hmin' μ hμ
      _ ≤ G μ := hσ πs
  · obtain ⟨σ, hσ, hσeq⟩ := part1 ν
    refine le_antisymm (hLs' ▸ hσ πs) ?_
    rw [← hσeq, ← hLs']
    exact hsad' _

end Cslib.Algorithms.Lean.MarkovDecision.Constrained
