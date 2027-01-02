/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.StationaryDistributionContinuity
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.LinearAlgebra.Matrix.EntryDeletionNeumannSeries
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fixed points of approximate policy iteration with soft policies

Approximate policy iteration evaluates a policy approximately and then chooses a new policy from
the approximate action values. With greedy policies it may cycle. When the policy depends
continuously on the action values, the iteration has a fixed point, and when the dependence is
weak the fixed point is unique and the iteration converges to it.

* `exists_fixed_point_projected_bellman`: linear features evaluated by the temporal-difference
  solution under the stationary law of the policy. Under a criterion on one reference policy,
  every soft policy has a unique stationary law bounded below, a unique temporal-difference
  solution depending continuously on the weights, and the composed map has a fixed point.
* `averager_policy_iteration_fixed_point`: evaluation through a fixed matrix with nonnegative
  entries and row sums at most one, such as state aggregation. The composed map has a fixed point
  for every continuous choice of policies, and a unique one, reached geometrically, when the
  policies depend on the action values with a small Lipschitz constant.

## References

* [T. J. Perkins and D. Precup, *A Convergent Form of Approximate Policy Iteration*, Advances in
  Neural Information Processing Systems 15, 1627–1634, 2002][perkins2002convergent] (read: the
  Introduction, Sections 2 to 4 and the appendix).
* D. P. de Farias and B. Van Roy, *On the Existence of Fixed Points for Approximate Value
  Iteration and Temporal-Difference Learning*, Journal of Optimization Theory and Applications
  105(3), 589–608, 2000 (not read; unverified).
* J. N. Tsitsiklis and B. Van Roy, *An analysis of temporal-difference learning with function
  approximation*, IEEE Transactions on Automatic Control 42(5), 674–690, 1997 (not read;
  unverified).
* T. J. Perkins and M. D. Pendrith, *On the Existence of Fixed Points for Q-Learning and Sarsa in
  Partially Observable Domains*, Proceedings of the Nineteenth International Conference on Machine
  Learning, 2002 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SoftPolicyFixedPoint

open Finset Matrix Filter Topology
open Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Tools -/

-- A matrix with nonnegative entries and row sums at most one does not increase the sup norm.
open scoped Matrix.Norms.Operator in
private theorem norm_mulVec_le {ι : Type*} [Fintype ι] {X : Matrix ι ι ℝ}
    (hX0 : ∀ i j, 0 ≤ X i j) (hX1 : ∀ i, ∑ j, X i j ≤ 1) (v : ι → ℝ) : ‖X *ᵥ v‖ ≤ ‖v‖ :=
  (linfty_opNorm_mulVec X v).trans (mul_le_of_le_one_left (norm_nonneg v)
    ((linfty_opNorm_le_iff_of_nonneg hX0 zero_le_one).2 hX1))

variable [DecidableEq S]

omit [DecidableEq S] in
-- The entries and the row sums of the matrix of state-action pairs of a policy.
private theorem stateActionKernel_nonneg_sum {M : MDP S A ℝ} (hM : M.Stochastic)
    (π : StochasticPolicy S A) :
    (∀ i j, 0 ≤ stateActionKernel M π i j) ∧ ∀ i, ∑ j, stateActionKernel M π i j = 1 := by
  classical
  exact mem_rowStochastic_iff_sum.mp (stateActionKernel_mem hM π)

omit [DecidableEq S] in
-- Changing the policy changes the matrix of state-action pairs by at most the largest `ℓ¹`
-- distance of the action probabilities, in the sup norm.
private theorem norm_stateActionKernel_sub_le {M : MDP S A ℝ} (hM : M.Stochastic)
    (π π' : StochasticPolicy S A) {Δ : ℝ} (hΔ : ∀ y, ∑ b, |π.prob y b - π'.prob y b| ≤ Δ)
    (U : S × A → ℝ) :
    ‖stateActionKernel M π *ᵥ U - stateActionKernel M π' *ᵥ U‖ ≤ Δ * ‖U‖ := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have : ∀ V : S × A → ℝ, V = 0 := fun V => funext fun i => (hS.false i.1).elim
    simp [this U]
  have hΔ0 : 0 ≤ Δ := (Finset.sum_nonneg fun b _ => abs_nonneg _).trans (hΔ s₀)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hΔ0 (norm_nonneg U))).2 fun i => ?_
  obtain ⟨s, a⟩ := i
  have hU : ∀ j, |U j| ≤ ‖U‖ := fun j => by simpa [Real.norm_eq_abs] using norm_le_pi_norm U j
  rw [Pi.sub_apply, (stateActionKernel_mulVec_apply M π U s a).1,
    (stateActionKernel_mulVec_apply M π' U s a).1, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  calc |∑ y, (∑ b, M.prob s a y * π.prob y b * U (y, b) -
          ∑ b, M.prob s a y * π'.prob y b * U (y, b))|
      ≤ ∑ y, M.prob s a y * (Δ * ‖U‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [← Finset.sum_sub_distrib]
        calc |∑ b, (M.prob s a y * π.prob y b * U (y, b) - M.prob s a y * π'.prob y b * U (y, b))|
            ≤ ∑ b, M.prob s a y * (|π.prob y b - π'.prob y b| * ‖U‖) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              have h : M.prob s a y * π.prob y b * U (y, b) - M.prob s a y * π'.prob y b * U (y, b)
                  = M.prob s a y * ((π.prob y b - π'.prob y b) * U (y, b)) := by ring
              rw [h, abs_mul, abs_mul, abs_of_nonneg (hM.1 s a y)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hU _) (abs_nonneg _))
                (hM.1 s a y)
          _ = M.prob s a y * ((∑ b, |π.prob y b - π'.prob y b|) * ‖U‖) := by
              rw [Finset.sum_mul, Finset.mul_sum]
          _ ≤ M.prob s a y * (Δ * ‖U‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hΔ y) (norm_nonneg U))
                (hM.1 s a y)
    _ = Δ * ‖U‖ := by rw [← Finset.sum_mul, hM.2 s a, one_mul]

/-! ### Evaluation through a fixed averaging matrix -/

section Averager

variable {M : MDP S A ℝ} {γ : ℝ} {D : Matrix (S × A) (S × A) ℝ}

omit [DecidableEq S] in
-- The averaged Bellman map of a policy is a contraction with modulus `γ` in the sup norm.
private theorem norm_averaged_sub_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hD0 : ∀ i j, 0 ≤ D i j)
    (hD1 : ∀ i, ∑ j, D i j ≤ 1) (π : StochasticPolicy S A) (Q Q' : S × A → ℝ) :
    ‖D *ᵥ stochQBellman M γ π Q - D *ᵥ stochQBellman M γ π Q'‖ ≤ γ * ‖Q - Q'‖ := by
  obtain ⟨hK0, hK1⟩ := stateActionKernel_nonneg_sum hM π
  have h : D *ᵥ stochQBellman M γ π Q - D *ᵥ stochQBellman M γ π Q' =
      D *ᵥ (γ • (stateActionKernel M π *ᵥ (Q - Q'))) := by
    rw [← mulVec_sub]
    congr 1
    simp only [stochQBellman]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← mulVec_sub]
  rw [h]
  refine (norm_mulVec_le hD0 hD1 _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_left (norm_mulVec_le hK0 (fun i => (hK1 i).le) _) hγ0

omit [DecidableEq S] in
-- A fixed point of the averaged Bellman map of a policy is bounded by `‖r‖ / (1 - γ)`.
private theorem norm_le_of_averaged_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hD0 : ∀ i j, 0 ≤ D i j) (hD1 : ∀ i, ∑ j, D i j ≤ 1) (π : StochasticPolicy S A)
    {Q : S × A → ℝ} (hQ : Q = D *ᵥ stochQBellman M γ π Q) :
    ‖Q‖ ≤ ‖Function.uncurry M.reward‖ / (1 - γ) := by
  obtain ⟨hK0, hK1⟩ := stateActionKernel_nonneg_sum hM π
  have h : ‖Q‖ ≤ ‖Function.uncurry M.reward‖ + γ * ‖Q‖ := by
    calc ‖Q‖ = ‖D *ᵥ stochQBellman M γ π Q‖ := by rw [← hQ]
      _ ≤ ‖stochQBellman M γ π Q‖ := norm_mulVec_le hD0 hD1 _
      _ ≤ ‖Function.uncurry M.reward‖ + ‖γ • (stateActionKernel M π *ᵥ Q)‖ := norm_add_le _ _
      _ ≤ ‖Function.uncurry M.reward‖ + γ * ‖Q‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ0]
          gcongr
          exact norm_mulVec_le hK0 (fun i => (hK1 i).le) _
  rw [le_div_iff₀ (sub_pos.2 hγ1)]
  linarith

omit [DecidableEq S] in
-- The fixed points of two policies differ by at most `γ Δ ‖r‖ / (1 - γ)²`, where `Δ` bounds the
-- `ℓ¹` distances of their action probabilities.
private theorem norm_sub_le_of_averaged_eq (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hD0 : ∀ i j, 0 ≤ D i j) (hD1 : ∀ i, ∑ j, D i j ≤ 1) {π π' : StochasticPolicy S A}
    {Δ : ℝ} (hΔ : ∀ y, ∑ b, |π.prob y b - π'.prob y b| ≤ Δ) {U U' : S × A → ℝ}
    (hU : U = D *ᵥ stochQBellman M γ π U) (hU' : U' = D *ᵥ stochQBellman M γ π' U') :
    ‖U - U'‖ ≤ γ * Δ * ‖Function.uncurry M.reward‖ / (1 - γ) ^ 2 := by
  obtain ⟨hK0, hK1⟩ := stateActionKernel_nonneg_sum hM π
  have hbound := norm_le_of_averaged_eq hM hγ0 hγ1 hD0 hD1 π' hU'
  have hdiff := norm_stateActionKernel_sub_le hM π π' hΔ U'
  have h : U - U' = D *ᵥ (γ • (stateActionKernel M π *ᵥ (U - U') +
      (stateActionKernel M π *ᵥ U' - stateActionKernel M π' *ᵥ U'))) := by
    conv_lhs => rw [hU, hU']
    rw [← mulVec_sub]
    congr 1
    simp only [stochQBellman]
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    congr 1
    rw [mulVec_sub]
    abel
  have h1 : ‖U - U'‖ ≤ γ * (‖U - U'‖ + Δ * ‖U'‖) := by
    calc ‖U - U'‖ = ‖D *ᵥ (γ • (stateActionKernel M π *ᵥ (U - U') +
          (stateActionKernel M π *ᵥ U' - stateActionKernel M π' *ᵥ U')))‖ := congrArg _ h
      _ ≤ ‖γ • (stateActionKernel M π *ᵥ (U - U') +
          (stateActionKernel M π *ᵥ U' - stateActionKernel M π' *ᵥ U'))‖ :=
          norm_mulVec_le hD0 hD1 _
      _ ≤ γ * (‖U - U'‖ + Δ * ‖U'‖) := by
          rw [norm_smul, Real.norm_of_nonneg hγ0]
          gcongr
          exact (norm_add_le _ _).trans
            (add_le_add (norm_mulVec_le hK0 (fun i => (hK1 i).le) _) hdiff)
  have hΔU : Δ * ‖U'‖ ≤ Δ * (‖Function.uncurry M.reward‖ / (1 - γ)) := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
    · have : U' = 0 := funext fun i => (hS.false i.1).elim
      have h0 : Function.uncurry M.reward = 0 := funext fun i => (hS.false i.1).elim
      simp [this, h0]
    · exact mul_le_mul_of_nonneg_left hbound
        ((Finset.sum_nonneg fun b _ => abs_nonneg _).trans (hΔ s₀))
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have h2 : (1 - γ) * ‖U - U'‖ ≤ γ * (Δ * (‖Function.uncurry M.reward‖ / (1 - γ))) := by
    nlinarith
  rw [le_div_iff₀ (pow_pos h1γ 2)]
  have h3 : γ * (Δ * (‖Function.uncurry M.reward‖ / (1 - γ))) * (1 - γ) =
      γ * Δ * ‖Function.uncurry M.reward‖ := by
    field_simp
  nlinarith

omit [DecidableEq S] in
/-- **Approximate policy iteration through an averaging matrix has a fixed point, which is unique
when the policies depend weakly on the action values.** Let $M$ be a Markov decision process with
finitely many states $S$ and actions $\mathcal A$, rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$, nonnegative with $\sum_{s'} P(s, a, s') = 1$, and let $0 \le \gamma < 1$. For a
stochastic policy $\pi$ and an action-value function $Q$ on the pairs $(s, a)$, let $(T_\pi Q)(s, a)
= r(s, a) + \gamma \sum_{s'} P(s, a, s') \sum_{a'} \pi(a' \mid s') Q(s', a')$. Let $D$ be a matrix
indexed by the pairs, with nonnegative entries and row sums at most $1$; for instance $(DQ)(s, a)$
is the average of $Q$ over the cell of $(s, a)$ in a partition of the pairs, with fixed positive
weights. Write $\lVert Q \rVert = \max_{(s, a)} |Q(s, a)|$, which is $0$ when there are no pairs.

1. For every policy $\pi$ there is exactly one $Q_\pi$ with $Q_\pi = D T_\pi Q_\pi$, and every
   such fixed point has $\lVert Q_\pi \rVert \le \lVert r \rVert / (1 - \gamma)$.
2. Let $\Gamma$ map every action-value function $Q$ to a stochastic policy $\Gamma(Q)$, with
   every probability $\Gamma(Q)(a \mid s)$ continuous in $Q$. Then some $Q$ satisfies
   $Q = D T_{\Gamma(Q)} Q$.
3. Suppose moreover that
   $\sum_{a} |\Gamma(Q)(a \mid s) - \Gamma(Q')(a \mid s)| \le L \lVert Q - Q' \rVert$ for all
   $Q$, $Q'$ and every state $s$, and that
   $\kappa = \gamma L \lVert r \rVert / (1 - \gamma)^2 < 1$. Then there is exactly one $Q^*$ with
   $Q^* = D T_{\Gamma(Q^*)} Q^*$, and every sequence with
   $Q_{k+1} = D T_{\Gamma(Q_k)} Q_{k+1}$ for every $k$ satisfies
   $\lVert Q_k - Q^* \rVert \le \kappa^k \lVert Q_0 - Q^* \rVert$.

Source: derived here. Background: [T. J. Perkins and D. Precup, *A Convergent Form of Approximate
Policy Iteration*, Advances in Neural Information Processing Systems 15, 1627–1634,
2002][perkins2002convergent] (read: Sections 2 to 4), whose Theorem 1 (p. 4) gives uniqueness and
convergence for linear features weighted by the stationary law of the policy, when the state chain
of every policy is irreducible and aperiodic (their Assumption 1, p. 2) and the policies are
Lipschitz in the action values with a constant whose existence is shown but whose value is not
given. -/
theorem averager_policy_iteration_fixed_point (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hD0 : ∀ i j, 0 ≤ D i j) (hD1 : ∀ i, ∑ j, D i j ≤ 1) :
    (∀ π : StochasticPolicy S A, ∃! Q, Q = D *ᵥ stochQBellman M γ π Q) ∧
    (∀ (π : StochasticPolicy S A) (Q : S × A → ℝ), Q = D *ᵥ stochQBellman M γ π Q →
      ‖Q‖ ≤ ‖Function.uncurry M.reward‖ / (1 - γ)) ∧
    (∀ Γ : (S × A → ℝ) → StochasticPolicy S A, (∀ s a, Continuous fun Q => (Γ Q).prob s a) →
      ∃ Q, Q = D *ᵥ stochQBellman M γ (Γ Q) Q) ∧
    ∀ (Γ : (S × A → ℝ) → StochasticPolicy S A) (L : ℝ),
      (∀ Q Q' s, ∑ a, |(Γ Q).prob s a - (Γ Q').prob s a| ≤ L * ‖Q - Q'‖) →
      γ * L * ‖Function.uncurry M.reward‖ / (1 - γ) ^ 2 < 1 →
      ∃ Q, Q = D *ᵥ stochQBellman M γ (Γ Q) Q ∧
        (∀ Q', Q' = D *ᵥ stochQBellman M γ (Γ Q') Q' → Q' = Q) ∧
        ∀ Qs : ℕ → S × A → ℝ,
          (∀ k, Qs (k + 1) = D *ᵥ stochQBellman M γ (Γ (Qs k)) (Qs (k + 1))) →
          ∀ k, ‖Qs k - Q‖ ≤
            (γ * L * ‖Function.uncurry M.reward‖ / (1 - γ) ^ 2) ^ k * ‖Qs 0 - Q‖ := by
  set ρ := ‖Function.uncurry M.reward‖ with hρ
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  -- Item 1: the averaged Bellman map of a policy is a contraction.
  have hcontr : ∀ π : StochasticPolicy S A,
      ContractingWith ⟨γ, hγ0⟩ fun Q => D *ᵥ stochQBellman M γ π Q := fun π => by
    refine ⟨NNReal.coe_lt_coe.1 hγ1,
      LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_averaged_sub_le hM hγ0 hD0 hD1 π Q Q'
  have huniq : ∀ (π : StochasticPolicy S A) (Q Q' : S × A → ℝ),
      Q = D *ᵥ stochQBellman M γ π Q → Q' = D *ᵥ stochQBellman M γ π Q' → Q = Q' :=
    fun π _ _ hQ hQ' => (hcontr π).fixedPoint_unique' hQ.symm hQ'.symm
  have hex : ∀ π : StochasticPolicy S A, ∃ Q, Q = D *ᵥ stochQBellman M γ π Q := fun π =>
    ⟨_, ((hcontr π).fixedPoint_isFixedPt).symm⟩
  choose U hU using hex
  have hUeq : ∀ π Q, Q = D *ᵥ stochQBellman M γ π Q → Q = U π := fun π Q hQ =>
    huniq π Q (U π) hQ (hU π)
  have hbound : ∀ (π : StochasticPolicy S A) (Q : S × A → ℝ), Q = D *ᵥ stochQBellman M γ π Q →
      ‖Q‖ ≤ ρ / (1 - γ) := fun π Q hQ => norm_le_of_averaged_eq hM hγ0 hγ1 hD0 hD1 π hQ
  refine ⟨fun π => ⟨U π, hU π, fun Q hQ => hUeq π Q hQ⟩, hbound, fun Γ hΓ => ?_,
    fun Γ L hL hκ => ?_⟩
  · -- Item 2: Brouwer's theorem on the ball of radius `ρ / (1 - γ)`.
    have hcont : Continuous fun Q => U (Γ Q) := by
      refine continuous_iff_continuousAt.2 fun Q => ?_
      set Δ : (S × A → ℝ) → ℝ :=
        fun Q' => ∑ s, ∑ a, |(Γ Q').prob s a - (Γ Q).prob s a| with hΔ
      have hΔc : Continuous Δ := continuous_finsetSum _ fun s _ =>
        continuous_finsetSum _ fun a _ => ((hΓ s a).sub continuous_const).abs
      have hΔ0 : Δ Q = 0 := by simp [hΔ]
      have hle : ∀ Q', ‖U (Γ Q') - U (Γ Q)‖ ≤ γ * Δ Q' * ρ / (1 - γ) ^ 2 := fun Q' =>
        norm_sub_le_of_averaged_eq hM hγ0 hγ1 hD0 hD1
          (fun s => Finset.single_le_sum (f := fun s => ∑ a, |(Γ Q').prob s a - (Γ Q).prob s a|)
            (fun s _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ s))
          (hU _) (hU _)
      have hlim : Tendsto (fun Q' => γ * Δ Q' * ρ / (1 - γ) ^ 2) (𝓝 Q) (𝓝 0) := by
        have h := (((hΔc.tendsto Q).const_mul γ).mul_const ρ).div_const ((1 - γ) ^ 2)
        simpa [hΔ0] using h
      exact tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) hle hlim)
    obtain ⟨Q, -, hQ⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
      (isCompact_closedBall (0 : S × A → ℝ) (ρ / (1 - γ))) (convex_closedBall _ _)
      ⟨0, Metric.mem_closedBall_self (div_nonneg (norm_nonneg _) h1γ.le)⟩ hcont.continuousOn
      (fun Q _ => mem_closedBall_zero_iff.2 (hbound _ _ (hU _)))
    have h := hU (Γ Q)
    rw [hQ] at h
    exact ⟨Q, h⟩
  · -- Item 3: the composed map is a contraction.
    set κ := γ * L * ρ / (1 - γ) ^ 2 with hκdef
    rcases isEmpty_or_nonempty (S × A) with hE | ⟨⟨i₀⟩⟩
    · have hsub : ∀ V W : S × A → ℝ, V = W := fun V W => funext fun i => (hE.false i).elim
      refine ⟨0, hsub _ _, fun Q' _ => hsub _ _, fun Qs _ k => ?_⟩
      rw [hsub (Qs k - 0) 0, hsub (Qs 0 - 0) 0]
      simp
    have hL0 : 0 ≤ L := by
      have h := hL 0 (fun _ => 1) i₀.1
      have : Nonempty (S × A) := ⟨i₀⟩
      have hn : ‖(0 : S × A → ℝ) - fun _ => 1‖ = 1 := by
        rw [zero_sub, norm_neg, pi_norm_const, norm_one]
      rw [hn, mul_one] at h
      exact (Finset.sum_nonneg fun a _ => abs_nonneg _).trans h
    have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (mul_nonneg hγ0 hL0) (norm_nonneg _))
      (pow_nonneg h1γ.le 2)
    have hlip : ∀ Q Q', ‖U (Γ Q) - U (Γ Q')‖ ≤ κ * ‖Q - Q'‖ := fun Q Q' => by
      have h := norm_sub_le_of_averaged_eq hM hγ0 hγ1 hD0 hD1 (hL Q Q') (hU (Γ Q)) (hU (Γ Q'))
      calc ‖U (Γ Q) - U (Γ Q')‖ ≤ γ * (L * ‖Q - Q'‖) * ρ / (1 - γ) ^ 2 := h
        _ = κ * ‖Q - Q'‖ := by rw [hκdef]; ring
    have hG : ContractingWith ⟨κ, hκ0⟩ fun Q => U (Γ Q) := by
      refine ⟨NNReal.coe_lt_coe.1 hκ,
        LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip Q Q'
    set Q := ContractingWith.fixedPoint _ hG with hQdef
    have hQfix : U (Γ Q) = Q := hG.fixedPoint_isFixedPt
    have hfix : ∀ Q', Q' = D *ᵥ stochQBellman M γ (Γ Q') Q' → Q' = Q := fun Q' hQ' =>
      hG.fixedPoint_unique' (hUeq _ _ hQ').symm hQfix
    have hQeq := hU (Γ Q)
    rw [hQfix] at hQeq
    refine ⟨Q, hQeq, hfix, fun Qs hQs k => ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hlip (Qs k) Q
      rw [← hUeq _ _ (hQs k), hQfix] at h
      calc ‖Qs (k + 1) - Q‖ ≤ κ * ‖Qs k - Q‖ := h
        _ ≤ κ * (κ ^ k * ‖Qs 0 - Q‖) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (k + 1) * ‖Qs 0 - Q‖ := by ring

end Averager

/-! ### Linear features weighted by the stationary law of the policy -/

section Linear

-- Entrywise lower bounds `c Y ≤ X` between nonnegative matrices pass to powers.
private theorem pow_apply_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hY : ∀ i j, 0 ≤ Y i j) (hXY : ∀ i j, c * Y i j ≤ X i j) (m : ℕ) :
    ∀ i j, c ^ m * (Y ^ m) i j ≤ (X ^ m) i j := by
  induction m with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ m ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hYm := Matrix.pow_apply_nonneg hY m i l
    calc c ^ m * c * ((Y ^ m) i l * Y l j) = (c ^ m * (Y ^ m) i l) * (c * Y l j) := by ring
      _ ≤ (X ^ m) i l * X l j := mul_le_mul (ih i l) (hXY l j) (mul_nonneg hc (hY l j))
          ((mul_nonneg (pow_nonneg hc m) hYm).trans (ih i l))

-- Under a stationary law of a stochastic matrix, the matrix does not increase the mean square.
private theorem sum_mul_mulVec_sq_le {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ}
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i, ∑ j, K i j = 1) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdK : d ᵥ* K = d) (v : ι → ℝ) : ∑ i, d i * (K *ᵥ v) i ^ 2 ≤ ∑ i, d i * v i ^ 2 := by
  have hrow : ∀ i, (K *ᵥ v) i ^ 2 ≤ ∑ j, K i j * v j ^ 2 := fun i => by
    simpa [mulVec, dotProduct] using even_two.convexOn_pow.map_sum_le (t := Finset.univ)
      (w := K i) (p := v) (fun j _ => hK0 i j) (hK1 i) (fun j _ => Set.mem_univ _)
  calc ∑ i, d i * (K *ᵥ v) i ^ 2 ≤ ∑ i, d i * ∑ j, K i j * v j ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hd0 i)
    _ = ∑ j, (∑ i, d i * K i j) * v j ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, d j * v j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrFun hdK j
        simp only [vecMul, dotProduct] at h
        rw [h]

-- The quadratic form of the temporal-difference equation is at least `1 - γ` times the mean
-- square.
private theorem le_sum_mul_sub_mulVec {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ}
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i, ∑ j, K i j = 1) {d : ι → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    (hdK : d ᵥ* K = d) {γ : ℝ} (hγ0 : 0 ≤ γ) (q : ι → ℝ) :
    (1 - γ) * ∑ i, d i * q i ^ 2 ≤ ∑ i, d i * q i * (q i - γ * (K *ᵥ q) i) := by
  have hJ := sum_mul_mulVec_sq_le hK0 hK1 hd0 hdK q
  have hcross : ∑ i, d i * q i * (K *ᵥ q) i ≤ ∑ i, d i * q i ^ 2 := by
    have h : ∑ i, d i * q i * (K *ᵥ q) i ≤
        ∑ i, d i * ((q i ^ 2 + (K *ᵥ q) i ^ 2) / 2) :=
      Finset.sum_le_sum fun i _ => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q i - (K *ᵥ q) i)]) (hd0 i)
    have h2 : ∑ i, d i * ((q i ^ 2 + (K *ᵥ q) i ^ 2) / 2) =
        (∑ i, d i * q i ^ 2 + ∑ i, d i * (K *ᵥ q) i ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  have h3 : ∑ i, d i * q i * (q i - γ * (K *ᵥ q) i) =
      ∑ i, d i * q i ^ 2 - γ * ∑ i, d i * q i * (K *ᵥ q) i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  nlinarith

-- The temporal-difference equation as a linear system in the weights.
private theorem td_eq_mulVec_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (Φ : Matrix ι (Fin n) ℝ) (d r : ι → ℝ) (K : Matrix ι ι ℝ) (γ : ℝ) (u : Fin n → ℝ) :
    Φᵀ *ᵥ (diagonal d *ᵥ (Φ *ᵥ u - (r + γ • (K *ᵥ (Φ *ᵥ u))))) =
      (Φᵀ * (diagonal d * (1 - γ • K)) * Φ) *ᵥ u - Φᵀ *ᵥ (diagonal d *ᵥ r) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec,
    ← mulVec_sub, ← mulVec_sub]
  congr 2
  abel

-- The quadratic form of the linear system of the temporal-difference equation.
private theorem dotProduct_td_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (Φ : Matrix ι (Fin n) ℝ) (d : ι → ℝ) (K : Matrix ι ι ℝ) (γ : ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ ((Φᵀ * (diagonal d * (1 - γ • K)) * Φ) *ᵥ u) =
      ∑ i, d i * (Φ *ᵥ u) i * ((Φ *ᵥ u) i - γ * (K *ᵥ (Φ *ᵥ u)) i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    sub_mulVec, one_mulVec, smul_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

-- The right-hand side of the linear system of the temporal-difference equation.
private theorem dotProduct_td_rhs {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (Φ : Matrix ι (Fin n) ℝ) (d r : ι → ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ (Φᵀ *ᵥ (diagonal d *ᵥ r)) = ∑ i, d i * (Φ *ᵥ u) i * r i := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

-- With a positive stationary weighting and independent features, the linear system of the
-- temporal-difference equation is invertible.
private theorem det_td_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {Φ : Matrix ι (Fin n) ℝ} (hΦ : Function.Injective Φ.mulVec) {K : Matrix ι ι ℝ}
    (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i, ∑ j, K i j = 1) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hdK : d ᵥ* K = d) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (Φᵀ * (diagonal d * (1 - γ • K)) * Φ).det ≠ 0 := by
  intro hw
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hw
  have h := le_sum_mul_sub_mulVec hK0 hK1 (fun i => (hd i).le) hdK hγ0 (Φ *ᵥ v)
  rw [← dotProduct_td_mulVec, hv, dotProduct_zero] at h
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ d i * (Φ *ᵥ v) i ^ 2 := fun i _ =>
    mul_nonneg (hd i).le (sq_nonneg _)
  have hsum : ∑ i, d i * (Φ *ᵥ v) i ^ 2 = 0 := le_antisymm
    (by nlinarith [Finset.sum_nonneg hnn, sub_pos.2 hγ1]) (Finset.sum_nonneg hnn)
  have hzero : Φ *ᵥ v = Φ *ᵥ 0 := by
    rw [mulVec_zero]
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.1 hi with h' | h'
    · exact absurd h' (hd i).ne'
    · simpa using h'
  exact hv0 (hΦ hzero)

-- The solution of the temporal-difference equation is bounded uniformly when the stationary
-- weighting is bounded below.
private theorem norm_le_of_td {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {Φ : Matrix ι (Fin n) ℝ} {C : NNReal} (hC : AntilipschitzWith C (Matrix.mulVecLin Φ))
    {K : Matrix ι ι ℝ} (hK0 : ∀ i j, 0 ≤ K i j) (hK1 : ∀ i, ∑ j, K i j = 1) {d : ι → ℝ}
    (hd1 : ∑ i, d i = 1) (hdK : d ᵥ* K = d) {δ : ℝ} (hδ : 0 < δ) (hdδ : ∀ i, δ ≤ d i) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : ι → ℝ) {u : Fin n → ℝ}
    (hu : (Φᵀ * (diagonal d * (1 - γ • K)) * Φ) *ᵥ u = Φᵀ *ᵥ (diagonal d *ᵥ r)) :
    ‖u‖ ≤ C * (‖r‖ / ((1 - γ) * Real.sqrt δ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hd0 : ∀ i, 0 ≤ d i := fun i => hδ.le.trans (hdδ i)
  set q := Φ *ᵥ u with hq
  set ρ := ‖r‖ with hρ
  set B := ρ / ((1 - γ) * Real.sqrt δ) with hB
  have hB0 : 0 ≤ B := div_nonneg (norm_nonneg _) (mul_nonneg h1γ.le (Real.sqrt_nonneg _))
  have h1 := le_sum_mul_sub_mulVec hK0 hK1 hd0 hdK hγ0 q
  rw [hq, ← dotProduct_td_mulVec, hu, dotProduct_td_rhs, ← hq] at h1
  have h2 : 2 * ∑ i, d i * q i * r i ≤
      (1 - γ) * ∑ i, d i * q i ^ 2 + (∑ i, d i * r i ^ 2) / (1 - γ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ d i * ((1 - γ) * q i - r i) ^ 2 / (1 - γ) :=
      div_nonneg (mul_nonneg (hd0 i) (sq_nonneg _)) h1γ.le
    have : d i * ((1 - γ) * q i - r i) ^ 2 / (1 - γ) =
        (1 - γ) * (d i * q i ^ 2) + d i * r i ^ 2 / (1 - γ) - 2 * (d i * q i * r i) := by
      field_simp
      ring
    linarith
  have hY : ∑ i, d i * r i ^ 2 ≤ ρ ^ 2 := by
    calc ∑ i, d i * r i ^ 2 ≤ ∑ i, d i * ρ ^ 2 := Finset.sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (hd0 i)
          have hi : |r i| ≤ ρ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm r i
          nlinarith [abs_nonneg (r i), sq_abs (r i)]
      _ = ρ ^ 2 := by rw [← Finset.sum_mul, hd1, one_mul]
  have hX : (1 - γ) ^ 2 * ∑ i, d i * q i ^ 2 ≤ ρ ^ 2 := by
    have h3 : (1 - γ) * ∑ i, d i * q i ^ 2 ≤ (∑ i, d i * r i ^ 2) / (1 - γ) := by linarith
    rw [le_div_iff₀ h1γ] at h3
    nlinarith
  have hqi : ∀ i, |q i| ≤ B := by
    intro i
    have hdi : δ * q i ^ 2 ≤ ∑ i, d i * q i ^ 2 :=
      (mul_le_mul_of_nonneg_right (hdδ i) (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun i => d i * q i ^ 2)
          (fun i _ => mul_nonneg (hd0 i) (sq_nonneg _)) (Finset.mem_univ i))
    have hsq : q i ^ 2 ≤ B ^ 2 := by
      rw [hB, div_pow, mul_pow, Real.sq_sqrt hδ.le, le_div_iff₀ (by positivity)]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq hB0 |> fun h => abs_le.2 h
  have hqn : ‖q‖ ≤ B := (pi_norm_le_iff_of_nonneg hB0).2 fun i => by
    rw [Real.norm_eq_abs]
    exact hqi i
  have hCu : ‖u‖ ≤ C * ‖q‖ := by
    have h := hC.le_mul_dist u 0
    simpa [dist_eq_norm, hq] using h
  exact hCu.trans (mul_le_mul_of_nonneg_left hqn C.2)

variable [DecidableEq A] [Nonempty S]

/-- **Approximate policy iteration with linear features and continuous soft policies has a fixed
point.** Let $M$ be a Markov decision process with finitely many states $S$ and actions
$\mathcal A$, with $S$ nonempty, rewards $r(s, a)$ and transition probabilities $P(s, a, s')$,
nonnegative with $\sum_{s'} P(s, a, s') = 1$, and let $0 \le \gamma < 1$. For a stochastic policy
$\pi$, let $K_\pi$ be the transition matrix of the chain of state-action pairs,
$K_\pi((s, a), (s', a')) = P(s, a, s') \pi(a' \mid s')$, and let $(T_\pi Q)(s, a) = r(s, a) + \gamma
\sum_{(s', a')} K_\pi((s, a), (s', a')) Q(s', a')$. Let $\Phi$ be a matrix with rows indexed by the
pairs and $n$ columns, the features, with $\Phi u = 0$ only for $u = 0$. For every weight vector
$w \in \mathbb R^n$ let $\pi_w$ be a stochastic policy, with every probability $\pi_w(a \mid s)$
continuous in $w$ and at least $\varepsilon > 0$. Suppose that for some stochastic policy $\pi_0$
and some natural number $k$, every entry of the power $K_{\pi_0}^k$ is positive. Then:

1. for every $w$ there is exactly one probability vector $d_w$ on the pairs with
   $d_w K_{\pi_w} = d_w$, and every vector $v$ with $\sum v = 1$ and $v K_{\pi_w} = v$ equals
   $d_w$;
2. if $\beta$ is at most every entry of $K_{\pi_0}^k$, then $d_w(s, a) \ge \varepsilon^k \beta$
   for every $w$ and every pair;
3. $d_w$ is continuous in $w$;
4. for every $w$ there is exactly one $G(w) \in \mathbb R^n$ such that $u = G(w)$ solves the
   temporal-difference equation
   $\sum_{(s, a)} d_w(s, a)\, \Phi((s, a), j) \bigl((\Phi u)(s, a) - (T_{\pi_w} \Phi u)(s, a)\bigr)
   = 0$ for every column $j$, which says that $\Phi u$ is the projection of $T_{\pi_w} \Phi u$ on
   the span of the features in the norm weighted by $d_w$; and $G$ is continuous;
5. some $w$ satisfies $G(w) = w$: the weights $w$ solve the temporal-difference equation of their
   own policy $\pi_w$.

Source: the criterion on one reference policy, the explicit bounds, and the existence of a fixed
point for every continuous choice of soft policies, without a small Lipschitz constant, are derived
here. [T. J. Perkins and D. Precup, *A Convergent Form of Approximate Policy Iteration*, Advances in
Neural Information Processing Systems 15, 1627–1634, 2002][perkins2002convergent] (read: the
Introduction, Sections 2 to 4 and the appendix) study this iteration (Figure 1, p. 3), evaluated by
their equation (1) (p. 5), when the state chain of every policy is irreducible and aperiodic (their
Assumption 1, p. 2). Under that assumption their Lemma 4 (p. 6) gives the continuity and a uniform
bound of the temporal-difference weights of the policies whose probabilities are at least a fixed
positive number, with a constant whose existence is shown, their Lemma 6 (p. 6) a Lipschitz
estimate, and their Theorem 1 (p. 4) uniqueness and convergence when the policies are Lipschitz in
the action values with a constant that is small enough. Background: J. N. Tsitsiklis and B. Van Roy,
*An analysis of temporal-difference learning with function approximation*, IEEE Transactions on
Automatic Control 42(5), 674–690, 1997 (not read; unverified), to whom Perkins and Precup attribute
the uniqueness of the solution of the temporal-difference equation of one policy (item 4); D. P. de
Farias and B. Van Roy, *On the Existence of Fixed Points for Approximate Value Iteration and
Temporal-Difference Learning*, Journal of Optimization Theory and Applications 105(3), 589–608, 2000
(not read; unverified); T. J. Perkins and M. D. Pendrith, *On the Existence of Fixed Points for
Q-Learning and Sarsa in Partially Observable Domains*, Proceedings of the Nineteenth International
Conference on Machine Learning, 2002 (not read; unverified). -/
theorem exists_fixed_point_projected_bellman {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {n : ℕ} (Φ : Matrix (S × A) (Fin n) ℝ)
    (hΦ : Function.Injective Φ.mulVec) (π : (Fin n → ℝ) → StochasticPolicy S A)
    (hπ : ∀ s a, Continuous fun w => (π w).prob s a) {ε : ℝ} (hε : 0 < ε)
    (hπε : ∀ w s a, ε ≤ (π w).prob s a) (π₀ : StochasticPolicy S A) {k : ℕ}
    (h₀ : ∀ i j, 0 < (stateActionKernel M π₀ ^ k) i j) :
    ∃ (d : (Fin n → ℝ) → S × A → ℝ) (G : (Fin n → ℝ) → Fin n → ℝ),
      (∀ w, (∀ i, 0 ≤ d w i) ∧ ∑ i, d w i = 1 ∧ d w ᵥ* stateActionKernel M (π w) = d w) ∧
      (∀ w v, ∑ i, v i = 1 → v ᵥ* stateActionKernel M (π w) = v → v = d w) ∧
      (∀ β, (∀ i j, β ≤ (stateActionKernel M π₀ ^ k) i j) → ∀ w i, ε ^ k * β ≤ d w i) ∧
      Continuous d ∧ Continuous G ∧
      (∀ w u, Φᵀ *ᵥ (diagonal (d w) *ᵥ (Φ *ᵥ u - stochQBellman M γ (π w) (Φ *ᵥ u))) = 0 ↔
        u = G w) ∧
      ∃ w, G w = w := by
  have : Nonempty A := (π₀ (Classical.arbitrary S)).nonempty
  set K : (Fin n → ℝ) → Matrix (S × A) (S × A) ℝ := fun w => stateActionKernel M (π w) with hK
  set K₀ := stateActionKernel M π₀ with hK₀
  have hKs : ∀ w, K w ∈ rowStochastic ℝ (S × A) := fun w => stateActionKernel_mem hM (π w)
  have hK0 : ∀ w i j, 0 ≤ K w i j := fun w => (stateActionKernel_nonneg_sum hM (π w)).1
  have hK1 : ∀ w i, ∑ j, K w i j = 1 := fun w => (stateActionKernel_nonneg_sum hM (π w)).2
  have hK₀0 : ∀ i j, 0 ≤ K₀ i j := (stateActionKernel_nonneg_sum hM π₀).1
  -- The matrix of every soft policy dominates `ε` times the matrix of the reference policy.
  have hdom : ∀ w i j, ε * K₀ i j ≤ K w i j := by
    intro w i j
    have hle1 : π₀.prob j.1 j.2 ≤ 1 :=
      (Finset.single_le_sum (fun b _ => π₀.prob_nonneg j.1 b) (Finset.mem_univ j.2)).trans_eq
        (π₀.sum_prob j.1)
    change ε * (M.prob i.1 i.2 j.1 * π₀.prob j.1 j.2) ≤ M.prob i.1 i.2 j.1 * (π w).prob j.1 j.2
    have hP := hM.1 i.1 i.2 j.1
    calc ε * (M.prob i.1 i.2 j.1 * π₀.prob j.1 j.2) ≤ ε * (M.prob i.1 i.2 j.1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 hP) hε.le
      _ = M.prob i.1 i.2 j.1 * ε := by ring
      _ ≤ M.prob i.1 i.2 j.1 * (π w).prob j.1 j.2 := mul_le_mul_of_nonneg_left (hπε w _ _) hP
  have hpow : ∀ w i j, ε ^ k * (K₀ ^ k) i j ≤ (K w ^ k) i j := fun w i j =>
    pow_apply_le_of_le hε.le hK₀0 (hdom w) k i j
  -- Every soft policy gives a primitive matrix.
  have hprim : ∀ w, (K w).IsPrimitive := by
    intro w
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have hsub : Subsingleton (S × A) := ⟨fun i j => by
        by_contra h
        have := h₀ i j
        rw [hk, pow_zero, one_apply_ne h] at this
        exact lt_irrefl _ this⟩
      refine ⟨hK0 w, 1, one_pos, fun i j => ?_⟩
      rw [pow_one, Subsingleton.elim j i]
      have h := hK1 w i
      rw [Fintype.sum_subsingleton _ i] at h
      rw [h]
      exact one_pos
    · exact ⟨hK0 w, k, hk, fun i j =>
        lt_of_lt_of_le (mul_pos (pow_pos hε k) (h₀ i j)) (hpow w i j)⟩
  -- The stationary laws.
  choose d hd0 hd1 hdK using fun w =>
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary (hKs w)
  have hduniq : ∀ w v, ∑ i, v i = 1 → v ᵥ* K w = v → v = d w := fun w v hv1 hvK =>
    (MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique (hKs w) (hprim w)
      (hd0 w) (hd1 w) (hdK w) hv1 hvK).symm
  have hdlow : ∀ β, (∀ i j, β ≤ (K₀ ^ k) i j) → ∀ w j, ε ^ k * β ≤ d w j := by
    intro β hβ w j
    rw [← MathlibExt.Probability.FiniteMarkovChainConvergence.sum_mul_pow_apply_eq_self (hdK w) k j]
    calc ε ^ k * β = ∑ i, d w i * (ε ^ k * β) := by rw [← Finset.sum_mul, hd1 w, one_mul]
      _ ≤ ∑ i, d w i * (K w ^ k) i j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left (hβ i j) (pow_nonneg hε.le k)).trans (hpow w i j))
            (hd0 w i)
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image Finset.univ
    (fun p : (S × A) × (S × A) => (K₀ ^ k) p.1 p.2) Finset.univ_nonempty
  set δ := ε ^ k * (K₀ ^ k) p₀.1 p₀.2 with hδ
  have hδpos : 0 < δ := mul_pos (pow_pos hε k) (h₀ _ _)
  have hdδ : ∀ w i, δ ≤ d w i :=
    hdlow _ (fun i j => hp₀ (i, j) (Finset.mem_univ _))
  have hKc : ∀ i j, Continuous fun w => K w i j := fun i j =>
    continuous_const.mul (hπ j.1 j.2)
  have hdc : Continuous d := by
    refine continuous_iff_continuousAt.2 fun w₀ => ?_
    exact MathlibExt.Probability.tendsto_stationary_of_unique (P := K)
      (fun s t => (hKc s t).continuousAt) hd0 hd1 hdK
      (fun v _ hv1 hvK => hduniq w₀ v hv1 hvK)
  -- The linear system of the temporal-difference equation.
  set r : S × A → ℝ := Function.uncurry M.reward with hr
  set Aw : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun w => Φᵀ * (diagonal (d w) * (1 - γ • K w)) * Φ with hAw
  set bw : (Fin n → ℝ) → Fin n → ℝ := fun w => Φᵀ *ᵥ (diagonal (d w) *ᵥ r) with hbw
  have hdpos : ∀ w i, 0 < d w i := fun w i => hδpos.trans_le (hdδ w i)
  have hdet : ∀ w, (Aw w).det ≠ 0 := fun w =>
    det_td_ne_zero hΦ (hK0 w) (hK1 w) (hdpos w) (hdK w) hγ0 hγ1
  set G : (Fin n → ℝ) → Fin n → ℝ := fun w => (Aw w)⁻¹ *ᵥ bw w with hG
  have hsol : ∀ w u, Aw w *ᵥ u - bw w = 0 ↔ u = G w := by
    intro w u
    have hu : IsUnit (Aw w).det := isUnit_iff_ne_zero.2 (hdet w)
    constructor
    · intro h
      have h' : Aw w *ᵥ u = bw w := sub_eq_zero.1 h
      calc u = ((Aw w)⁻¹ * Aw w) *ᵥ u := by rw [nonsing_inv_mul _ hu, one_mulVec]
        _ = G w := by rw [← mulVec_mulVec, h']
    · intro h
      rw [h, hG, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, sub_self]
  -- Continuity of the solution.
  have hKmat : Continuous K := continuous_pi fun i => continuous_pi fun j => hKc i j
  have hDc : Continuous fun w => diagonal (d w) := hdc.matrix_diagonal
  have hEc : Continuous fun w => (1 : Matrix (S × A) (S × A) ℝ) - γ • K w :=
    continuous_const.sub (hKmat.const_smul γ)
  have h1c : Continuous fun w => diagonal (d w) * (1 - γ • K w) := hDc.matrix_mul hEc
  have h2c : Continuous fun w => Φᵀ * (diagonal (d w) * (1 - γ • K w)) :=
    continuous_const.matrix_mul h1c
  have hAc : Continuous Aw := h2c.matrix_mul continuous_const
  have hinv : Continuous fun w => (Aw w)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun w₀ => ?_
    have h : ContinuousAt Ring.inverse (Aw w₀).det := by
      simpa using NormedRing.inverse_continuousAt (Units.mk0 _ (hdet w₀))
    exact (continuousAt_matrix_inv (Aw w₀) h).comp hAc.continuousAt
  have hbc : Continuous bw := continuous_const.matrix_mulVec (hDc.matrix_mulVec continuous_const)
  have hGc : Continuous G := hinv.matrix_mulVec hbc
  -- A bound on the solutions, uniform in the weights.
  obtain ⟨C, -, hC⟩ := (LinearMap.injective_iff_antilipschitz (Matrix.mulVecLin Φ)).1 hΦ
  set B := ‖r‖ / ((1 - γ) * Real.sqrt δ) with hB
  have hB0 : 0 ≤ B :=
    div_nonneg (norm_nonneg _) (mul_nonneg (sub_pos.2 hγ1).le (Real.sqrt_nonneg _))
  have hGbound : ∀ w, ‖G w‖ ≤ C * B := fun w =>
    norm_le_of_td hC (hK0 w) (hK1 w) (hd1 w) (hdK w) hδpos (hdδ w) hγ0 hγ1 r
      (sub_eq_zero.1 ((hsol w (G w)).2 rfl))
  -- Brouwer's theorem on a ball that contains every solution.
  obtain ⟨w, -, hw⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall (0 : Fin n → ℝ) (C * B)) (convex_closedBall _ _)
    ⟨0, Metric.mem_closedBall_self (mul_nonneg C.2 hB0)⟩ hGc.continuousOn
    (fun w _ => mem_closedBall_zero_iff.2 (hGbound w))
  refine ⟨d, G, fun w => ⟨hd0 w, hd1 w, hdK w⟩, hduniq, hdlow, hdc, hGc,
    fun w u => ?_, w, hw⟩
  rw [show stochQBellman M γ (π w) (Φ *ᵥ u) = r + γ • (K w *ᵥ (Φ *ᵥ u)) from rfl,
    td_eq_mulVec_sub]
  exact hsol w u

end Linear

end Cslib.Algorithms.Lean.MarkovDecision.SoftPolicyFixedPoint
