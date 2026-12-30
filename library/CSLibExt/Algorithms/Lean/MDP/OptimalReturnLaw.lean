/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.EpsilonHorizon
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyTrajectory
public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.GameTheory.MixedPayoffProductMeasure
public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Optimal laws of the return exist in finite discounted Markov decision processes

In a Markov decision process with finitely many states and actions, real rewards and discount
`0 ≤ γ < 1`, every history-dependent randomized policy `π` started from a state `s₀` gives the
return `G = ∑_t γ^t r(s_t, a_t)` a law `η^π` on the real numbers. An objective `K` of the law of
the return need not be an expectation; the question is whether its supremum over all policies is
attained.

* `exists_optimal_return_law`: it is attained when `K` is upper semicontinuous for the weak
  convergence of probability measures on the laws of the return, and when `K` is continuous
  along the sequences of these laws that converge for the Wasserstein distance of order `1`, for
  instance when `K` is Lipschitz for that distance.

The policies form a compact space, a product of simplices of action laws indexed by the
histories, and the law of the return depends continuously on the policy, because the return is
the uniform limit of the returns of the first `n` steps, which depend on finitely many action
laws.

## References

* [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos
  and W. Dabney, *Optimizing Return Distributions with Distributional Dynamic Programming*,
  Journal of Machine Learning Research 26(185), 1–90, 2025][avilapires2025optimizing] (read:
  Section 4.1, item iii after Theorem 6, p. 12; Theorem 7, p. 13; Section 9.1, p. 43).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset MeasureTheory Filter Topology
open scoped ENNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein (wasserstein)

universe u

variable {S A : Type u}

-- The simplex of probability vectors on finitely many actions is first countable: it embeds
-- in a finite-dimensional space.
private instance instFirstCountableStdSimplex [Finite A] :
    FirstCountableTopology (Convexity.StdSimplex ℝ A) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ A).firstCountableTopology

-- The policies with every action available, as points of a product of simplices.
private abbrev PolicySpace (S A : Type u) := ∀ t, History S A t → Convexity.StdSimplex ℝ A

-- The policy whose action law after the history `h` is the point `x t h` of the simplex.
private noncomputable def toPolicy [Fintype A] (x : PolicySpace S A) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := (x t h).toPMF
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

-- Every policy with every action available is `toPolicy x` for some `x`.
private lemma toPolicy_surjective [Fintype A] :
    Function.Surjective (toPolicy (S := S) (A := A)) := by
  intro π
  refine ⟨fun t h => Convexity.StdSimplex.ofWeights (fun a => (π.actionLaw t h a).toReal)
    (fun a => ENNReal.toReal_nonneg) ((isRowStochastic_ofPMF fun _ : Unit => π.actionLaw t h).2 ()),
    ?_⟩
  cases π with
  | mk actionLaw available_mass =>
    simp only [toPolicy, HistoryPolicy.mk.injEq]
    funext t h
    ext a
    simp only [Convexity.StdSimplex.toPMF_apply]
    exact ENNReal.ofReal_toReal (PMF.apply_ne_top _ a)

-- The law of the first `t` transitions depends continuously on the policy.
private lemma continuous_law [Fintype S] [Fintype A] [DecidableEq S] (M : MDP S A ℝ)
    (hM : M.Stochastic) (s₀ : S) (t : ℕ) (h : History S A t) :
    Continuous fun x : PolicySpace S A => (HistoryPolicy.law M hM (toPolicy x) s₀ t h).toReal := by
  induction t with
  | zero =>
    have : ∀ x : PolicySpace S A, (HistoryPolicy.law M hM (toPolicy x) s₀ 0 h).toReal =
        if h = s₀ then 1 else 0 := fun x => by
      rw [HistoryPolicy.law_toReal_apply, HistoryPolicy.weight, HistoryPolicy.factors,
        History.origin, List.prod_nil, mul_one]
    simp only [this]
    exact continuous_const
  | succ t ih =>
    obtain ⟨h', a, s⟩ := h
    have hrw : ∀ x : PolicySpace S A, (HistoryPolicy.law M hM (toPolicy x) s₀ (t + 1)
        (h', a, s)).toReal = (HistoryPolicy.law M hM (toPolicy x) s₀ t h').toReal *
          (x t h').weights a * M.prob (History.last t h') a s := fun x => by
      rw [HistoryPolicy.law_toReal_apply_succ]
      exact congrArg (fun z => _ * z * _) (Convexity.StdSimplex.toReal_toPMF_apply _ a)
    simp only [hrw]
    refine ((ih h').mul ?_).mul continuous_const
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ a).comp
      ((continuous_apply h').comp (continuous_apply t))

-- The return of the first `t` steps of a trajectory.
private lemma discountedReturn_ofTrajectory (M : MDP S A ℝ) (γ : ℝ) (ω : ℕ → S × A) (t : ℕ) :
    History.discountedReturn M γ t (History.ofTrajectory ω t) =
      ∑ i ∈ range t, γ ^ i * M.reward (ω i).1 (ω i).2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sum_range_succ, ← ih]
    simp only [History.discountedReturn, History.ofTrajectory, History.last_ofTrajectory]

-- A bound on the rewards.
private noncomputable def rewardBound [Fintype S] [Fintype A] (M : MDP S A ℝ) : ℝ :=
  ∑ s, ∑ a, |M.reward s a|

private lemma abs_reward_le [Fintype S] [Fintype A] (M : MDP S A ℝ) (s : S) (a : A) :
    |M.reward s a| ≤ rewardBound M :=
  (single_le_sum (f := fun a => |M.reward s a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans
    (single_le_sum (f := fun s => ∑ a, |M.reward s a|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ s))

-- The discounted rewards of a trajectory are summable.
private lemma summable_discounted [Finite S] [Finite A] (M : MDP S A ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (ω : ℕ → S × A) : Summable fun t => γ ^ t * M.reward (ω t).1 (ω t).2 := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right
    (rewardBound M)) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
  exact mul_le_mul_of_nonneg_left (abs_reward_le M _ _) (pow_nonneg hγ0 t)

-- The return differs from the return of the first `n` steps by at most `γ^n C / (1 - γ)`.
private lemma abs_tsum_sub_sum_le [Fintype S] [Fintype A] (M : MDP S A ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (ω : ℕ → S × A) (n : ℕ) :
    |(∑' t, γ ^ t * M.reward (ω t).1 (ω t).2) - ∑ t ∈ range n, γ ^ t * M.reward (ω t).1 (ω t).2|
      ≤ γ ^ n * (rewardBound M / (1 - γ)) := by
  have hs := summable_discounted M hγ0 hγ1 ω
  rw [← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hsn : Summable fun t => γ ^ (t + n) * M.reward (ω (t + n)).1 (ω (t + n)).2 :=
    (summable_nat_add_iff n).2 hs
  have hg : Summable fun t : ℕ => γ ^ n * rewardBound M * γ ^ t :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left _
  calc |∑' t, γ ^ (t + n) * M.reward (ω (t + n)).1 (ω (t + n)).2|
      ≤ ∑' t, |γ ^ (t + n) * M.reward (ω (t + n)).1 (ω (t + n)).2| := by
        have h1 := norm_tsum_le_tsum_norm hsn.norm
        simp only [Real.norm_eq_abs] at h1
        exact h1
    _ ≤ ∑' t : ℕ, γ ^ n * rewardBound M * γ ^ t := by
        refine hsn.abs.tsum_le_tsum (fun t => ?_) hg
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 _), pow_add]
        calc γ ^ t * γ ^ n * |M.reward (ω (t + n)).1 (ω (t + n)).2|
            ≤ γ ^ t * γ ^ n * rewardBound M := mul_le_mul_of_nonneg_left
              (abs_reward_le M _ _) (mul_nonneg (pow_nonneg hγ0 t) (pow_nonneg hγ0 n))
          _ = γ ^ n * rewardBound M * γ ^ t := by ring
    _ = γ ^ n * (rewardBound M / (1 - γ)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1]
        ring

-- The return is a measurable function of the trajectory.
private lemma measurable_return [Finite S] [Finite A] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A] (M : MDP S A ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Measurable fun ω : ℕ → S × A => ∑' t, γ ^ t * M.reward (ω t).1 (ω t).2 := by
  refine measurable_of_tendsto_metrizable (f := fun n ω =>
    ∑ t ∈ range n, γ ^ t * M.reward (ω t).1 (ω t).2) (fun n => ?_) ?_
  · refine Finset.measurable_sum _ fun t _ => ?_
    exact (measurable_of_countable (fun p : S × A => γ ^ t * M.reward p.1 p.2)).comp
      (measurable_pi_apply t)
  · exact tendsto_pi_nhds.2 fun ω => (summable_discounted M hγ0 hγ1 ω).hasSum.tendsto_sum_nat

section Law

variable [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]

-- The expectation of a bounded Lipschitz function of the return depends continuously on the
-- policy: it is the uniform limit of the expectations of the returns of the first `n` steps.
private lemma continuous_integral_return (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : S) {g : ℝ → ℝ} {C : ℝ} (hC : ∀ x y, dist (g x) (g y) ≤ C)
    {L : NNReal} (hL : LipschitzWith L g) :
    Continuous fun x : PolicySpace S A => ∫ ω, g (∑' t, γ ^ t * M.reward (ω t).1 (ω t).2)
      ∂HistoryPolicy.trajectoryMeasure M hM (toPolicy x) s₀ := by
  classical
  set G : (ℕ → S × A) → ℝ := fun ω => ∑' t, γ ^ t * M.reward (ω t).1 (ω t).2
  set Gn : ℕ → (ℕ → S × A) → ℝ := fun n ω => ∑ t ∈ range n, γ ^ t * M.reward (ω t).1 (ω t).2
  have hGn : ∀ n ω, Gn n ω = History.discountedReturn M γ n (History.ofTrajectory ω n) := fun n ω =>
    (discountedReturn_ofTrajectory M γ ω n).symm
  -- integrability of bounded continuous functions of the returns
  have hbound : ∀ y, |g y| ≤ |g 0| + C := fun y => by
    have := hC y 0
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub (g y) (g 0)]
  have hint : ∀ (μ : Measure (ℕ → S × A)) [IsProbabilityMeasure μ] (F : (ℕ → S × A) → ℝ),
      Measurable F → Integrable (fun ω => g (F ω)) μ := fun μ _ F hF =>
    Integrable.of_bound (hL.continuous.measurable.comp hF).aestronglyMeasurable (|g 0| + C)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbound _)
  have hGmeas : Measurable G := measurable_return M hγ0 hγ1
  have hGnmeas : ∀ n, Measurable (Gn n) := fun n => by
    rw [show Gn n = fun ω => History.discountedReturn M γ n (History.ofTrajectory ω n) from
      funext (hGn n)]
    exact HistoryPolicy.measurable_comp_ofTrajectory n _
  refine TendstoUniformly.continuous (F := fun n x => ∫ ω, g (Gn n ω)
    ∂HistoryPolicy.trajectoryMeasure M hM (toPolicy x) s₀) ?_
    (Frequently.of_forall (f := atTop) fun n => ?_)
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (L : ℝ) * (γ ^ n * (rewardBound M / (1 - γ)))) atTop
        (𝓝 ((L : ℝ) * (0 * (rewardBound M / (1 - γ))))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const _).const_mul _
    rw [zero_mul, mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x
    rw [Real.dist_eq, ← integral_sub (hint _ _ hGmeas) (hint _ _ (hGnmeas n))]
    refine lt_of_le_of_lt ?_ hn
    have h := norm_integral_le_of_norm_le_const
      (μ := HistoryPolicy.trajectoryMeasure M hM (toPolicy x) s₀)
      (f := fun ω => g (G ω) - g (Gn n ω))
      (C := (L : ℝ) * (γ ^ n * (rewardBound M / (1 - γ)))) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          (by rw [Real.dist_eq]; exact abs_tsum_sub_sum_le M hγ0 hγ1 ω n) L.2))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  · simp only [hGn]
    have := fun x : PolicySpace S A => HistoryPolicy.integral_comp_ofTrajectory M hM
      (toPolicy x) s₀ n (fun h => g (History.discountedReturn M γ n h))
    simp only [this]
    exact continuous_finsetSum _ fun h _ => (continuous_law M hM s₀ n h).mul continuous_const

-- The law of the return depends continuously on the policy, for the weak convergence of
-- probability measures.
private lemma continuous_returnLaw (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : S)
    (η : HistoryPolicy (fun _ : S => (Set.univ : Set A)) → ProbabilityMeasure ℝ)
    (hη : ∀ π, (η π : Measure ℝ) = (HistoryPolicy.trajectoryMeasure M hM π s₀).map
      fun ω => ∑' t, γ ^ t * M.reward (ω t).1 (ω t).2) :
    Continuous fun x : PolicySpace S A => η (toPolicy x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun g ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  have hmap : ∀ y : PolicySpace S A, ∫ z, g z ∂(η (toPolicy y) : Measure ℝ) =
      ∫ ω, g (∑' t, γ ^ t * M.reward (ω t).1 (ω t).2)
        ∂HistoryPolicy.trajectoryMeasure M hM (toPolicy y) s₀ := fun y => by
    rw [hη, integral_map (measurable_return M hγ0 hγ1).aemeasurable
      hL.continuous.aestronglyMeasurable]
  simp only [hmap]
  exact (continuous_integral_return M hM hγ0 hγ1 s₀ hC hL).continuousAt

-- Every law of the return gives no mass outside `[-R, R]`, with `R = C / (1 - γ)`.
private lemma returnLaw_compl_Icc (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : S)
    (η : HistoryPolicy (fun _ : S => (Set.univ : Set A)) → ProbabilityMeasure ℝ)
    (hη : ∀ π, (η π : Measure ℝ) = (HistoryPolicy.trajectoryMeasure M hM π s₀).map
      fun ω => ∑' t, γ ^ t * M.reward (ω t).1 (ω t).2) (π) :
    (η π : Measure ℝ) (Set.Icc (-(rewardBound M / (1 - γ))) (rewardBound M / (1 - γ)))ᶜ = 0 := by
  rw [hη, Measure.map_apply (measurable_return M hγ0 hγ1) measurableSet_Icc.compl]
  convert measure_empty (μ := HistoryPolicy.trajectoryMeasure M hM π s₀)
  ext ω
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
    iff_false, not_not]
  have h := abs_tsum_sub_sum_le M hγ0 hγ1 ω 0
  rw [sum_range_zero, sub_zero, pow_zero, one_mul] at h
  exact abs_le.1 h

end Law

/-- **Optimal laws of the return exist.** Let a Markov decision process have finite sets of
states $S$ and actions $A$, with $A$ nonempty, rewards $r(s,a)$ and transition probabilities
$P(s,a,y) \ge 0$ with $\sum_y P(s,a,y) = 1$; let $0 \le \gamma < 1$ and let $s_0$ be an initial
state. A history-dependent randomized policy $\pi$ chooses its action after every finite history
of states and actions with a probability law on $A$; started from $s_0$, it generates a random
trajectory $(s_0, a_0, s_1, a_1, \dots)$, and $\eta^\pi$ denotes the law on the real numbers of
the return $G = \sum_{t \ge 0} \gamma^t r(s_t, a_t)$. Let $K$ be a real function on the
probability measures on the real numbers. Then there is a policy $\pi^*$ with
$K(\eta^\pi) \le K(\eta^{\pi^*})$ for every policy $\pi$ in each of the following cases:

1. $K$ is upper semicontinuous, for the weak convergence of probability measures, on the set of
   the laws $\eta^\pi$;
2. $K(\eta^{\pi_k}) \to K(\eta^\pi)$ for all policies $\pi_k$ and $\pi$ with
   $W_1(\eta^{\pi_k}, \eta^\pi) \to 0$, where $W_1(\mu, \nu)$, the Wasserstein distance of order
   $1$, is the infimum of $\mathbb{E}|X - Y|$ over the pairs of random variables $X$ and $Y$
   with laws $\mu$ and $\nu$; in particular when
   $|K(\eta^\pi) - K(\eta^{\pi'})| \le L\, W_1(\eta^\pi, \eta^{\pi'})$ for all policies.

Source: [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel,
R. Munos and W. Dabney, *Optimizing Return Distributions with Distributional Dynamic
Programming*, Journal of Machine Learning Research 26(185), 1–90,
2025][avilapires2025optimizing] (read: Section 4.1, item iii after Theorem 6, p. 12; Theorem 7,
p. 13; Section 9.1, p. 43), where the existence of an optimal return distribution in the
discounted case is stated as an open question.

Derived here: the theorem, for finitely many states and actions, deterministic scalar rewards,
rewards and transitions that do not depend on a stock, and a fixed initial state. -/
theorem exists_optimal_return_law [Fintype S] [Fintype A] [Nonempty A] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A] (M : MDP S A ℝ)
    (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : S)
    (η : HistoryPolicy (fun _ : S => (Set.univ : Set A)) → ProbabilityMeasure ℝ)
    (hη : ∀ π, (η π : Measure ℝ) = (HistoryPolicy.trajectoryMeasure M hM π s₀).map
      fun ω => ∑' t, γ ^ t * M.reward (ω t).1 (ω t).2) :
    (∀ K : ProbabilityMeasure ℝ → ℝ, UpperSemicontinuousOn K (Set.range η) →
      ∃ π, ∀ π', K (η π') ≤ K (η π)) ∧
    (∀ K : ProbabilityMeasure ℝ → ℝ,
      (∀ (πs : ℕ → HistoryPolicy (fun _ : S => (Set.univ : Set A))) π,
        Tendsto (fun k => wasserstein 1 (η (πs k)) (η π)) atTop (𝓝 0) →
          Tendsto (fun k => K (η (πs k))) atTop (𝓝 (K (η π)))) →
      ∃ π, ∀ π', K (η π') ≤ K (η π)) := by
  set φ : PolicySpace S A → ProbabilityMeasure ℝ := fun x => η (toPolicy x)
  have hφ : Continuous φ := continuous_returnLaw M hM hγ0 hγ1 s₀ η hη
  -- a semicontinuous objective along the policies has a maximum
  have hmax : ∀ K : ProbabilityMeasure ℝ → ℝ, UpperSemicontinuous (K ∘ φ) →
      ∃ π, ∀ π', K (η π') ≤ K (η π) := by
    intro K hK
    have hne : (Set.univ : Set (PolicySpace S A)).Nonempty := by
      obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨fun _ _ => Convexity.StdSimplex.single a, Set.mem_univ _⟩
    obtain ⟨x, -, hx⟩ := (hK.upperSemicontinuousOn Set.univ).exists_isMaxOn hne isCompact_univ
    refine ⟨toPolicy x, fun π' => ?_⟩
    obtain ⟨x', rfl⟩ := toPolicy_surjective π'
    exact hx (Set.mem_univ x')
  refine ⟨fun K hK => hmax K fun x y hy => ?_, fun K hK => hmax K ?_⟩
  · have h1 := hK (φ x) ⟨toPolicy x, rfl⟩ y hy
    have h2 : Tendsto φ (𝓝 x) (𝓝[Set.range η] (φ x)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφ.tendsto x, Eventually.of_forall fun x' => ⟨toPolicy x', rfl⟩⟩
    exact h2.eventually h1
  · -- the policies form a first countable space, where sequences decide continuity
    refine Continuous.upperSemicontinuous (continuous_iff_seqContinuous.2 fun xs x hxs => ?_)
    refine hK (fun k => toPolicy (xs k)) (toPolicy x) ?_
    set R := rewardBound M / (1 - γ)
    have hR : 0 ≤ R := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (by linarith)
    have hweak : Tendsto (fun k => φ (xs k)) atTop (𝓝 (φ x)) := (hφ.tendsto x).comp hxs
    -- on the laws of the return, the first moment is the integral of `min |y| R`
    let m : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun y => min |y| R, by fun_prop⟩ R fun y z => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        rw [abs_le]
        constructor <;> linarith [min_le_right |y| R, min_le_right |z| R,
          le_min (abs_nonneg y) hR, le_min (abs_nonneg z) hR]
    have hmom : ∀ π, ∫⁻ y, edist (0 : ℝ) y ^ (1 : ℝ) ∂(η π : Measure ℝ) =
        ENNReal.ofReal (∫ y, m y ∂(η π : Measure ℝ)) := fun π => by
      have hae : ∀ᵐ y ∂(η π : Measure ℝ), y ∈ Set.Icc (-R) R :=
        (measure_eq_zero_iff_ae_notMem.1 (returnLaw_compl_Icc M hM hγ0 hγ1 s₀ η hη π)).mono
          fun y hy => by simpa using hy
      rw [ofReal_integral_eq_lintegral_ofReal (m.integrable _)
        (ae_of_all _ fun y => le_min (abs_nonneg y) hR)]
      refine lintegral_congr_ae (hae.mono fun y hy => ?_)
      change edist (0 : ℝ) y ^ (1 : ℝ) = ENNReal.ofReal (min |y| R)
      rw [ENNReal.rpow_one, edist_dist, dist_comm, Real.dist_eq, sub_zero,
        min_eq_left (abs_le.2 hy)]
    have hfin : ∀ π, ∫⁻ y, edist (0 : ℝ) y ^ (1 : ℝ) ∂(η π : Measure ℝ) < ∞ := fun π => by
      rw [hmom]
      exact ENNReal.ofReal_lt_top
    refine (MathlibExt.MeasureTheory.WassersteinWanted.tendsto_wasserstein_iff le_rfl 0
      (fun k => η (toPolicy (xs k))) (η (toPolicy x)) (fun k => hfin _) (hfin _)).2
      ⟨hweak, ?_⟩
    simp only [hmom]
    exact ENNReal.tendsto_ofReal
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak m)

end Cslib.Algorithms.Lean.MarkovDecision
