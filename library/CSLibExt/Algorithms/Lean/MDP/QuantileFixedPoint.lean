/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.MaximalWasserstein
public import CSLibExt.Algorithms.Lean.MDP.QuantileProjection
public import CSLibExt.Algorithms.Lean.MDP.RewardTransitionKernel
public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinMixture
public import MathlibExt.Probability.Statistics.WassersteinShiftScaling

/-!
# Quantile dynamic programming

Distributional policy evaluation keeps, for each state–action pair `(x, a)`, a law `η(x, a)` of the
return, and applies the distributional Bellman operator `𝒯^π` (`distBellman`): `(𝒯^π η)(x, a)` is
the law of `R + γ G'`, where `(R, X')` has the joint law `κ.law x a` of the reward and the next
state, the conditional law of `A'` given `(R, X')` is `π(· | X')`, and the conditional law of `G'`
given `(R, X', A')` is `η(X', A')`. Quantile dynamic programming with `N` atoms replaces, after each
update, every law `ν` by its quantile projection `Π_N ν`, the uniform law on the `N` quantiles
`F_ν⁻¹((2i + 1)/(2N))` (`ReturnDistribution.quantileProjection`).

With finite nonempty state and action sets, rewards in `[r₀, r₁]`, `0 ≤ γ < 1`, `N ≥ 1` and `I =
[r₀/(1 - γ), r₁/(1 - γ)]`:

* `wasserstein_quantileProj_le`: a law `ν` carried by `[lo, hi]` satisfies
  `W_1(Π_N ν, ν) ≤ (hi - lo)/(2N)`, and `Π_N ν` is carried by `[lo, hi]`.
* `maximalWasserstein_quantile_le`: for every fixed point `η⋆` of `𝒯^π` carried by `I`, the
  iterates of `Π_N 𝒯^π` from a function carried by `I` approach `η⋆` up to
  `(r₁ - r₀)/(2N(1 - γ)²)` in the maximal Wasserstein distance `d̄_1`; every fixed point of
  `Π_N 𝒯^π` is carried by `I` and within this distance of `η⋆`, and so are its means; and `η⋆`
  is the only fixed point of `𝒯^π` carried by `I`.

The operator `distBellman` uses mixtures of laws `mixture` and convolutions `MallowsMetric.conv`:
`(𝒯^π η)(x, a)` is the mixture, with weights `P(x' | x, a) π(a' | x')`, of the laws `ρ_{x,a,x'} ∗
(S_γ)_# η(x', a')`, where `S_γ(t) = γ t` and `ρ_{x,a,x'}` is the conditional reward law given the
next state `x'` when its transition probability is positive, and the Dirac mass at zero otherwise
(`nextRewardLaw`). Reward and next state may be dependent. The statements are about fixed points of
`𝒯^π`. Existence of a fixed point of `Π_N 𝒯^π` is not formalized.

## Proof outline

* **Projection.** With `U` uniform on `[0, 1]`, `F_ν⁻¹(U)` has the law `ν`
  (`map_cdfQuantile_restrict_Icc`), so `ν` is the mixture, with weights `1/N`, of the laws of
  `F_ν⁻¹(U)` given that `U` lies in the cell `[i/N, (i + 1)/N)`, while `Π_N ν` is the mixture of the
  Dirac masses at the atoms. The Wasserstein distance of two mixtures with common weights is at most
  the average of the distances (`wasserstein_rpow_mixture_le`). Set `G₀ = lo`, `G_N = hi` and `G_i =
  F_ν⁻¹(i/N)` for `0 < i < N`. Almost everywhere on the left half of cell `i` the quantile function
  lies between `G_i` and the atom, and on the right half between the atom and `G_{i+1}`. The cell
  contributes at most `(G_{i+1} - G_i)/(2N)`, and the sum telescopes to `(hi - lo)/(2N)`.
* **Fixed points.** `𝒯^π` maps functions carried by `I` to such functions, and `d̄_1(𝒯^π η, 𝒯^π μ) ≤
  γ d̄_1(η, μ)`, by the mixture bound and the bound `W_1(ρ ∗ (S_γ)_# ν, ρ ∗ (S_γ)_# μ) ≤ γ W_1(ν,
  μ)` (`wasserstein_conv_map_mul_le`). For `η` carried by `I` and a fixed point `η⋆` of `𝒯^π`
  carried by `I`, we have `d̄_1(Π_N 𝒯^π η, η⋆) ≤ d̄_1(Π_N 𝒯^π η, 𝒯^π η) + d̄_1(𝒯^π η, 𝒯^π η⋆) ≤
  (r₁ - r₀)/(2N(1 - γ)) + γ d̄_1(η, η⋆)`, and these distances are finite. A fixed point of `Π_N 𝒯^π`
  has finitely many atoms; the largest, `M`, is a quantile of a law carried by `(-∞, r₁ + γ M]`, so
  `M ≤ r₁/(1 - γ)`, and likewise for the smallest. The means differ by at most `W_1`, by the
  Lipschitz bound `lintegral_le_add_mul_wasserstein_one`.

## References

* M. Rowland, R. Munos, M. G. Azar, Y. Tang, G. Ostrovski, A. Harutyunyan, K. Tuyls, M. G. Bellemare
  and W. Dabney, *An Analysis of Quantile Temporal-Difference Learning*, Journal of Machine Learning
  Research 25 (2024) (arXiv:2301.04462v3), Proposition 19 and Appendices A.5 and A.6 (not read;
  unverified)
* M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*,
  ICML 2017 (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.Probability.Statistics.MallowsMetric
open MathlibExt.Probability.QuantileProjection
open scoped ENNReal NNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.QuantileFixedPoint

open Simplex ReturnDistribution

variable {X A : Type*} [MeasurableSpace X]

/-! ### The distributional Bellman operator -/

/-- **Reward law attached to a next state.** Let $\mathcal X$ be a measurable state space, $\mathcal
A$ an action set and $\mathsf p(\cdot \mid x,a)$ a joint reward and next-state law for each pair
$(x,a)$. Write $P(x' \mid x,a)$ for the kernel's transition weight at $x'$. The law $\rho_{x,a,x'}$
is the kernel's normalized reward law at $x'$ when this weight is positive, and the Dirac mass at
$0$ otherwise. When $\{x'\}$ is measurable and the weight is positive, this is the conditional
reward law given that the next state is $x'$.

Source: introduced here as notation. -/
noncomputable def nextRewardLaw (κ : RewardTransitionKernel X A) (x : X) (a : A) (x' : X) :
    ProbabilityMeasure ℝ :=
  if h : κ.transitionProb x a x' = 0 then ⟨Measure.dirac 0, inferInstance⟩
  else ⟨κ.condRewardLaw x a x', κ.isProbabilityMeasure_condRewardLaw h⟩

/-- **Weight of a next state–action pair.** Let $\mathcal X$ be a measurable state space, $\mathcal
A$ an action set, $P(x' \mid x,a)$ the transition weight at $x'$ of a joint reward and next-state
kernel, and $\pi$ a stochastic policy. The weight of the next pair $(x',a')$ from $(x,a)$ is $P(x'
\mid x,a)\,\pi(a' \mid x')$. For finite state and action sets with measurable state singletons,
these are the next-pair probabilities.

Source: introduced here as notation. -/
noncomputable def pairWeight (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A)
    (x : X) (a : A) (p : X × A) : ℝ≥0 :=
  ⟨κ.transitionProb x a p.1 * π.prob p.1 p.2,
    mul_nonneg (κ.transitionProb_nonneg x a p.1) (π.prob_nonneg p.1 p.2)⟩

/-- **For finite state and action sets with measurable state singletons, the probabilities of the
next state–action pairs sum to one.** Let $\mathcal X$ and $\mathcal A$ be finite sets of states and
actions, the states with measurable singletons, and for each pair $(x, a)$ let $\mathsf p(\cdot \mid
x, a)$ be a joint law of the reward and the next state, with transition probabilities $P(x' \mid x,
a)$, and let $\pi$ be a stochastic policy. Then $\sum_{(x', a')} P(x' \mid x, a)\, \pi(a' \mid x') =
1$ for every pair $(x, a)$.

Source: derived here. -/
theorem sum_pairWeight [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) (x : X) (a : A) :
    ∑ p, pairWeight κ π x a p = 1 := by
  apply NNReal.eq
  rw [NNReal.coe_sum, NNReal.coe_one, Fintype.sum_prod_type]
  change ∑ x', ∑ a', κ.transitionProb x a x' * π.prob x' a' = 1
  simp only [← Finset.mul_sum, π.sum_prob, mul_one]
  exact (κ.transitionProb_stochastic (fun _ _ ↦ 0)).2 x a

/-- **Distributional Bellman operator of a policy.** Let $\mathcal X$ and $\mathcal A$ be finite
sets of states and actions, the states with measurable singletons, and for each pair $(x, a)$ let
$\mathsf p(\cdot \mid x, a)$ be a joint law of the reward and the next state, with transition
probabilities $P(x' \mid x, a)$, let $\pi$ be a stochastic policy and $\gamma$ a real number. For a
family $\eta$ of Borel probability measures on $\mathbb R$ indexed by the pairs, $$(\mathcal T^\pi
\eta)(x, a) = \sum_{(x', a')} P(x' \mid x, a)\, \pi(a' \mid x')\, \rho_{x, a, x'} * (S_\gamma)_\#
\eta(x', a'),$$ where $\rho_{x, a, x'}$ is the conditional law of the reward given the next state
$x'$ (the Dirac mass at $0$ when $P(x' \mid x, a) = 0$), $*$ is the convolution and $S_\gamma(t) =
\gamma t$. In probabilistic terms it is the law of $R + \gamma G'$, where $(R,X')$ has the law
$\mathsf p(\cdot \mid x,a)$, the conditional law of $A'$ given $(R,X')$ is $\pi(\cdot \mid X')$, and
the conditional law of $G'$ given $(R,X',A')$ is $\eta(X',A')$.

Source: the distributional Bellman operator of M. G. Bellemare, W. Dabney and R. Munos, *A
Distributional Perspective on Reinforcement Learning*, ICML 2017 (not read; unverified), written in
the form of a mixture of convolutions. -/
noncomputable def distBellman [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) (γ : ℝ)
    (η : ReturnDistribution X A) : ReturnDistribution X A :=
  fun x a ↦ mixture (pairWeight κ π x a) (sum_pairWeight κ π x a)
    fun p ↦ conv (nextRewardLaw κ x a p.1) ((η p.1 p.2).map (γ * ·))

/-- **Family of laws carried by an interval.** A family $\eta$ of Borel probability measures on
$\mathbb R$ indexed by the state–action pairs is carried by the interval $[lo, hi]$ when every law
$\eta(x, a)$ gives $[lo, hi]$ the probability $1$.

Source: introduced here. -/
def IsCarriedBy (η : ReturnDistribution X A) (lo hi : ℝ) : Prop :=
  ∀ x a, ∀ᵐ t ∂(η x a : Measure ℝ), t ∈ Icc lo hi

/-! ### Laws carried by an interval -/

-- A convolution `ρ ∗ (S_γ)_# ν` with `ρ` carried by `[r₀, r₁]`, `ν` by `[lo, hi]` and `γ ≥ 0` is
-- carried by `[r₀ + γ lo, r₁ + γ hi]`.
private theorem ae_conv_mem {ρ ν : ProbabilityMeasure ℝ} {r₀ r₁ lo hi γ : ℝ} (hγ : 0 ≤ γ)
    (hρ : ∀ᵐ t ∂(ρ : Measure ℝ), t ∈ Icc r₀ r₁) (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) :
    ∀ᵐ t ∂(conv ρ (ν.map (γ * ·)) : Measure ℝ), t ∈ Icc (r₀ + γ * lo) (r₁ + γ * hi) := by
  have hmap : ∀ᵐ t ∂((ν.map (γ * ·) : ProbabilityMeasure ℝ) : Measure ℝ),
      t ∈ Icc (γ * lo) (γ * hi) := by
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff (p := fun t ↦ t ∈ Icc (γ * lo) (γ * hi))
      (measurable_const_mul γ).aemeasurable measurableSet_Icc]
    filter_upwards [hν] with t ht
    exact ⟨mul_le_mul_of_nonneg_left ht.1 hγ, mul_le_mul_of_nonneg_left ht.2 hγ⟩
  change ∀ᵐ t ∂(Measure.map (fun z : ℝ × ℝ ↦ z.1 + z.2)
    ((ρ : Measure ℝ).prod ((ν.map (γ * ·) : ProbabilityMeasure ℝ) : Measure ℝ))),
      t ∈ Icc (r₀ + γ * lo) (r₁ + γ * hi)
  rw [ae_map_iff (p := fun t ↦ t ∈ Icc (r₀ + γ * lo) (r₁ + γ * hi))
    measurable_add.aemeasurable measurableSet_Icc]
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ∈ Icc (r₀ + γ * lo) (r₁ + γ * hi)} :=
    measurable_add measurableSet_Icc
  rw [Measure.ae_prod_iff_ae_ae hs]
  filter_upwards [hρ] with u hu
  filter_upwards [hmap] with v hv
  exact ⟨add_le_add hu.1 hv.1, add_le_add hu.2 hv.2⟩

-- A mixture whose components with positive weight are carried by a set is carried by it.
private theorem ae_mixture_mem {ι : Type*} [Fintype ι] {w : ι → ℝ≥0} {hw : ∑ i, w i = 1}
    {ν : ι → ProbabilityMeasure ℝ} {S : Set ℝ}
    (h : ∀ i, w i ≠ 0 → ∀ᵐ t ∂(ν i : Measure ℝ), t ∈ S) :
    ∀ᵐ t ∂(mixture w hw ν : Measure ℝ), t ∈ S := by
  rw [ae_iff, toMeasure_mixture, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_apply]
  by_cases hi : w i = 0
  · simp [hi]
  · rw [ae_iff.1 (h i hi), smul_zero]

-- The reward law given a next state of positive probability is carried by `[r₀, r₁]`.
private theorem ae_nextRewardLaw_mem (κ : RewardTransitionKernel X A) {r₀ r₁ : ℝ}
    (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc r₀ r₁) (x : X) (a : A) (x' : X) :
    ∀ᵐ t ∂(nextRewardLaw κ x a x' : Measure ℝ), t ∈ Icc r₀ r₁ ∨ κ.transitionProb x a x' = 0 := by
  by_cases h : κ.transitionProb x a x' = 0
  · exact Filter.Eventually.of_forall fun _ ↦ Or.inr h
  · simp only [nextRewardLaw, h, ↓reduceDIte, or_false]
    change ∀ᵐ t ∂(((κ.law x a)[|Prod.snd ⁻¹' {x'}]).fst), t ∈ Icc r₀ r₁
    rw [Measure.fst, ae_map_iff (p := fun t ↦ t ∈ Icc r₀ r₁) measurable_fst.aemeasurable
      measurableSet_Icc]
    exact cond_absolutelyContinuous.ae_le (hr x a)

-- The Bellman operator maps a return-distribution function carried by `[lo, hi]` to one carried
-- by `[r₀ + γ lo, r₁ + γ hi]`.
private theorem isCarriedBy_distBellman_of [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) {γ r₀ r₁ lo hi : ℝ}
    (hγ0 : 0 ≤ γ) (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc r₀ r₁)
    {η : ReturnDistribution X A} (hη : IsCarriedBy η lo hi) :
    IsCarriedBy (distBellman κ π γ η) (r₀ + γ * lo) (r₁ + γ * hi) := by
  intro x a
  refine ae_mixture_mem fun p hp ↦ ?_
  have hP : κ.transitionProb x a p.1 ≠ 0 := by
    intro h0
    apply hp
    apply NNReal.eq
    change κ.transitionProb x a p.1 * π.prob p.1 p.2 = 0
    rw [h0, zero_mul]
  have hρ : ∀ᵐ t ∂(nextRewardLaw κ x a p.1 : Measure ℝ), t ∈ Icc r₀ r₁ := by
    filter_upwards [ae_nextRewardLaw_mem κ hr x a p.1] with t ht
    exact ht.resolve_right hP
  exact ae_conv_mem hγ0 hρ (hη p.1 p.2)

/-- **The distributional Bellman operator keeps the interval of the returns.** Let $\mathcal X$ and
$\mathcal A$ be finite sets of states and actions, the states with measurable singletons, and for
each pair $(x, a)$ let $\mathsf p(\cdot \mid x, a)$ be a joint law of the reward and the next state,
with transition probabilities $P(x' \mid x, a)$, under which the reward lies in $[r_0, r_1]$ almost
surely, let $\pi$ be a stochastic policy and $0 \le \gamma < 1$. If every law of a family $\eta$
gives the interval $I = [r_0/(1 - \gamma), r_1/(1 - \gamma)]$ the probability $1$, so does every law
of $\mathcal T^\pi \eta$, the image of $\eta$ by the distributional Bellman operator.

Source: derived here. -/
theorem isCarriedBy_distBellman [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) {γ r₀ r₁ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc r₀ r₁)
    {η : ReturnDistribution X A} (hη : IsCarriedBy η (r₀ / (1 - γ)) (r₁ / (1 - γ))) :
    IsCarriedBy (distBellman κ π γ η) (r₀ / (1 - γ)) (r₁ / (1 - γ)) := by
  have h := isCarriedBy_distBellman_of κ π hγ0 hr hη
  have h1γ : 0 < 1 - γ := by linarith
  have e0 : r₀ + γ * (r₀ / (1 - γ)) = r₀ / (1 - γ) := by field_simp; ring
  have e1 : r₁ + γ * (r₁ / (1 - γ)) = r₁ / (1 - γ) := by field_simp; ring
  rw [e0, e1] at h
  exact h

/-! ### The Wasserstein distance between laws carried by an interval -/

omit [MeasurableSpace X] in
-- Two laws carried by `[lo, hi]` are at distance at most `hi - lo`.
private theorem wasserstein_le_of_ae_mem {ν μ : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ Icc lo hi) :
    wasserstein 1 ν μ ≤ ENNReal.ofReal (hi - lo) := by
  refine (wasserstein_le_of_isCoupling zero_le_one (isCoupling_prod ν μ)).trans ?_
  rw [div_one, ENNReal.rpow_one, ProbabilityMeasure.toMeasure_prod]
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 ∈ Icc lo hi ∧ z.2 ∈ Icc lo hi} :=
    (measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc)
  have hz : ∀ᵐ z ∂(ν : Measure ℝ).prod (μ : Measure ℝ), z.1 ∈ Icc lo hi ∧ z.2 ∈ Icc lo hi := by
    rw [Measure.ae_prod_iff_ae_ae hs]
    filter_upwards [hν] with u hu
    filter_upwards [hμ] with v hv
    exact ⟨hu, hv⟩
  calc ∫⁻ z, edist z.1 z.2 ^ (1 : ℝ) ∂(ν : Measure ℝ).prod (μ : Measure ℝ)
      ≤ ∫⁻ _, ENNReal.ofReal (hi - lo) ∂(ν : Measure ℝ).prod (μ : Measure ℝ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hz] with z hz
        rw [ENNReal.rpow_one, edist_dist, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨?_, ?_⟩) <;>
          linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    _ = ENNReal.ofReal (hi - lo) := by simp

omit [MeasurableSpace X] in
private theorem maximalWasserstein_le_of_isCarriedBy {η μ : ReturnDistribution X A} {lo hi : ℝ}
    (hη : IsCarriedBy η lo hi) (hμ : IsCarriedBy μ lo hi) :
    maximalWasserstein 1 η μ ≤ ENNReal.ofReal (hi - lo) :=
  iSup₂_le fun x a ↦ wasserstein_le_of_ae_mem (hη x a) (hμ x a)

-- The Bellman operator contracts the maximal `W_1` distance by `γ`.
private theorem maximalWasserstein_distBellman_le [Fintype X] [Fintype A]
    [MeasurableSingletonClass X] (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (η μ : ReturnDistribution X A) :
    maximalWasserstein 1 (distBellman κ π γ η) (distBellman κ π γ μ) ≤
      ENNReal.ofReal γ * maximalWasserstein 1 η μ := by
  refine iSup₂_le fun x a ↦ ?_
  have h := wasserstein_rpow_mixture_le one_pos (pairWeight κ π x a) (sum_pairWeight κ π x a)
    (fun p ↦ conv (nextRewardLaw κ x a p.1) ((η p.1 p.2).map (γ * ·)))
    (fun p ↦ conv (nextRewardLaw κ x a p.1) ((μ p.1 p.2).map (γ * ·)))
  simp only [ENNReal.rpow_one] at h
  refine h.trans ?_
  calc ∑ p, (pairWeight κ π x a p : ℝ≥0∞) *
        wasserstein 1 (conv (nextRewardLaw κ x a p.1) ((η p.1 p.2).map (γ * ·)))
          (conv (nextRewardLaw κ x a p.1) ((μ p.1 p.2).map (γ * ·)))
      ≤ ∑ p, (pairWeight κ π x a p : ℝ≥0∞) * (ENNReal.ofReal γ * maximalWasserstein 1 η μ) := by
        gcongr with p
        refine (wasserstein_conv_map_mul_le le_rfl γ _ _ _).trans ?_
        rw [abs_of_nonneg hγ0]
        gcongr
        exact wasserstein_le_maximalWasserstein 1 η μ p.1 p.2
    _ = ENNReal.ofReal γ * maximalWasserstein 1 η μ := by
        rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, sum_pairWeight, ENNReal.coe_one,
          one_mul]

/-! ### The quantile projection of a law carried by an interval -/

-- The quantile function of a law carried by `[lo, hi]` takes values in `[lo, hi]` on `(0, 1)`.
private theorem cdfQuantile_mem_Icc {ν : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile (ν : Measure ℝ) u ∈ Icc lo hi := by
  have hc : (ν : Measure ℝ) (Icc lo hi)ᶜ = 0 := by
    rw [ae_iff] at hν
    simpa [Set.compl_def] using hν
  constructor
  · by_contra hlt
    push Not at hlt
    have h1 := (cdfQuantile_le_iff (ν : Measure ℝ) hu).1 le_rfl
    have h0 : (ν : Measure ℝ) (Iic (cdfQuantile (ν : Measure ℝ) u)) = 0 :=
      measure_mono_null (fun t ht ↦ by
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]
        exact Or.inl (lt_of_le_of_lt (mem_Iic.1 ht) hlt)) hc
    rw [cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero] at h1
    linarith [hu.1]
  · refine (cdfQuantile_le_iff (ν : Measure ℝ) hu).2 ?_
    have h1 : (ν : Measure ℝ) (Iic hi)ᶜ = 0 :=
      measure_mono_null (fun t ht ↦ by
        simp only [mem_compl_iff, mem_Iic, not_le] at ht
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]
        exact Or.inr ht) hc
    have h2 : (ν : Measure ℝ) (Iic hi) = 1 := by
      rw [← prob_compl_eq_zero_iff measurableSet_Iic]
      exact h1
    rw [cdf_eq_real, measureReal_def, h2, ENNReal.toReal_one]
    exact hu.2.le

-- A quantile projection whose atoms lie in `[lo, hi]` is carried by `[lo, hi]`.
private theorem ae_quantileProj_mem_of_atoms (N : ℕ) [NeZero N] {ν : ProbabilityMeasure ℝ}
    {lo hi : ℝ}
    (hθ : ∀ i : Fin N, cdfQuantile (ν : Measure ℝ) ((2 * (i : ℝ) + 1) / (2 * N)) ∈ Icc lo hi) :
    ∀ᵐ t ∂(quantileProj N ν : Measure ℝ), t ∈ Icc lo hi := by
  rw [ae_iff, quantileProj_eq, coe_quantileDistribution, smul_apply, FunLike.coe_sum,
    Finset.sum_apply]
  have hs : MeasurableSet {t : ℝ | t ∉ Icc lo hi} := measurableSet_Icc.compl
  refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_))
  rw [Measure.dirac_apply' _ hs]
  refine Set.indicator_of_notMem ?_ _
  simp only [Set.mem_ofPred_eq, not_not]
  exact hθ i

-- The quantile projection of a law carried by `[lo, hi]` is carried by `[lo, hi]`.
private theorem ae_quantileProj_mem (N : ℕ) [NeZero N] {ν : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) :
    ∀ᵐ t ∂(quantileProj N ν : Measure ℝ), t ∈ Icc lo hi :=
  ae_quantileProj_mem_of_atoms N fun i ↦ cdfQuantile_mem_Icc hν (quantileMidpoint_mem_Ioo i)

/-! ### The distance of a law to its quantile projection -/

section Projection

variable {N : ℕ} [NeZero N]

-- The cell `[i/N, (i+1)/N)` of the uniform grid of `[0, 1)`.
private noncomputable def cell (N : ℕ) (i : Fin N) : Set ℝ := Ico ((i : ℝ) / N) ((i + 1) / N)

private theorem cast_pos_N : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

private theorem iUnion_cell : ⋃ i : Fin N, cell N i = Ico (0 : ℝ) 1 := by
  have hN := cast_pos_N (N := N)
  ext u
  simp only [cell, mem_iUnion, mem_Ico]
  constructor
  · rintro ⟨i, h1, h2⟩
    have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
    rw [div_le_one hN]
    exact hi
  · rintro ⟨h0, h1⟩
    have hN0 : 0 ≤ u * N := by positivity
    have hlt : ⌊u * N⌋₊ < N := by
      rw [Nat.floor_lt hN0]
      nlinarith
    refine ⟨⟨⌊u * N⌋₊, hlt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hN]
      exact Nat.floor_le hN0
    · rw [lt_div_iff₀ hN]
      exact Nat.lt_floor_add_one _

private theorem pairwise_disjoint_cell : Pairwise (Function.onFun Disjoint (cell N)) := by
  have hN := cast_pos_N (N := N)
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have : ((i : ℝ) + 1) / N ≤ j / N := div_le_div_of_nonneg_right h' hN.le
    linarith
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    have : ((j : ℝ) + 1) / N ≤ i / N := div_le_div_of_nonneg_right h' hN.le
    linarith

omit [NeZero N] in
private theorem volume_cell (i : Fin N) : volume (cell N i) = ENNReal.ofReal (1 / N) := by
  rw [cell, Real.volume_Ico]
  congr 1
  ring

private theorem restrict_Icc_eq_sum :
    volume.restrict (Icc (0 : ℝ) 1) = ∑ i : Fin N, volume.restrict (cell N i) := by
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc, ← iUnion_cell (N := N),
    Measure.restrict_iUnion (pairwise_disjoint_cell (N := N)) fun _ ↦ measurableSet_Ico,
    Measure.sum_fintype]

-- The law of `Q_ν(U)` given that the uniform variable `U` lies in the cell `i`.
private noncomputable def cellLaw (N : ℕ) [NeZero N] (ν : ProbabilityMeasure ℝ) (i : Fin N) :
    ProbabilityMeasure ℝ :=
  ⟨(N : ℝ≥0∞) • (volume.restrict (cell N i)).map (cdfQuantile (ν : Measure ℝ)), ⟨by
    rw [smul_apply, Measure.map_apply (measurable_cdfQuantile _) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, volume_cell, smul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      mul_one_div_cancel cast_pos_N.ne', ENNReal.ofReal_one]⟩⟩

private theorem sum_inv_N : ∑ _i : Fin N, (N : ℝ≥0)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast NeZero.ne N)

private theorem eq_mixture_cellLaw (ν : ProbabilityMeasure ℝ) :
    ν = mixture (fun _ : Fin N ↦ (N : ℝ≥0)⁻¹) (sum_inv_N (N := N)) (cellLaw N ν) := by
  apply Subtype.ext
  change (ν : Measure ℝ) = ∑ i, ((N : ℝ≥0)⁻¹ : ℝ≥0) • (cellLaw N ν i : Measure ℝ)
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : ∀ i, ((N : ℝ≥0)⁻¹ : ℝ≥0) • (cellLaw N ν i : Measure ℝ) =
      (volume.restrict (cell N i)).map (cdfQuantile (ν : Measure ℝ)) := fun i ↦ by
    change ((N : ℝ≥0)⁻¹ : ℝ≥0) • ((N : ℝ≥0∞) • _) = _
    rw [← smul_assoc]
    have : ((N : ℝ≥0)⁻¹ : ℝ≥0) • (N : ℝ≥0∞) = 1 := by
      rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (by exact_mod_cast NeZero.ne N),
        ENNReal.coe_natCast, ENNReal.inv_mul_cancel hN (ENNReal.natCast_ne_top N)]
    rw [this, one_smul]
  simp only [h1]
  conv_lhs => rw [← map_cdfQuantile_restrict_Icc (ν : Measure ℝ), restrict_Icc_eq_sum (N := N),
    ← Measure.sum_fintype, Measure.map_sum (measurable_cdfQuantile _).aemeasurable,
    Measure.sum_fintype]

private theorem quantileProj_eq_mixture (ν : ProbabilityMeasure ℝ) :
    quantileProj N ν = mixture (fun _ : Fin N ↦ (N : ℝ≥0)⁻¹) (sum_inv_N (N := N))
      (fun i ↦ ⟨Measure.dirac (cdfQuantile (ν : Measure ℝ) ((2 * (i : ℝ) + 1) / (2 * N))),
        inferInstance⟩) := by
  apply Subtype.ext
  change (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac _ =
    ∑ i : Fin N, ((N : ℝ≥0)⁻¹ : ℝ≥0) • Measure.dirac _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.smul_def, ENNReal.coe_inv (by exact_mod_cast NeZero.ne N), ENNReal.coe_natCast]


-- The values of the quantile function on the grid: `lo` at `0`, `Q_ν(j/N)` for `0 < j < N` and
-- `hi` at `N`.
private noncomputable def gridValue (N : ℕ) (ν : ProbabilityMeasure ℝ) (lo hi : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then lo else if j < N then cdfQuantile (ν : Measure ℝ) (j / N) else hi

private theorem gridValue_le_cdfQuantile {ν : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) {i : ℕ} (hiN : i < N) {u : ℝ}
    (hiu : (i : ℝ) / N ≤ u) (hu : u ∈ Ioo (0 : ℝ) 1) :
    gridValue N ν lo hi i ≤ cdfQuantile (ν : Measure ℝ) u := by
  unfold gridValue
  split_ifs with h0
  · exact (cdfQuantile_mem_Icc hν hu).1
  · have hN := cast_pos_N (N := N)
    have hi0 : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hiN' : (i : ℝ) < N := by exact_mod_cast hiN
    refine cdfQuantile_monoOn _ ⟨by positivity, ?_⟩ hu hiu
    rw [div_lt_one hN]
    exact hiN'

private theorem cdfQuantile_le_gridValue {ν : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) {i : ℕ} {u : ℝ}
    (hiu : u ≤ ((i : ℝ) + 1) / N) (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdfQuantile (ν : Measure ℝ) u ≤ gridValue N ν lo hi (i + 1) := by
  unfold gridValue
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  split_ifs with h1
  · have hN := cast_pos_N (N := N)
    have hiN : (i : ℝ) + 1 < N := by exact_mod_cast h1
    refine cdfQuantile_monoOn _ hu ⟨by positivity, ?_⟩ (by push_cast; exact hiu)
    rw [div_lt_one hN]
    push_cast
    exact hiN
  · exact (cdfQuantile_mem_Icc hν hu).2

-- On the cell `i`, the distance from `Q_ν(u)` to the atom `Q_ν((2i+1)/(2N))` integrates to at
-- most the grid increment divided by `2N`.
private theorem lintegral_cell_le {ν : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) (i : Fin N) :
    ∫⁻ u in cell N i, edist (cdfQuantile (ν : Measure ℝ) ((2 * (i : ℝ) + 1) / (2 * N)))
        (cdfQuantile (ν : Measure ℝ) u) ≤
      ENNReal.ofReal ((gridValue N ν lo hi (i + 1) - gridValue N ν lo hi i) / (2 * N)) := by
  have hN := cast_pos_N (N := N)
  set Q := cdfQuantile (ν : Measure ℝ)
  set m := (2 * (i : ℝ) + 1) / (2 * N)
  set θ := Q m
  have hm : m ∈ Ioo (0 : ℝ) 1 := quantileMidpoint_mem_Ioo i
  have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have e1 : m - (i : ℝ) / N = 1 / (2 * N) := by simp only [m]; field_simp; ring
  have e2 : ((i : ℝ) + 1) / N - m = 1 / (2 * N) := by simp only [m]; field_simp; ring
  have hpos : (0 : ℝ) < 1 / (2 * N) := by positivity
  have h1 : (i : ℝ) / N ≤ m := by linarith
  have h2 : m ≤ ((i : ℝ) + 1) / N := by linarith
  have hG1 : gridValue N ν lo hi i ≤ θ := gridValue_le_cdfQuantile hν i.isLt h1 hm
  have hG2 : θ ≤ gridValue N ν lo hi (i + 1) := cdfQuantile_le_gridValue hν h2 hm
  have hsplit : cell N i = Ico ((i : ℝ) / N) m ∪ Ico m (((i : ℝ) + 1) / N) :=
    (Ico_union_Ico_eq_Ico h1 h2).symm
  rw [hsplit, lintegral_union measurableSet_Ico Ico_disjoint_Ico_same]
  have hL : ∫⁻ u in Ico ((i : ℝ) / N) m, edist θ (Q u) ≤
      ENNReal.ofReal (θ - gridValue N ν lo hi i) * ENNReal.ofReal (1 / (2 * N)) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ico]
    calc ∫⁻ u in Ioo ((i : ℝ) / N) m, edist θ (Q u)
        ≤ ∫⁻ _ in Ioo ((i : ℝ) / N) m, ENNReal.ofReal (θ - gridValue N ν lo hi i) := by
          refine setLIntegral_mono measurable_const fun u hu ↦ ?_
          have hu01 : u ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_lt (by positivity) hu.1, hu.2.trans hm.2⟩
          have hq1 : Q u ≤ θ := cdfQuantile_monoOn _ hu01 hm hu.2.le
          have hq2 := gridValue_le_cdfQuantile hν i.isLt hu.1.le hu01
          rw [edist_dist, Real.dist_eq]
          refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩) <;> linarith
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, e1]
  have hR : ∫⁻ u in Ico m (((i : ℝ) + 1) / N), edist θ (Q u) ≤
      ENNReal.ofReal (gridValue N ν lo hi (i + 1) - θ) * ENNReal.ofReal (1 / (2 * N)) := by
    calc ∫⁻ u in Ico m (((i : ℝ) + 1) / N), edist θ (Q u)
        ≤ ∫⁻ _ in Ico m (((i : ℝ) + 1) / N), ENNReal.ofReal (gridValue N ν lo hi (i + 1) - θ) := by
          refine setLIntegral_mono measurable_const fun u hu ↦ ?_
          have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hm.1 hu.1,
            lt_of_lt_of_le hu.2 (by rw [div_le_one hN]; exact hiN)⟩
          have hq1 : θ ≤ Q u := cdfQuantile_monoOn _ hm hu01 hu.1
          have hq2 := cdfQuantile_le_gridValue hν hu.2.le hu01
          rw [edist_dist, Real.dist_eq]
          refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩) <;> linarith
      _ = _ := by rw [setLIntegral_const, Real.volume_Ico, e2]
  calc _ ≤ ENNReal.ofReal (θ - gridValue N ν lo hi i) * ENNReal.ofReal (1 / (2 * N)) +
        ENNReal.ofReal (gridValue N ν lo hi (i + 1) - θ) * ENNReal.ofReal (1 / (2 * N)) :=
        add_le_add hL hR
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1
        ring

-- The distance from a Dirac mass to the law on the cell `i`.
private theorem wasserstein_dirac_cellLaw_le (ν : ProbabilityMeasure ℝ) (i : Fin N) (θ : ℝ) :
    wasserstein 1 ⟨Measure.dirac θ, inferInstance⟩ (cellLaw N ν i) ≤
      (N : ℝ≥0∞) * ∫⁻ u in cell N i, edist θ (cdfQuantile (ν : Measure ℝ) u) := by
  refine (wasserstein_le_of_isCoupling zero_le_one (isCoupling_prod _ _)).trans ?_
  rw [div_one, ENNReal.rpow_one]
  change ∫⁻ z, edist z.1 z.2 ^ (1 : ℝ) ∂(Measure.dirac θ).prod
    ((N : ℝ≥0∞) • (volume.restrict (cell N i)).map (cdfQuantile (ν : Measure ℝ))) ≤ _
  simp only [ENNReal.rpow_one]
  rw [Measure.dirac_prod, lintegral_map measurable_edist (measurable_prodMk_left),
    lintegral_smul_measure]
  dsimp only
  rw [lintegral_map (f := fun t ↦ edist θ t) (measurable_const.edist measurable_id)
      (measurable_cdfQuantile _), smul_eq_mul]

private theorem wasserstein_quantileProj_le_aux {ν : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) :
    wasserstein 1 (quantileProj N ν) ν ≤ ENNReal.ofReal ((hi - lo) / (2 * N)) := by
  have hN := cast_pos_N (N := N)
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := wasserstein_rpow_mixture_le one_pos (fun _ : Fin N ↦ (N : ℝ≥0)⁻¹)
    (sum_inv_N (N := N))
    (fun i ↦ ⟨Measure.dirac (cdfQuantile (ν : Measure ℝ) ((2 * (i : ℝ) + 1) / (2 * N))),
      inferInstance⟩) (cellLaw N ν)
  rw [← quantileProj_eq_mixture, ← eq_mixture_cellLaw] at h
  simp only [ENNReal.rpow_one] at h
  set G := gridValue N ν lo hi
  have hc : ∀ i : Fin N, 0 ≤ (G (i + 1) - G i) / (2 * N) := fun i ↦ by
    have hm := quantileMidpoint_mem_Ioo i
    have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have e1 : (i : ℝ) / N ≤ (2 * (i : ℝ) + 1) / (2 * N) := by
      rw [div_le_div_iff₀ hN (by positivity)]
      nlinarith
    have e2 : (2 * (i : ℝ) + 1) / (2 * N) ≤ ((i : ℝ) + 1) / N := by
      rw [div_le_div_iff₀ (by positivity) hN]
      nlinarith
    have h3 : G i ≤ G (i + 1) := (gridValue_le_cdfQuantile hν i.isLt e1 hm).trans
      (cdfQuantile_le_gridValue hν e2 hm)
    exact div_nonneg (by linarith) (by positivity)
  calc wasserstein 1 (quantileProj N ν) ν
      ≤ ∑ i : Fin N, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
          wasserstein 1 ⟨Measure.dirac (cdfQuantile (ν : Measure ℝ)
            ((2 * (i : ℝ) + 1) / (2 * N))), inferInstance⟩ (cellLaw N ν i) := h
    _ ≤ ∑ i : Fin N, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
          ((N : ℝ≥0∞) * ENNReal.ofReal ((G (i + 1) - G i) / (2 * N))) := by
        gcongr with i
        refine (wasserstein_dirac_cellLaw_le ν i _).trans ?_
        gcongr
        exact lintegral_cell_le hν i
    _ = ∑ i : Fin N, ENNReal.ofReal ((G (i + 1) - G i) / (2 * N)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ENNReal.coe_inv (by exact_mod_cast NeZero.ne N), ENNReal.coe_natCast,
          ENNReal.inv_mul_cancel hN0 (ENNReal.natCast_ne_top N), one_mul]
    _ = ENNReal.ofReal ((hi - lo) / (2 * N)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hc i, ← Finset.sum_div]
        congr 2
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ G (j + 1) - G j) N, Finset.sum_range_sub G N]
        simp only [G, gridValue, NeZero.ne N, lt_irrefl, ↓reduceIte]

end Projection

/-- **The distance of a law to its quantile projection.** Let $N \ge 1$ and let $\nu$ be a Borel
probability measure on $\mathbb{R}$ carried by an interval $[a, b]$: $\nu([a, b]) = 1$. For $0 < u <
1$ let $F_\nu^{-1}(u) = \inf\{x : u \le \nu((-\infty, x])\}$. The quantile projection is $\Pi_N
\nu = \frac1N \sum_{i=0}^{N-1} \delta_{F_\nu^{-1}((2i+1)/(2N))}$, the uniform law on its $N$
quantiles counted with multiplicity. Then $\Pi_N \nu$ is carried by $[a, b]$, and $$W_1(\Pi_N \nu,
\nu) \le \frac{b - a}{2N},$$ where $W_1$ is the Wasserstein distance of order $1$.

Source: the distance estimate, for laws carried by an interval, is the projection bound stated in
the proof of Proposition 19 of M. Rowland, R. Munos, M. G. Azar, Y. Tang, G. Ostrovski, A.
Harutyunyan, K. Tuyls, M. G. Bellemare and W. Dabney, *An Analysis of Quantile Temporal-Difference
Learning*, Journal of Machine Learning Research 25 (2024) (arXiv:2301.04462v3), Appendix A.5, pp.
39–40 (not read; unverified). Derived here: that $\Pi_N \nu$ is carried by $[a, b]$, with its
proof. -/
theorem wasserstein_quantileProj_le (N : ℕ) [NeZero N] {ν : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) :
    wasserstein 1 (quantileProj N ν) ν ≤ ENNReal.ofReal ((hi - lo) / (2 * N)) ∧
      ∀ᵐ t ∂(quantileProj N ν : Measure ℝ), t ∈ Icc lo hi :=
  ⟨wasserstein_quantileProj_le_aux hν, ae_quantileProj_mem N hν⟩

/-! ### Means of laws carried by an interval -/

omit [MeasurableSpace X] in
-- The mean of a law carried by `[lo, hi]` minus `lo` is the integral of `ofReal (t - lo)`.
private theorem lintegral_ofReal_sub_eq {μ : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ Icc lo hi) :
    ∫⁻ t, ENNReal.ofReal (t - lo) ∂(μ : Measure ℝ) =
      ENNReal.ofReal (∫ t, t ∂(μ : Measure ℝ) - lo) := by
  have hint : Integrable (fun t : ℝ ↦ t) (μ : Measure ℝ) := by
    refine Integrable.mono' (integrable_const (|lo| + |hi|)) aestronglyMeasurable_id ?_
    filter_upwards [hμ] with t ht
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le lo, le_abs_self hi, abs_nonneg lo, abs_nonneg hi,
      ht.1, ht.2]
  have h0 : 0 ≤ᵐ[(μ : Measure ℝ)] fun t ↦ t - lo := by
    filter_upwards [hμ] with t ht
    exact sub_nonneg.2 ht.1
  have hi2 : Integrable (fun t : ℝ ↦ t - lo) (μ : Measure ℝ) := hint.sub (integrable_const lo)
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 h0, integral_sub hint (integrable_const lo),
    integral_const, probReal_univ, one_smul]

omit [MeasurableSpace X] in
-- The means of two laws carried by `[lo, hi]` differ by at most their `W_1` distance.
private theorem abs_integral_sub_le {μ ν : ProbabilityMeasure ℝ} {lo hi : ℝ}
    (hμ : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ Icc lo hi) (hν : ∀ᵐ t ∂(ν : Measure ℝ), t ∈ Icc lo hi) :
    |∫ t, t ∂(μ : Measure ℝ) - ∫ t, t ∂(ν : Measure ℝ)| ≤ (wasserstein 1 μ ν).toReal := by
  have hg : LipschitzWith 1 fun t : ℝ ↦ Real.toNNReal (t - lo) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal', NNReal.coe_one, one_mul,
        Real.dist_eq]
      refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      ring_nf
  have hfin : ∀ μ' ν' : ProbabilityMeasure ℝ, (∀ᵐ t ∂(μ' : Measure ℝ), t ∈ Icc lo hi) →
      (∀ᵐ t ∂(ν' : Measure ℝ), t ∈ Icc lo hi) → wasserstein 1 μ' ν' ≠ ⊤ := fun μ' ν' h1 h2 ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wasserstein_le_of_ae_mem h1 h2)
  have key : ∀ μ' ν' : ProbabilityMeasure ℝ, (∀ᵐ t ∂(μ' : Measure ℝ), t ∈ Icc lo hi) →
      (∀ᵐ t ∂(ν' : Measure ℝ), t ∈ Icc lo hi) →
      ∫ t, t ∂(μ' : Measure ℝ) - ∫ t, t ∂(ν' : Measure ℝ) ≤ (wasserstein 1 μ' ν').toReal := by
    intro μ' ν' h1 h2
    have h := lintegral_le_add_mul_wasserstein_one hg μ' ν'
    change ∫⁻ t, ENNReal.ofReal (t - lo) ∂(μ' : Measure ℝ) ≤
      ∫⁻ t, ENNReal.ofReal (t - lo) ∂(ν' : Measure ℝ) + ((1 : ℝ≥0) : ℝ≥0∞) * _ at h
    rw [lintegral_ofReal_sub_eq h1, lintegral_ofReal_sub_eq h2, ENNReal.coe_one, one_mul] at h
    have hm1 : lo ≤ ∫ t, t ∂(μ' : Measure ℝ) := by
      have := integral_mono_ae (integrable_const lo) ?_ (h1.mono fun t ht ↦ ht.1)
      · simpa using this
      · refine Integrable.mono' (integrable_const (|lo| + |hi|)) aestronglyMeasurable_id ?_
        filter_upwards [h1] with t ht
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [neg_abs_le lo, le_abs_self hi, abs_nonneg lo, abs_nonneg hi,
          ht.1, ht.2]
    have hm2 : lo ≤ ∫ t, t ∂(ν' : Measure ℝ) := by
      have := integral_mono_ae (integrable_const lo) ?_ (h2.mono fun t ht ↦ ht.1)
      · simpa using this
      · refine Integrable.mono' (integrable_const (|lo| + |hi|)) aestronglyMeasurable_id ?_
        filter_upwards [h2] with t ht
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [neg_abs_le lo, le_abs_self hi, abs_nonneg lo, abs_nonneg hi,
          ht.1, ht.2]
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin μ' ν' h1 h2⟩)
      h
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_add ENNReal.ofReal_ne_top
      (hfin μ' ν' h1 h2), ENNReal.toReal_ofReal (by linarith)] at h3
    linarith
  rw [abs_le]
  constructor
  · have := key ν μ hν hμ
    rw [wasserstein_comm] at this
    linarith
  · exact key μ ν hμ hν

/-! ### Projected Bellman iterates -/

omit [MeasurableSpace X] in
private theorem maximalWasserstein_quantileProjection_le (N : ℕ) [NeZero N]
    {η : ReturnDistribution X A} {lo hi : ℝ} (hη : IsCarriedBy η lo hi) :
    maximalWasserstein 1 (η.quantileProjection N) η ≤ ENNReal.ofReal ((hi - lo) / (2 * N)) :=
  iSup₂_le fun x a ↦ (wasserstein_quantileProj_le N (hη x a)).1

omit [MeasurableSpace X] in
private theorem isCarriedBy_quantileProjection (N : ℕ) [NeZero N] {η : ReturnDistribution X A}
    {lo hi : ℝ} (hη : IsCarriedBy η lo hi) : IsCarriedBy (η.quantileProjection N) lo hi :=
  fun x a ↦ (wasserstein_quantileProj_le N (hη x a)).2

-- One projected Bellman step from a function carried by the interval.
private theorem step_le [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) {γ r₀ r₁ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc r₀ r₁) (N : ℕ) [NeZero N]
    {ηs : ReturnDistribution X A} (hfix : distBellman κ π γ ηs = ηs) {η : ReturnDistribution X A}
    (hη : IsCarriedBy η (r₀ / (1 - γ)) (r₁ / (1 - γ))) :
    maximalWasserstein 1 ((distBellman κ π γ η).quantileProjection N) ηs ≤
      ENNReal.ofReal ((r₁ - r₀) / (2 * N * (1 - γ))) +
        ENNReal.ofReal γ * maximalWasserstein 1 η ηs := by
  have h1γ : 0 < 1 - γ := by linarith
  have e : (r₁ / (1 - γ) - r₀ / (1 - γ)) / (2 * N) = (r₁ - r₀) / (2 * N * (1 - γ)) := by
    field_simp
  calc maximalWasserstein 1 ((distBellman κ π γ η).quantileProjection N) ηs
      ≤ maximalWasserstein 1 ((distBellman κ π γ η).quantileProjection N) (distBellman κ π γ η) +
          maximalWasserstein 1 (distBellman κ π γ η) (distBellman κ π γ ηs) := by
        rw [hfix]
        exact maximalWasserstein_triangle le_rfl _ _ _
    _ ≤ _ := by
        gcongr
        · rw [← e]
          exact maximalWasserstein_quantileProjection_le N
            (isCarriedBy_distBellman κ π hγ0 hγ1 hr hη)
        · exact maximalWasserstein_distBellman_le κ π hγ0 η ηs

-- Every fixed point of the projected Bellman operator is carried by `[r₀/(1-γ), r₁/(1-γ)]`.
private theorem isCarriedBy_of_quantile_fixed [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    [Nonempty X] [Nonempty A] (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A)
    {γ r₀ r₁ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc r₀ r₁)
    (N : ℕ) [NeZero N] {ηh : ReturnDistribution X A}
    (hTh : (distBellman κ π γ ηh).quantileProjection N = ηh) :
    IsCarriedBy ηh (r₀ / (1 - γ)) (r₁ / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  -- the atoms of `ηh`
  set θ : X × A × Fin N → ℝ := fun p ↦ cdfQuantile (distBellman κ π γ ηh p.1 p.2.1 : Measure ℝ)
    ((2 * (p.2.2 : ℝ) + 1) / (2 * N))
  have hne : (Finset.univ : Finset (X × A × Fin N)).Nonempty := Finset.univ_nonempty
  set M := Finset.univ.sup' hne θ
  set m := Finset.univ.inf' hne θ
  have hθ : ∀ p, θ p ∈ Icc m M := fun p ↦
    ⟨Finset.inf'_le θ (Finset.mem_univ p), Finset.le_sup' θ (Finset.mem_univ p)⟩
  have hcar : IsCarriedBy ηh m M := fun x a ↦ by
    rw [← hTh]
    exact ae_quantileProj_mem_of_atoms N fun i ↦ hθ (x, a, i)
  have hT := isCarriedBy_distBellman_of κ π hγ0 hr hcar
  have hθ' : ∀ p, θ p ∈ Icc (r₀ + γ * m) (r₁ + γ * M) := fun p ↦
    cdfQuantile_mem_Icc (hT p.1 p.2.1) (quantileMidpoint_mem_Ioo p.2.2)
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' hne θ
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' hne θ
  have hM : M ≤ r₁ / (1 - γ) := by
    rw [le_div_iff₀ h1γ]
    have := (hθ' p).2
    rw [← hp] at this
    linarith
  have hm : r₀ / (1 - γ) ≤ m := by
    rw [div_le_iff₀ h1γ]
    have := (hθ' q).1
    rw [← hq] at this
    linarith
  intro x a
  filter_upwards [hcar x a] with t ht
  exact ⟨hm.trans ht.1, ht.2.trans hM⟩

/-- **For finite nonempty state and action sets, rewards in $[r_0, r_1]$, $0 \le \gamma < 1$ and $N
\ge 1$, every fixed point of quantile dynamic programming is within $(r_1 - r_0)/(2N(1 - \gamma)^2)$
in maximal 1-Wasserstein distance of every fixed point of the distributional Bellman operator
carried by $[r_0/(1 - \gamma), r_1/(1 - \gamma)]$.** Let $\mathcal X$ and $\mathcal A$ be finite
sets of states and actions, with measurable state singletons. For each state–action pair $(x,a)$ let
$\mathsf p(\cdot \mid x,a)$ be a joint law of the reward and the next state, under which the reward
lies in $[r_0,r_1]$ almost surely; reward and next state may be dependent. Let $\pi$ be a stochastic
policy and $0 \le \gamma < 1$. For a family $\eta$ of Borel probability measures on $\mathbb{R}$
indexed by the pairs, the distributional Bellman operator gives the family $\mathcal T^\pi \eta$
whose law at $(x,a)$ is the law of $R + \gamma G'$, where $(R,X')$ has the law $\mathsf p(\cdot \mid
x,a)$, the conditional law of $A'$ given $(R,X')$ is $\pi(\cdot \mid X')$, and the conditional law
of $G'$ given $(R,X',A')$ is $\eta(X',A')$. For $N \ge 1$, $\Pi_N$ replaces each law by its quantile
projection, the uniform law on its $N$ quantiles at the levels $(2i+1)/(2N)$. Write $W_1$ for the
Wasserstein distance of order $1$, $\bar d(\eta, \eta') = \max_{(x, a)} W_1(\eta(x, a), \eta'(x,
a))$ and $I = [r_0/(1 - \gamma), r_1/(1 - \gamma)]$; a family is carried by $I$ when each of its
laws gives $I$ probability $1$. Let $\eta^\star$ be carried by $I$ with $\mathcal T^\pi \eta^\star =
\eta^\star$. If there are no pairs, the maximal distance is zero and the real error terms in the
distance bounds are read as their nonnegative parts; otherwise $r_0 \le r_1$ follows from the reward
hypothesis. Then:

1. for every $\eta_0$ carried by $I$ the iterates $\eta_{k+1} = \Pi_N \mathcal T^\pi \eta_k$
   satisfy, whether they converge or not,
   $\bar d(\eta_k, \eta^\star) \le \gamma^k \bar d(\eta_0, \eta^\star) +
   (1 - \gamma^k) \frac{r_1 - r_0}{2N(1 - \gamma)^2}$;
2. every fixed point $\hat\eta$ of $\Pi_N \mathcal T^\pi$ is carried by $I$ and satisfies
   $\bar d(\hat\eta, \eta^\star) \le \frac{r_1 - r_0}{2N(1 - \gamma)^2}$, the length of $I$
   divided by $2N(1 - \gamma)$, and the means of $\hat\eta(x, a)$ and $\eta^\star(x, a)$ differ
   by at most the same amount;
3. $\eta^\star$ is the only fixed point of $\mathcal T^\pi$ carried by $I$.

Source: for laws indexed by the states, the bound of item 2 is Proposition 19, p. 25, of M. Rowland,
R. Munos, M. G. Azar, Y. Tang, G. Ostrovski, A. Harutyunyan, K. Tuyls, M. G. Bellemare and W.
Dabney, *An Analysis of Quantile Temporal-Difference Learning*, Journal of Machine Learning Research
25 (2024) (arXiv:2301.04462v3) (not read; unverified), proved there in Appendix A.5, pp. 39–40, by
the projection bound, the triangle inequality and the $\gamma$-contraction of the distributional
Bellman operator; Appendix A.6, p. 40, chains the same one-step inequality over the iterates, as in
item 1 (not read; unverified). Item 3 follows from the maximal Wasserstein contraction of the
distributional Bellman operator of M. G. Bellemare, W. Dabney and R. Munos, *A Distributional
Perspective on Reinforcement Learning*, ICML 2017 (not read; unverified). Derived here: item 1 for
every start carried by $I$, the form with laws indexed by the state–action pairs, the fact that
every fixed point of $\Pi_N \mathcal T^\pi$ is carried by $I$, and the bound on the means, with
their proofs. -/
theorem maximalWasserstein_quantile_le [Fintype X] [Fintype A] [MeasurableSingletonClass X]
    (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A) {γ r₀ r₁ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : ∀ x a, ∀ᵐ z ∂(κ.law x a), z.1 ∈ Icc r₀ r₁) (N : ℕ) [NeZero N]
    {ηs : ReturnDistribution X A} (hfix : distBellman κ π γ ηs = ηs)
    (hs : IsCarriedBy ηs (r₀ / (1 - γ)) (r₁ / (1 - γ))) :
    (∀ η₀ : ReturnDistribution X A, IsCarriedBy η₀ (r₀ / (1 - γ)) (r₁ / (1 - γ)) → ∀ k : ℕ,
      maximalWasserstein 1 ((fun η ↦ (distBellman κ π γ η).quantileProjection N)^[k] η₀) ηs ≤
        ENNReal.ofReal (γ ^ k) * maximalWasserstein 1 η₀ ηs +
          ENNReal.ofReal ((1 - γ ^ k) * (r₁ - r₀) / (2 * N * (1 - γ) ^ 2))) ∧
    (∀ ηh : ReturnDistribution X A, (distBellman κ π γ ηh).quantileProjection N = ηh →
      IsCarriedBy ηh (r₀ / (1 - γ)) (r₁ / (1 - γ)) ∧
      maximalWasserstein 1 ηh ηs ≤ ENNReal.ofReal ((r₁ - r₀) / (2 * N * (1 - γ) ^ 2)) ∧
        ∀ x a, |ηh.mean x a - ηs.mean x a| ≤ (r₁ - r₀) / (2 * N * (1 - γ) ^ 2)) ∧
    (∀ η' : ReturnDistribution X A, distBellman κ π γ η' = η' →
      IsCarriedBy η' (r₀ / (1 - γ)) (r₁ / (1 - γ)) → η' = ηs) := by
  -- With no state or no action there is nothing to prove.
  by_cases hXA : Nonempty X ∧ Nonempty A
  swap
  · have hall : ∀ η η' : ReturnDistribution X A, η = η' := fun η η' ↦ by
      funext x a
      exact (hXA ⟨⟨x⟩, ⟨a⟩⟩).elim
    have hz : ∀ η η' : ReturnDistribution X A, maximalWasserstein 1 η η' = 0 := fun η η' ↦ by
      rw [hall η η']
      exact maximalWasserstein_self one_pos η'
    refine ⟨fun η₀ _ k ↦ by rw [hz]; exact zero_le, fun ηh _ ↦ ⟨fun x a ↦ (hXA ⟨⟨x⟩, ⟨a⟩⟩).elim,
      by rw [hz]; exact zero_le, fun x a ↦ (hXA ⟨⟨x⟩, ⟨a⟩⟩).elim⟩, fun η' _ _ ↦ hall _ _⟩
  obtain ⟨hX, hA⟩ := hXA
  have x₀ : X := Classical.choice hX
  have a₀ : A := Classical.choice hA
  have hle : r₀ ≤ r₁ := by
    obtain ⟨z, hz⟩ := (hr x₀ a₀).exists
    exact hz.1.trans hz.2
  have h1γ : 0 < 1 - γ := by linarith
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set lo := r₀ / (1 - γ)
  set hi := r₁ / (1 - γ)
  set B := (r₁ - r₀) / (2 * N * (1 - γ))
  have hB : 0 ≤ B := div_nonneg (by linarith) (by positivity)
  set T : ReturnDistribution X A → ReturnDistribution X A :=
    fun η ↦ (distBellman κ π γ η).quantileProjection N
  have hfin : ∀ η η' : ReturnDistribution X A, IsCarriedBy η lo hi → IsCarriedBy η' lo hi →
      maximalWasserstein 1 η η' ≠ ⊤ := fun η η' h h' ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (maximalWasserstein_le_of_isCarriedBy h h')
  -- the iterates
  have hiter : ∀ η₀ : ReturnDistribution X A, IsCarriedBy η₀ lo hi → ∀ k : ℕ,
      IsCarriedBy (T^[k] η₀) lo hi ∧ maximalWasserstein 1 (T^[k] η₀) ηs ≤
        ENNReal.ofReal (γ ^ k) * maximalWasserstein 1 η₀ ηs +
          ENNReal.ofReal ((1 - γ ^ k) * (r₁ - r₀) / (2 * N * (1 - γ) ^ 2)) := by
    intro η₀ h₀ k
    induction k with
    | zero => exact ⟨h₀, by simp⟩
    | succ k ih =>
      obtain ⟨hk, hdk⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨isCarriedBy_quantileProjection N (isCarriedBy_distBellman κ π hγ0 hγ1 hr hk), ?_⟩
      have hγk : γ ^ k ≤ 1 := pow_le_one₀ hγ0 hγ1.le
      have hc : 0 ≤ (1 - γ ^ k) * (r₁ - r₀) / (2 * N * (1 - γ) ^ 2) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      calc maximalWasserstein 1 (T (T^[k] η₀)) ηs
          ≤ ENNReal.ofReal B + ENNReal.ofReal γ * maximalWasserstein 1 (T^[k] η₀) ηs :=
            step_le κ π hγ0 hγ1 hr N hfix hk
        _ ≤ ENNReal.ofReal B + ENNReal.ofReal γ * (ENNReal.ofReal (γ ^ k) *
              maximalWasserstein 1 η₀ ηs +
                ENNReal.ofReal ((1 - γ ^ k) * (r₁ - r₀) / (2 * N * (1 - γ) ^ 2))) := by
            gcongr
        _ = ENNReal.ofReal (γ ^ (k + 1)) * maximalWasserstein 1 η₀ ηs +
              ENNReal.ofReal ((1 - γ ^ (k + 1)) * (r₁ - r₀) / (2 * N * (1 - γ) ^ 2)) := by
            rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hγ0, ← pow_succ',
              ← ENNReal.ofReal_mul hγ0, add_comm, add_assoc,
              ← ENNReal.ofReal_add (mul_nonneg hγ0 hc) hB]
            congr 2
            simp only [B]
            field_simp
            ring
  refine ⟨fun η₀ h₀ k ↦ (hiter η₀ h₀ k).2, fun ηh hTh ↦ ?_, fun η' hfix' h' ↦ ?_⟩
  · -- a fixed point of the projected operator
    have hh := isCarriedBy_of_quantile_fixed κ π hγ0 hγ1 hr N hTh
    refine ⟨hh, ?_⟩
    have hstep := step_le κ π hγ0 hγ1 hr N hfix hh
    rw [hTh] at hstep
    have hf := hfin ηh ηs hh hs
    set D := (maximalWasserstein 1 ηh ηs).toReal
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    have hD : D ≤ B + γ * D := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf⟩) hstep
      rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hγ0] at this
    have hDB : D ≤ (r₁ - r₀) / (2 * N * (1 - γ) ^ 2) := by
      have e : (r₁ - r₀) / (2 * N * (1 - γ) ^ 2) = B / (1 - γ) := by
        simp only [B]
        field_simp
      rw [e, le_div_iff₀ h1γ]
      linarith
    refine ⟨?_, fun x a ↦ ?_⟩
    · rw [← ENNReal.ofReal_toReal hf]
      exact ENNReal.ofReal_le_ofReal hDB
    · refine (abs_integral_sub_le (hh x a) (hs x a)).trans (le_trans ?_ hDB)
      exact ENNReal.toReal_mono hf (wasserstein_le_maximalWasserstein 1 ηh ηs x a)
  · -- uniqueness of the fixed point of the Bellman operator
    have hc := maximalWasserstein_distBellman_le κ π hγ0 η' ηs
    rw [hfix, hfix'] at hc
    have hf := hfin η' ηs h' hs
    have hD : (maximalWasserstein 1 η' ηs).toReal ≤ γ * (maximalWasserstein 1 η' ηs).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hc
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ0] at this
    have hD0 : (maximalWasserstein 1 η' ηs).toReal = 0 := by
      have := (ENNReal.toReal_nonneg : 0 ≤ (maximalWasserstein 1 η' ηs).toReal)
      nlinarith
    refine eq_of_maximalWasserstein_eq_zero le_rfl ?_
    rw [← ENNReal.ofReal_toReal hf, hD0, ENNReal.ofReal_zero]

end Cslib.Algorithms.Lean.MarkovDecision.QuantileFixedPoint
