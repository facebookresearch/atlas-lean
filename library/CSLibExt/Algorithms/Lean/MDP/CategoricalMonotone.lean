/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.CategoricalProjection
public import CSLibExt.Algorithms.Lean.MDP.QuantileFixedPoint
public import MathlibExt.Probability.StochasticDominationCharacterizations
import Mathlib.Tactic

/-!
# Stochastic dominance under the distributional Bellman and categorical operators

A law $\nu'$ on $\mathbb{R}$ first-order stochastically dominates a law $\nu$ when it gives every
upper set at least the mass that $\nu$ gives it; on $\mathbb{R}$ this means $F_{\nu'} \le F_\nu$
(`Measure.isStochasticallyDominated_iff_cdf_le`). Do the operators of categorical distributional
reinforcement learning respect this order? The distributional Bellman operator, the categorical
projection and their composition all preserve it, componentwise.

**Setting.** For return-distribution functions $\eta, \mu$, $\eta \preceq \mu$ means that
$\mu(x, a)$ dominates $\eta(x, a)$ for every state–action pair (`IsStochasticallyDominated`). The
distributional Bellman operator $\mathcal{T}^\pi$ is `QuantileFixedPoint.distBellman`, on finite
sets of states and actions, with a reward–transition kernel, a stochastic policy and a discount
$\gamma \ge 0$; the categorical projection $\Pi_{\mathcal{C}}$ is onto a grid of $K \ge 1$ points.

* `IsStochasticallyDominated`: element-wise stochastic dominance $\eta \preceq \mu$.
* `isStochasticallyDominated_mixture`: mixtures with common weights preserve dominance.
* `isStochasticallyDominated_categoricalProj`, `IsStochasticallyDominated.categoricalProjection`:
  $\Pi_{\mathcal{C}}$ preserves dominance, for laws and componentwise.
* `IsStochasticallyDominated.distBellman`: $\eta \preceq \mu$ implies
  $\mathcal{T}^\pi \eta \preceq \mathcal{T}^\pi \mu$.
* `IsStochasticallyDominated.categoricalProjection_distBellman`: $\eta \preceq \mu$ implies
  $\Pi_{\mathcal{C}} \mathcal{T}^\pi \eta \preceq \Pi_{\mathcal{C}} \mathcal{T}^\pi \mu$.

**Reading.** Raising every return law raises its Bellman update and its projection onto the grid;
for instance, larger deterministic returns give larger updates (tests).

## References

* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.Statistics.MallowsMetric
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.Analysis.Integration MathlibExt.Probability.CategoricalProjection
open scoped ENNReal NNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution

open Simplex QuantileFixedPoint

variable {S A : Type*}

/-- **Element-wise stochastic dominance of return-distribution functions.** Let $\mathcal{X}$ and
$\mathcal{A}$ be sets of states and actions, not necessarily finite or nonempty. For
return-distribution functions $\eta$ and $\mu$, $\eta \preceq \mu$ when for every pair $(x, a)$ the
law $\mu(x, a)$ first-order stochastically dominates $\eta(x, a)$: $\eta(x, a)(U) \le \mu(x, a)(U)$
for every measurable upper set $U \subseteq \mathbb{R}$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018, which calls it element-wise
stochastic dominance; introduced here. -/
def IsStochasticallyDominated (η μ : ReturnDistribution S A) : Prop :=
  ∀ s a, (η s a : Measure ℝ).IsStochasticallyDominated (μ s a)

/-- **Mixtures with common weights preserve stochastic dominance.** For a finite index set, weights
$w_i \ge 0$ with $\sum_i w_i = 1$ and Borel probability measures $\nu_i, \nu'_i$ on $\mathbb{R}$
such that $\nu'_i$ dominates $\nu_i$ for every $i$, the mixture $\sum_i w_i \nu'_i$ dominates
$\sum_i w_i \nu_i$.

Source: derived here. -/
theorem isStochasticallyDominated_mixture {ι : Type*} [Fintype ι] (w : ι → ℝ≥0)
    (hw : ∑ i, w i = 1) {ν ν' : ι → ProbabilityMeasure ℝ}
    (h : ∀ i, (ν i : Measure ℝ).IsStochasticallyDominated (ν' i)) :
    (mixture w hw ν : Measure ℝ).IsStochasticallyDominated (mixture w hw ν') := by
  -- The mixture is the integral of a kernel on the index set, with the discrete order.
  let _ : MeasurableSpace ι := ⊤
  let _ : Preorder ι :=
    { le := Eq, le_refl := fun _ ↦ rfl, le_trans := fun _ _ _ ↦ Eq.trans }
  let κ : (ι → ProbabilityMeasure ℝ) → Kernel ι ℝ := fun ρ ↦
    ⟨fun i ↦ (ρ i : Measure ℝ), measurable_from_top⟩
  have e (ρ : ι → ProbabilityMeasure ℝ) : (mixture w hw ρ : Measure ℝ) =
      (∑ i, (w i : ℝ≥0∞) • Measure.dirac i).bind (κ ρ) := by
    ext U hU
    rw [Measure.bind_apply hU (κ ρ).measurable.aemeasurable, lintegral_finsetSum_measure]
    simp only [toMeasure_mixture, FunLike.coe_sum, Finset.sum_apply, smul_apply, ENNReal.smul_def,
      smul_eq_mul, lintegral_smul_measure, lintegral_dirac]
    rfl
  rw [e, e]
  exact Measure.IsStochasticallyDominated.bind (fun U _ _ ↦ le_rfl) h fun i j hij ↦ by
    cases hij
    exact fun U _ _ ↦ le_rfl

-- A point of `[a, b)` lies in a cell `[z_j, z_{j+1})` of the grid.
private lemma exists_cell_Ico {a b : ℝ} (P : Partition a b) {t : ℝ} (h₁ : a ≤ t) (h₂ : t < b) :
    ∃ j : Fin P.n, P.points j.castSucc ≤ t ∧ t < P.points j.succ := by
  classical
  let T := Finset.univ.filter fun i : Fin (P.n + 1) ↦ P.points i ≤ t
  have hT : T.Nonempty := ⟨0, by simp [T, P.first, h₁]⟩
  set k := T.max' hT with hk
  have hkT : P.points k ≤ t := (Finset.mem_filter.1 (T.max'_mem hT)).2
  have hlast : k ≠ Fin.last P.n := fun h ↦ by
    rw [h, P.last] at hkT; exact absurd h₂ (not_lt.2 hkT)
  refine ⟨k.castPred hlast, by simpa using hkT, ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : (k.castPred hlast).succ ∈ T := by simp [T, hlt]
  have := T.le_max' _ hmem
  rw [← hk, Fin.le_def] at this
  simp at this

/-- **For a grid of K ≥ 1 points, the categorical projection preserves stochastic dominance.** Fix a
grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers, with categorical projection
$\Pi_{\mathcal{C}}$. For Borel probability measures $\nu, \nu'$ on $\mathbb{R}$ such that $\nu'$
dominates $\nu$, $\Pi_{\mathcal{C}} \nu'$ dominates $\Pi_{\mathcal{C}} \nu$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem isStochasticallyDominated_categoricalProj {a b : ℝ} (P : Partition a b)
    {ν ν' : ProbabilityMeasure ℝ} (h : (ν : Measure ℝ).IsStochasticallyDominated ν') :
    (categoricalProj P ν : Measure ℝ).IsStochasticallyDominated (categoricalProj P ν') := by
  rw [Measure.isStochasticallyDominated_iff_cdf_le] at h ⊢
  intro t
  rcases lt_or_ge t a with ht | ht
  · rw [cdf_categoricalProj_of_lt_left P _ ht, cdf_categoricalProj_of_lt_left P _ ht]
  rcases le_or_gt b t with hb | hb
  · rw [cdf_categoricalProj_of_right_le P _ hb, cdf_categoricalProj_of_right_le P _ hb]
  obtain ⟨j, hj₁, hj₂⟩ := exists_cell_Ico P ht hb
  rw [cdf_categoricalProj_of_mem_Ico P _ j hj₁ hj₂, cdf_categoricalProj_of_mem_Ico P _ j hj₁ hj₂]
  have hgap : 0 < P.points j.succ - P.points j.castSucc :=
    sub_pos.2 (P.ordered (by exact Fin.castSucc_lt_succ))
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hgap.le)
  exact intervalIntegral.integral_mono_on (sub_pos.1 hgap).le
    (ProbabilityTheory.cdf _).mono.intervalIntegrable
    (ProbabilityTheory.cdf _).mono.intervalIntegrable fun s _ ↦ h s

/-- **For a grid of K ≥ 1 points, the categorical projection preserves element-wise stochastic
dominance.** Let $\mathcal{X}$ and $\mathcal{A}$ be sets of states and actions, not necessarily
finite or nonempty. Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers, with
categorical projection $\Pi_{\mathcal{C}}$. For return-distribution functions $\eta \preceq \mu$,
$\Pi_{\mathcal{C}} \eta \preceq \Pi_{\mathcal{C}} \mu$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem IsStochasticallyDominated.categoricalProjection {η μ : ReturnDistribution S A}
    (h : η.IsStochasticallyDominated μ) {a b : ℝ} (P : Partition a b) :
    (η.categoricalProjection P).IsStochasticallyDominated (μ.categoricalProjection P) :=
  fun s x ↦ isStochasticallyDominated_categoricalProj P (h s x)

variable {X : Type*} [MeasurableSpace X]

/-- **For finite sets of states and actions and γ ≥ 0, the distributional Bellman operator preserves
element-wise stochastic dominance.** Let $\mathcal{X}$ and $\mathcal{A}$ be finite sets of states
and actions, the states with measurable singletons, $\mathsf{p}$ a reward–transition kernel, $\pi$ a
stochastic policy, $\gamma \ge 0$ and $\mathcal{T}^\pi$ the distributional Bellman operator. For
return-distribution functions $\eta \preceq \mu$,
$\mathcal{T}^\pi \eta \preceq \mathcal{T}^\pi \mu$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem IsStochasticallyDominated.distBellman [Fintype X] [Fintype A]
    [MeasurableSingletonClass X] (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A)
    {γ : ℝ} (hγ : 0 ≤ γ) {η μ : ReturnDistribution X A} (h : η.IsStochasticallyDominated μ) :
    (QuantileFixedPoint.distBellman κ π γ η).IsStochasticallyDominated
      (QuantileFixedPoint.distBellman κ π γ μ) := by
  intro x a
  refine isStochasticallyDominated_mixture _ _ fun p ↦ ?_
  simp only [toMeasure_conv, ProbabilityMeasure.toMeasure_map]
  exact Measure.IsStochasticallyDominated.conv (fun U _ _ ↦ le_rfl)
    ((h p.1 p.2).map (measurable_const_mul γ) fun s t hst ↦ mul_le_mul_of_nonneg_left hst hγ)

/-- **For finite sets of states and actions, γ ≥ 0 and a grid of K ≥ 1 points, the projected
categorical operator preserves element-wise stochastic dominance.** Let $\mathcal{X}$ and
$\mathcal{A}$ be finite sets of states and actions, the states with measurable singletons,
$\mathsf{p}$ a reward–transition kernel, $\pi$ a stochastic policy, $\gamma \ge 0$ and
$\mathcal{T}^\pi$ the distributional Bellman operator. Fix a grid $a = z_1 < z_2 < \dots < z_K = b$
of $K \ge 1$ real numbers, with categorical projection $\Pi_{\mathcal{C}}$. For return-distribution
functions $\eta \preceq \mu$,
$\Pi_{\mathcal{C}} \mathcal{T}^\pi \eta \preceq \Pi_{\mathcal{C}} \mathcal{T}^\pi \mu$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem IsStochasticallyDominated.categoricalProjection_distBellman [Fintype X] [Fintype A]
    [MeasurableSingletonClass X] (κ : RewardTransitionKernel X A) (π : StochasticPolicy X A)
    {γ : ℝ} (hγ : 0 ≤ γ) {η μ : ReturnDistribution X A} (h : η.IsStochasticallyDominated μ)
    {a b : ℝ} (P : Partition a b) :
    ((QuantileFixedPoint.distBellman κ π γ η).categoricalProjection P).IsStochasticallyDominated
      ((QuantileFixedPoint.distBellman κ π γ μ).categoricalProjection P) :=
  (h.distBellman κ π hγ).categoricalProjection P

end Cslib.Algorithms.Lean.MarkovDecision.ReturnDistribution
