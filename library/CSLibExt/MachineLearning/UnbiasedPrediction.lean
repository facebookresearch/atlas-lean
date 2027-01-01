/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
public import MathlibExt.GameTheory.Regret
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Unbiased predictions and the swap regret of downstream decision makers

A sequential prediction transcript records, for each round, a context, a forecast of a state in
$\mathbb R^d$ and the realized state. This file defines the counts of conditioning events on a
transcript, the transcripts that are unbiased with respect to a family of conditioning events, the
best responses of a decision maker with finitely many actions with ties broken in favour of the
least action, the best-response events, and the swap regret of a decision maker who best responds to
the forecasts. It proves bounds on that swap regret on transcripts unbiased with respect to the
best-response events: through the counts of the events, for a concave bias bound, and for a bias
bound of order $\sqrt n$. The efficient forecaster that the repository page describes (Theorem 3.1
there) is not formalized in this module.
-/

public section

namespace Cslib.MachineLearning.UnbiasedPrediction

open MathlibExt.GameTheory.Regret CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
open scoped BigOperators NNReal

-- The sequential calibration modules `Cslib.MachineLearning.SequentialCalibration` and
-- `MathlibExt.GameTheory.DeterministicCalibration` treat binary outcomes with forecasts in `[0, 1]`
-- and condition on the forecast values, so they do not cover vector forecasts conditioned on
-- general events. The swap regret below is `MathlibExt.GameTheory.Regret.swapRegret` of the pure
-- plays, given by the point masses `Pi.single`. The empirical-play results
-- `MathlibExt.GameTheory.EmpiricalDeviations.diracPlay` and `swapRegret_diracPlay_eq_sup'` are
-- stated for one player of a strategic-game profile, whereas here the plays are point masses on
-- actions against the losses `-u(·, s_t)`. The tie rule is the earliest maximizer `firstArgmax`.

/-- **Prediction transcript.** In $T$ rounds of sequential prediction of states in $\mathbb R^d$,
round $t$ reveals a context $x_t \in X$, the forecaster announces a forecast
$\hat s_t \in \mathbb R^d$, and the adversary then reveals the state $s_t \in \mathbb R^d$. The
transcript is the record $(x_t, \hat s_t, s_t)_{t \le T}$ of these values.

Recording the realized forecasts $\hat s_t$, the draws of the forecaster's randomized forecasts,
rather than their distributions, is introduced here; the context $x_t$ may include the history of
earlier rounds.

Source: as defined on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Section 2 (normalization and Definitions 2.2, 2.3 and 2.5), Theorems
3.1 and 4.1)][noarov2025highdimensional]
(not read; unverified). -/
structure Transcript (X : Type*) (d T : ℕ) where
  /-- The context $x_t$ of round $t$. -/
  context : Fin T → X
  /-- The forecast $\hat s_t$ of round $t$. -/
  forecast : Fin T → Fin d → ℝ
  /-- The realized state $s_t$ of round $t$. -/
  state : Fin T → Fin d → ℝ

variable {X : Type*} {d T m : ℕ}

/-- **Event count.** Let $(x_t, \hat s_t, s_t)_{t \le T}$ be a prediction transcript with
contexts $x_t \in X$ and forecasts $\hat s_t \in \mathbb R^d$, and let $E$ be a conditioning event,
a function of the context and the forecast. The count of $E$ on the transcript is

$$
n_T(E) = \sum_{t \le T} E(x_t, \hat s_t).
$$

The definition does not require the page's assumption that $E$ takes values in $[0, 1]$.

Source: as defined on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Definitions 2.2 and 2.3)][noarov2025highdimensional]
(not read; unverified). -/
def eventCount (τ : Transcript X d T) (E : X → (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ t, E (τ.context t) (τ.forecast t)

/-- **Unbiased transcript.** Let $(x_t, \hat s_t, s_t)_{t \le T}$ be a prediction transcript with
contexts $x_t \in X$, forecasts $\hat s_t \in \mathbb R^d$ and states $s_t \in \mathbb R^d$, let
$\mathcal E$ be a family of conditioning events, functions $E$ of the context and the forecast,
let $n_T(E) = \sum_{t \le T} E(x_t, \hat s_t)$ be the count of $E$, and let
$\alpha : \mathbb R \to \mathbb R$. The transcript is $\alpha$-unbiased with respect to
$\mathcal E$ if

$$
\Bigl| \sum_{t \le T} E(x_t, \hat s_t)\, (\hat s_{t,i} - s_{t,i}) \Bigr| \le \alpha(n_T(E))
$$

for every $E \in \mathcal E$ and every coordinate $i$.

The definition does not require the page's assumptions that the events take values in $[0, 1]$
and that the forecasts and the states lie in a convex compact set.

Source: as defined on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Definitions 2.2 and 2.3)][noarov2025highdimensional]
(not read; unverified). -/
def IsUnbiased (α : ℝ → ℝ) (𝓔 : Set (X → (Fin d → ℝ) → ℝ)) (τ : Transcript X d T) : Prop :=
  ∀ E ∈ 𝓔, ∀ i, |∑ t, E (τ.context t) (τ.forecast t) * (τ.forecast t i - τ.state t i)| ≤
    α (eventCount τ E)

/-- **Best response with lexicographic tie-breaking.** Let a decision maker have the actions
$0, 1, \ldots, m$ and, for each action $a$, a utility $u(a, \cdot)$ on states in $\mathbb R^d$.
Its best response to a forecast $\hat s \in \mathbb R^d$ is the least action

$$
\delta_u(\hat s) \in \operatorname*{arg\,max}_a u(a, \hat s)
$$

among the maximizers, that is, ties are broken lexicographically.

Indexing the $K = m + 1$ actions by $0, 1, \ldots, m$, so that the lexicographic order is the
order of the indices, and taking each utility $u(a, \cdot)$ to be an affine function on
$\mathbb R^d$, of which only the values on the page's state set matter, are introduced here.

Source: as defined on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Theorem 4.1)][noarov2025highdimensional]
(not read; unverified). -/
noncomputable def bestResponse (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (y : Fin d → ℝ) :
    Fin (m + 1) :=
  firstArgmax fun a => u a y

/-- **Best-response events.** Let a decision maker have the actions $0, 1, \ldots, m$ and utilities
$u(a, \cdot)$ on states in $\mathbb R^d$, and let $\delta_u(\hat s)$ be its best response to a
forecast $\hat s$, the least action maximizing $u(\cdot, \hat s)$. For an action $a$, the
best-response event of $a$ is the conditioning event

$$
E_{u,a}(x, \hat s) = \mathbf 1[\delta_u(\hat s) = a],
$$

which does not depend on the context $x$; the events $E_{u,a}$ of the different actions $a$ are
disjoint.

Source: as defined on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Theorem 4.1)][noarov2025highdimensional]
(not read; unverified). -/
noncomputable def bestResponseEvent (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (a : Fin (m + 1)) :
    X → (Fin d → ℝ) → ℝ :=
  fun _ y => if bestResponse u y = a then 1 else 0

/-- **Swap regret of a best-responding decision maker.** Let $(x_t, \hat s_t, s_t)_{t \le T}$ be a
prediction transcript with forecasts $\hat s_t$ and states $s_t$ in $\mathbb R^d$, and let a
decision maker with the actions $0, 1, \ldots, m$ and utilities $u(a, \cdot)$ play in each round its
best response $a_t = \delta_u(\hat s_t)$ to the forecast, as if the forecast were correct. Its swap
regret is

$$
\frac{1}{T} \max_{\phi} \sum_{t \le T} \bigl(u(\phi(a_t), s_t) - u(a_t, s_t)\bigr),
$$

the maximum over the maps $\phi$ from actions to actions, and it is $0$ when $T = 0$.

Computing it as the swap regret of the pure plays $a_t$ against the losses $-u(\cdot, s_t)$,
divided by $T$, is introduced here.

Source: as defined on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Theorem 4.1)][noarov2025highdimensional]
(not read; unverified). -/
noncomputable def responseSwapRegret (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (τ : Transcript X d T) : ℝ :=
  swapRegret (fun t => (Pi.single (bestResponse u (τ.forecast t)) 1 : Fin (m + 1) → ℝ))
      (fun t a => -u a (τ.state t)) / T

-- The event count as a sum, for use outside this module.
theorem eventCount_eq (τ : Transcript X d T) (E : X → (Fin d → ℝ) → ℝ) :
    eventCount τ E = ∑ t, E (τ.context t) (τ.forecast t) := by
  rw [eventCount]

-- The unbiasedness condition, for use outside this module.
theorem isUnbiased_iff {α : ℝ → ℝ} {𝓔 : Set (X → (Fin d → ℝ) → ℝ)} {τ : Transcript X d T} :
    IsUnbiased α 𝓔 τ ↔ ∀ E ∈ 𝓔, ∀ i,
      |∑ t, E (τ.context t) (τ.forecast t) * (τ.forecast t i - τ.state t i)| ≤
        α (eventCount τ E) :=
  Iff.rfl

-- The best response as the earliest maximizer, for use outside this module.
theorem bestResponse_eq (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (y : Fin d → ℝ) :
    bestResponse u y = firstArgmax fun a => u a y := by
  rw [bestResponse]

-- The best-response event as an indicator, for use outside this module.
theorem bestResponseEvent_apply (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (a : Fin (m + 1)) (x : X)
    (y : Fin d → ℝ) : bestResponseEvent u a x y = if bestResponse u y = a then 1 else 0 := by
  rw [bestResponseEvent]

-- The swap regret of the best responses, for use outside this module.
theorem responseSwapRegret_eq (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (τ : Transcript X d T) :
    responseSwapRegret u τ =
      swapRegret (fun t => (Pi.single (bestResponse u (τ.forecast t)) 1 : Fin (m + 1) → ℝ))
        (fun t a => -u a (τ.state t)) / T := by
  rw [responseSwapRegret]

-- The counts of the best-response events of the different actions add up to the horizon.
theorem sum_eventCount_bestResponseEvent (u : Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (τ : Transcript X d T) : ∑ a, eventCount τ (bestResponseEvent u a) = T := by
  simp only [eventCount, bestResponseEvent]
  rw [Finset.sum_comm]
  simp

-- For an affine function that is `L`-Lipschitz on a convex set, a sum of differences of its values
-- at points of the set is at most `L` times the norm of the sum of the differences of the points:
-- both sums are `n` times the corresponding differences at the averages of the points.
private theorem abs_sum_sub_le {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) {L : ℝ≥0}
    {g : (Fin d → ℝ) →ᵃ[ℝ] ℝ} (hg : LipschitzOnWith L g C) {ι : Type*} (S : Finset ι)
    {p q : ι → Fin d → ℝ} (hp : ∀ i ∈ S, p i ∈ C) (hq : ∀ i ∈ S, q i ∈ C) :
    |∑ i ∈ S, (g (p i) - g (q i))| ≤ L * ‖∑ i ∈ S, (p i - q i)‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hw0 : ∀ i ∈ S, (0 : ℝ) ≤ (S.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.2 hn.le
  have hw1 : ∑ _i ∈ S, (S.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hpC := hC.sum_mem hw0 hw1 hp
  have hqC := hC.sum_mem hw0 hw1 hq
  have hlin : ∀ x y, g x - g y = g.linear (x - y) := fun x y => (g.linear_apply_vsub x y).symm
  have hsum : ∑ i ∈ S, (p i - q i) =
      (S.card : ℝ) • (∑ i ∈ S, (S.card : ℝ)⁻¹ • p i - ∑ i ∈ S, (S.card : ℝ)⁻¹ • q i) := by
    rw [← Finset.smul_sum, ← Finset.smul_sum, ← smul_sub, smul_smul, mul_inv_cancel₀ hn.ne',
      one_smul, Finset.sum_sub_distrib]
  calc |∑ i ∈ S, (g (p i) - g (q i))| = |g.linear (∑ i ∈ S, (p i - q i))| := by
        rw [map_sum]
        simp_rw [hlin]
    _ = S.card * |g (∑ i ∈ S, (S.card : ℝ)⁻¹ • p i) - g (∑ i ∈ S, (S.card : ℝ)⁻¹ • q i)| := by
        rw [hsum, map_smul, smul_eq_mul, abs_mul, abs_of_pos hn, hlin]
    _ ≤ S.card * (L * ‖∑ i ∈ S, (S.card : ℝ)⁻¹ • p i - ∑ i ∈ S, (S.card : ℝ)⁻¹ • q i‖) := by
        gcongr
        rw [← Real.dist_eq, ← dist_eq_norm]
        exact hg.dist_le_mul _ hpC _ hqC
    _ = L * ‖∑ i ∈ S, (p i - q i)‖ := by
        rw [hsum, norm_smul, Real.norm_of_nonneg hn.le]
        ring

/-- **Unbiased predictions bound the swap regret of best-responding decision makers.** Let
$(x_t, \hat s_t, s_t)_{t \le T}$ be a prediction transcript whose forecasts $\hat s_t$ and states
$s_t$ lie in a convex set $C \subseteq \mathbb R^d$ with $d \ge 1$, and let $U$ be a family of
decision makers, each with the actions $0, 1, \ldots, m$ and utilities $u(a, \cdot)$ that are affine
and $L$-Lipschitz on $C$ in the $\ell_\infty$ norm. For $u \in U$ and an action $a$, let
$E_{u,a}(x, \hat s) = \mathbf 1[\delta_u(\hat s) = a]$ be the best-response event of $a$, where
$\delta_u(\hat s)$ is the least action maximizing $u(\cdot, \hat s)$, and let
$n_T(E_{u,a}) = \sum_{t \le T} E_{u,a}(x_t, \hat s_t)$ be its count. Let
$\alpha : \mathbb R \to \mathbb R$, and suppose that the transcript is $\alpha$-unbiased with
respect to a family $\mathcal E$ of conditioning events containing every $E_{u,a}$:

$$
\Bigl| \sum_{t \le T} E(x_t, \hat s_t)\, (\hat s_{t,i} - s_{t,i}) \Bigr| \le \alpha(n_T(E))
$$

for every $E \in \mathcal E$ and every coordinate $i$. Then simultaneously every $u \in U$ that
plays its best responses $a_t = \delta_u(\hat s_t)$ has swap regret

$$
\frac{1}{T} \max_{\phi} \sum_{t \le T} \bigl(u(\phi(a_t), s_t) - u(a_t, s_t)\bigr) \le
\frac{2L}{T} \sum_a \alpha(n_T(E_{u,a})),
$$

the maximum over the maps $\phi$ from actions to actions.

The theorem does not require the page's assumptions that $C$ is compact and normalized, that the
utilities are linear (affine utilities are allowed) with values in $[0, 1]$, that $U$ is finite and
that $\mathcal E$ consists of the best-response events only. It assumes $d \ge 1$, which the page
leaves implicit.

Source: as stated on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Theorem 4.1)][noarov2025highdimensional]
(not read; unverified). -/
theorem responseSwapRegret_le_of_isUnbiased [NeZero d] {C : Set (Fin d → ℝ)} (hC : Convex ℝ C)
    {L : ℝ≥0} {U : Set (Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)}
    (hU : ∀ u ∈ U, ∀ a, LipschitzOnWith L (u a) C) {𝓔 : Set (X → (Fin d → ℝ) → ℝ)}
    (h𝓔 : ∀ u ∈ U, ∀ a, bestResponseEvent u a ∈ 𝓔) {α : ℝ → ℝ} {τ : Transcript X d T}
    (hτ : IsUnbiased α 𝓔 τ) (hf : ∀ t, τ.forecast t ∈ C) (hs : ∀ t, τ.state t ∈ C) :
    ∀ u ∈ U, responseSwapRegret u τ ≤
      2 * L * (∑ a, α (eventCount τ (bestResponseEvent u a))) / T := by
  intro u hu
  set δ : Fin T → Fin (m + 1) := fun t => bestResponse u (τ.forecast t) with hδ
  set S : Fin (m + 1) → Finset (Fin T) := fun a => Finset.univ.filter fun t => δ t = a with hS
  -- On the rounds where the best response is `a`, the summed forecast errors have norm at most
  -- `α (n_T(E_{u,a}))`.
  have herr : ∀ a, ‖∑ t ∈ S a, (τ.forecast t - τ.state t)‖ ≤
      α (eventCount τ (bestResponseEvent u a)) := by
    intro a
    have hcoord : ∀ i, (∑ t ∈ S a, (τ.forecast t - τ.state t)) i =
        ∑ t, bestResponseEvent u a (τ.context t) (τ.forecast t) *
          (τ.forecast t i - τ.state t i) := by
      intro i
      simp only [Finset.sum_apply, Pi.sub_apply, bestResponseEvent, hS, Finset.sum_filter, δ,
        ite_mul, one_mul, zero_mul]
    have hb := hτ _ (h𝓔 u hu a)
    have hα0 : 0 ≤ α (eventCount τ (bestResponseEvent u a)) :=
      (abs_nonneg _).trans (hb 0)
    refine (pi_norm_le_iff_of_nonneg hα0).2 fun i => ?_
    rw [Real.norm_eq_abs, hcoord]
    exact hb i
  -- The swap gain of the action `a` on its rounds is at most `2 L α (n_T(E_{u,a}))`.
  have hgain : ∀ a b, ∑ t ∈ S a, (u b (τ.state t) - u a (τ.state t)) ≤
      2 * L * α (eventCount τ (bestResponseEvent u a)) := by
    intro a b
    have hsplit : ∑ t ∈ S a, (u b (τ.state t) - u a (τ.state t)) =
        ∑ t ∈ S a, (u b (τ.state t) - u b (τ.forecast t)) +
          ∑ t ∈ S a, (u b (τ.forecast t) - u a (τ.forecast t)) +
            ∑ t ∈ S a, (u a (τ.forecast t) - u a (τ.state t)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have h1 : ∑ t ∈ S a, (u b (τ.state t) - u b (τ.forecast t)) ≤
        L * α (eventCount τ (bestResponseEvent u a)) := by
      refine (le_abs_self _).trans <| (abs_sum_sub_le hC (hU u hu b) (S a) (fun t _ => hs t)
        (fun t _ => hf t)).trans ?_
      gcongr
      rw [← norm_neg, ← Finset.sum_neg_distrib]
      simpa only [neg_sub] using herr a
    have h2 : ∑ t ∈ S a, (u b (τ.forecast t) - u a (τ.forecast t)) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht => sub_nonpos.2 ?_
      have hta : bestResponse u (τ.forecast t) = a := (Finset.mem_filter.1 ht).2
      have hle := le_firstArgmax (fun c => u c (τ.forecast t)) b
      rw [← bestResponse_eq, hta] at hle
      exact hle
    have h3 : ∑ t ∈ S a, (u a (τ.forecast t) - u a (τ.state t)) ≤
        L * α (eventCount τ (bestResponseEvent u a)) :=
      (le_abs_self _).trans <| (abs_sum_sub_le hC (hU u hu a) (S a) (fun t _ => hf t)
        (fun t _ => hs t)).trans (by gcongr; exact herr a)
    rw [hsplit]
    linarith
  -- The total swap gain of any remapping `φ` is at most `2 L ∑_a α (n_T(E_{u,a}))`.
  have htotal : ∀ φ : Fin (m + 1) → Fin (m + 1),
      ∑ t, (u (φ (δ t)) (τ.state t) - u (δ t) (τ.state t)) ≤
        2 * L * ∑ a, α (eventCount τ (bestResponseEvent u a)) := by
    intro φ
    rw [← Finset.sum_fiberwise Finset.univ δ, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    calc ∑ t ∈ Finset.univ.filter (fun t => δ t = a),
          (u (φ (δ t)) (τ.state t) - u (δ t) (τ.state t))
        = ∑ t ∈ S a, (u (φ a) (τ.state t) - u a (τ.state t)) :=
          Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
      _ ≤ 2 * L * α (eventCount τ (bestResponseEvent u a)) := hgain a (φ a)
  rw [responseSwapRegret]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
  simp only [swapRegret, expectedLoss]
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine Finset.le_inf' _ _ fun φ _ => ?_
  have hpure : ∀ (t : Fin T) (f : Fin (m + 1) → ℝ),
      ∑ a, (Pi.single (bestResponse u (τ.forecast t)) 1 : Fin (m + 1) → ℝ) a * f a =
        f (bestResponse u (τ.forecast t)) := by
    intro t f
    simp [Pi.single_apply]
  simp only [hpure]
  have := htotal φ
  simp only [hδ, Finset.sum_sub_distrib] at this
  simp only [Finset.sum_neg_distrib]
  linarith

/-- **Concave bias bounds give the swap regret bound $2LK\alpha(T/K)/T$.** Let
$(x_t, \hat s_t, s_t)_{t \le T}$ be a prediction transcript whose forecasts $\hat s_t$ and states
$s_t$ lie in a convex set $C \subseteq \mathbb R^d$ with $d \ge 1$, and let $U$ be a family of
decision makers, each with the $K = m + 1$ actions $0, 1, \ldots, m$ and utilities $u(a, \cdot)$
that are affine and $L$-Lipschitz on $C$ in the $\ell_\infty$ norm. For $u \in U$ and an action
$a$, let $E_{u,a}(x, \hat s) = \mathbf 1[\delta_u(\hat s) = a]$ be the best-response event of $a$,
where $\delta_u(\hat s)$ is the least action maximizing $u(\cdot, \hat s)$. Let
$\alpha : \mathbb R \to \mathbb R$ be concave on $[0, \infty)$, and suppose that the transcript is
$\alpha$-unbiased with respect to a family $\mathcal E$ of conditioning events containing every
$E_{u,a}$:

$$
\Bigl| \sum_{t \le T} E(x_t, \hat s_t)\, (\hat s_{t,i} - s_{t,i}) \Bigr| \le \alpha(n_T(E)),
\qquad n_T(E) = \sum_{t \le T} E(x_t, \hat s_t),
$$

for every $E \in \mathcal E$ and every coordinate $i$. Then simultaneously every $u \in U$ that
plays its best responses $a_t = \delta_u(\hat s_t)$ has swap regret

$$
\frac{1}{T} \max_{\phi} \sum_{t \le T} \bigl(u(\phi(a_t), s_t) - u(a_t, s_t)\bigr) \le
\frac{2 L K\, \alpha(T / K)}{T},
$$

the maximum over the maps $\phi$ from actions to actions.

The theorem does not require the page's assumptions that $C$ is compact and normalized, that the
utilities are linear (affine utilities are allowed) with values in $[0, 1]$, that $U$ is finite and
that $\mathcal E$ consists of the best-response events only, and it uses the concavity of $\alpha$
only on $[0, \infty)$. It assumes $d \ge 1$, which the page leaves implicit.

Source: as stated on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Theorem 4.1)][noarov2025highdimensional]
(not read; unverified). -/
theorem responseSwapRegret_le_of_isUnbiased_of_concaveOn [NeZero d] {C : Set (Fin d → ℝ)}
    (hC : Convex ℝ C) {L : ℝ≥0} {U : Set (Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)}
    (hU : ∀ u ∈ U, ∀ a, LipschitzOnWith L (u a) C) {𝓔 : Set (X → (Fin d → ℝ) → ℝ)}
    (h𝓔 : ∀ u ∈ U, ∀ a, bestResponseEvent u a ∈ 𝓔) {α : ℝ → ℝ}
    (hα : ConcaveOn ℝ (Set.Ici 0) α) {τ : Transcript X d T} (hτ : IsUnbiased α 𝓔 τ)
    (hf : ∀ t, τ.forecast t ∈ C) (hs : ∀ t, τ.state t ∈ C) :
    ∀ u ∈ U, responseSwapRegret u τ ≤ 2 * L * (m + 1) * α (T / (m + 1)) / T := by
  intro u hu
  refine (responseSwapRegret_le_of_isUnbiased hC hU h𝓔 hτ hf hs u hu).trans ?_
  have hK : (0 : ℝ) < m + 1 := by positivity
  have hcount : ∀ a, 0 ≤ eventCount τ (bestResponseEvent u a) := fun a =>
    Finset.sum_nonneg fun t _ => by
      simp only [bestResponseEvent]
      split_ifs <;> norm_num
  have hjensen := hα.le_map_sum (t := Finset.univ) (w := fun _ => ((m : ℝ) + 1)⁻¹)
    (p := fun a => eventCount τ (bestResponseEvent u a)) (fun _ _ => inv_nonneg.2 hK.le)
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hK.ne'])
    (fun a _ => Set.mem_Ici.2 (hcount a))
  simp only [smul_eq_mul, ← Finset.mul_sum, sum_eventCount_bestResponseEvent] at hjensen
  have hsum : ∑ a, α (eventCount τ (bestResponseEvent u a)) ≤ (m + 1) * α (T / (m + 1)) := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_le_iff₀ hK] at hjensen
    linarith [hjensen]
  rw [mul_assoc (2 * (L : ℝ)) ((m : ℝ) + 1)]
  gcongr

/-- **Bias bounds of order $\sqrt{n}$ give swap regret of order $\sqrt{K/T}$.** Let
$(x_t, \hat s_t, s_t)_{t \le T}$ be a prediction transcript whose forecasts $\hat s_t$ and states
$s_t$ lie in a convex set $C \subseteq \mathbb R^d$ with $d \ge 1$, and let $U$ be a family of
decision makers, each with the $K = m + 1$ actions $0, 1, \ldots, m$ and utilities $u(a, \cdot)$
that are affine and $L$-Lipschitz on $C$ in the $\ell_\infty$ norm. For $u \in U$ and an action
$a$, let $E_{u,a}(x, \hat s) = \mathbf 1[\delta_u(\hat s) = a]$ be the best-response event of $a$,
where $\delta_u(\hat s)$ is the least action maximizing $u(\cdot, \hat s)$. Let $c, B \ge 0$, and
suppose that the transcript is $\alpha$-unbiased for

$$
\alpha(n) = c\, \bigl(B + \sqrt{B n}\bigr)
$$

with respect to a family $\mathcal E$ of conditioning events containing every $E_{u,a}$:
$\bigl|\sum_{t \le T} E(x_t, \hat s_t)\, (\hat s_{t,i} - s_{t,i})\bigr| \le \alpha(n_T(E))$, with
$n_T(E) = \sum_{t \le T} E(x_t, \hat s_t)$, for every $E \in \mathcal E$ and every coordinate $i$.
Then simultaneously every $u \in U$ that plays its best responses $a_t = \delta_u(\hat s_t)$ has
swap regret

$$
\frac{1}{T} \max_{\phi} \sum_{t \le T} \bigl(u(\phi(a_t), s_t) - u(a_t, s_t)\bigr) \le
2 L c \left(\sqrt{\frac{K B}{T}} + \frac{K B}{T}\right),
$$

the maximum over the maps $\phi$ from actions to actions. The page takes
$B = \ln(2d|\mathcal E|T)$, which gives its rate
$O\bigl(L\sqrt{K \ln(2d|\mathcal E|T)/T} + L K \ln(2d|\mathcal E|T)/T\bigr)$.

The explicit constants and the bound for every $B \ge 0$ are derived here. The theorem does not
require the page's assumptions that $C$ is compact and normalized, that the utilities are linear
(affine utilities are allowed) with values in $[0, 1]$, that $U$ is finite and that $\mathcal E$
consists of the best-response events only. It assumes $d \ge 1$, which the page leaves implicit.

Source: as stated on the repository page [Unbiased high-dimensional predictions give downstream
decision makers no swap
regret](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/ComputerScience/machine-learning/calibration-fairness-and-language-generation/outcome-indistinguishability-and-omniprediction/high-dimensional-unbiased-prediction-swap-regret.md),
which credits [G. Noarov, R. Ramalingam, A. Roth and S. Xie, *High-Dimensional Prediction for
Sequential Decision Making* (Theorems 3.1 and 4.1)][noarov2025highdimensional]
(not read; unverified). -/
theorem responseSwapRegret_le_sqrt [NeZero d] {C : Set (Fin d → ℝ)} (hC : Convex ℝ C) {L : ℝ≥0}
    {U : Set (Fin (m + 1) → (Fin d → ℝ) →ᵃ[ℝ] ℝ)} (hU : ∀ u ∈ U, ∀ a, LipschitzOnWith L (u a) C)
    {𝓔 : Set (X → (Fin d → ℝ) → ℝ)} (h𝓔 : ∀ u ∈ U, ∀ a, bestResponseEvent u a ∈ 𝓔) {c B : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) {τ : Transcript X d T}
    (hτ : IsUnbiased (fun n => c * (B + √(B * n))) 𝓔 τ) (hf : ∀ t, τ.forecast t ∈ C)
    (hs : ∀ t, τ.state t ∈ C) :
    ∀ u ∈ U, responseSwapRegret u τ ≤ 2 * L * c * (√((m + 1) * B / T) + (m + 1) * B / T) := by
  intro u hu
  have hconc : ConcaveOn ℝ (Set.Ici 0) fun n : ℝ => c * (B + √(B * n)) := by
    have hsq : ConcaveOn ℝ (Set.Ici 0) fun n : ℝ => √(B * n) := by
      have h := (Real.strictConcaveOn_sqrt.concaveOn).smul (Real.sqrt_nonneg B)
      refine h.congr fun n hn => ?_
      simp only [smul_eq_mul]
      rw [Real.sqrt_mul hB]
    refine ((hsq.add_const B).smul hc).congr fun n _ => ?_
    simp only [smul_eq_mul, Pi.add_apply]
    ring
  refine (responseSwapRegret_le_of_isUnbiased_of_concaveOn hC hU h𝓔 hconc hτ hf hs u hu).trans
    (le_of_eq ?_)
  rcases (Nat.cast_nonneg T : (0 : ℝ) ≤ T).eq_or_lt with hT | hT
  · rw [← hT]
    simp
  have hK : (0 : ℝ) < m + 1 := by positivity
  have hkey : √((m + 1) * B / T) = (m + 1) / T * √(B * (T / (m + 1))) := by
    rw [show ((m : ℝ) + 1) * B / T = ((m + 1) / T) ^ 2 * (B * (T / (m + 1))) by
      field_simp]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hkey]
  field_simp
  ring

end Cslib.MachineLearning.UnbiasedPrediction
