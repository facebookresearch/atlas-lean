/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ScreeningMoralHazard
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A single contract dominates any bounded menu under multiplicative separability

In the model of screening with moral hazard under limited liability (`Model`), Gottlieb and Moreira
argue, for feasible Borel-measurable mechanisms under their Assumption 1, that under multiplicative
separability a mechanism is dominated, type by type, by a mechanism that offers a single contract.
Here this is proved for every bounded mechanism over a compact space of efforts.

## Main results

* `single_contract_dominates_bounded_menu`: the theorem.

## Implementation notes

Under multiplicative separability, with direction `h` and function `I`, switching type `θ`'s
effort from `e` to `e'` changes its payoff under a contract `u` by
`[I(e, θ) - I(e', θ)] H(u) - (c^θ_{e'} - c^θ_e)` and the principal's payoff by
`[I(e, θ) - I(e', θ)] (H(x) - H(u))`, where `H(u) = ∑_i h_i u_i`. Incentive compatibility holds
against every contract in the closure of the menu `{w^θ}`, which is compact as the menu is bounded.
If there are no types, take the zero contract. In the following cases assume at least one type.
If `H(w^θ) ≤ H(x)` for every type, the single contract is a maximizer of `H` on that closure; if
`H(w^θ) ≥ H(x)` for every type, it is the same for `-h` and `-I`; otherwise it is a scaled contract
`α w^θ̂`, `α ∈ [0, 1]`, with `H(α w^θ̂) = H(x)`. Each type takes an effort maximizing its payoff,
which exists as its payoffs form a compact image of the compact space of efforts.

## References

* [D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*
  (Section 2.1, Theorem 1; Appendix A, Lemma 1 and the proof of Theorem 1,
  Cases 1–3)][gottlieb2022simple]
-/

@[expose] public section

namespace Domains.Economics.ScreeningMoralHazardBoundedMenus

open Finset Set
open Domains.Economics.ScreeningMoralHazard

variable {Θ E : Type*} {N : ℕ} [TopologicalSpace E] {M : Model Θ E N} {h : Fin N → ℝ}
  {I : E → Θ → ℝ}

-- `main`'s `Model.agentPayoff_sub_agentPayoff`, in the form used here.
private theorem agentPayoff_sub
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i)
    (θ : Θ) (e e' : E) (u : Fin N → ℝ) :
    M.agentPayoff θ e' u - M.agentPayoff θ e u =
      (I e θ - I e' θ) * ∑ i, h i * u i - (M.cost θ e' - M.cost θ e) := by
  rw [M.agentPayoff_sub_agentPayoff hMS θ e' e u]
  ring

-- `main`'s `Model.principalPayoff_sub_principalPayoff`, in the form used here.
private theorem principalPayoff_sub
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i)
    (θ : Θ) (e e' : E) (u : Fin N → ℝ) :
    M.principalPayoff θ e' u - M.principalPayoff θ e u =
      (I e θ - I e' θ) * (∑ i, h i * M.output i - ∑ i, h i * u i) := by
  rw [M.principalPayoff_sub_principalPayoff hMS θ e' e u]
  simp only [mul_sub, sum_sub_distrib]
  ring

private theorem continuous_agentPayoff_contract (M : Model Θ E N) (θ : Θ) (e : E) :
    Continuous fun u : Fin N → ℝ => M.agentPayoff θ e u := by
  simp only [Model.agentPayoff]
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).sub
    continuous_const

private theorem continuous_agentPayoff_effort (M : Model Θ E N) (θ : Θ) (u : Fin N → ℝ) :
    Continuous fun e => M.agentPayoff θ e u := by
  simp only [Model.agentPayoff]
  exact (continuous_finsetSum _ fun i _ => (M.continuous_prob θ i).mul continuous_const).sub
    (M.continuous_cost θ)

-- Incentive compatibility holds against every contract in the closure of the menu.
private theorem agentPayoff_le_of_mem_closure (m : Mechanism M) (θ : Θ) (e' : E)
    {u : Fin N → ℝ} (hu : u ∈ closure (range m.contract)) :
    M.agentPayoff θ e' u ≤ M.agentPayoff θ (m.effort θ) (m.contract θ) := by
  have hsub : range m.contract ⊆
      {v | M.agentPayoff θ e' v ≤ M.agentPayoff θ (m.effort θ) (m.contract θ)} := by
    rintro _ ⟨θ', rfl⟩
    exact m.incentiveCompatible θ θ' e'
  exact closure_minimal hsub (isClosed_le (continuous_agentPayoff_contract M θ e')
    continuous_const) hu

-- The first case: `H(w^θ) ≤ H(x)` for every type.
private theorem exists_of_le [Nonempty Θ]
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i)
    (m : Mechanism M) (hScpt : IsCompact (closure (range m.contract)))
    (hS0 : ∀ u ∈ closure (range m.contract), ∀ i, 0 ≤ u i)
    (hmax : ∀ θ u, ∃ e, ∀ e', M.agentPayoff θ e' u ≤ M.agentPayoff θ e u)
    (hcase : ∀ θ, ∑ i, h i * m.contract θ i ≤ ∑ i, h i * M.output i) :
    ∃ (w : Fin N → ℝ) (e : Θ → E), (∀ i, 0 ≤ w i) ∧ ∀ θ,
      (∀ e', M.agentPayoff θ e' w ≤ M.agentPayoff θ (e θ) w) ∧
        M.principalPayoff θ (m.effort θ) (m.contract θ) ≤ M.principalPayoff θ (e θ) w := by
  classical
  have hSne : (closure (range m.contract)).Nonempty := (range_nonempty _).mono subset_closure
  have hHc : Continuous fun u : Fin N → ℝ => ∑ i, h i * u i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨w, hwS, hwmax⟩ := hScpt.exists_isMaxOn hSne hHc.continuousOn
  have hw0 (i : Fin N) : 0 ≤ w i := hS0 w hwS i
  have hwx : ∑ i, h i * w i ≤ ∑ i, h i * M.output i :=
    closure_minimal (t := {u : Fin N → ℝ | ∑ i, h i * u i ≤ ∑ i, h i * M.output i})
      (by rintro _ ⟨θ, rfl⟩; exact hcase θ) (isClosed_le hHc continuous_const) hwS
  have hge (θ : Θ) : ∑ i, h i * m.contract θ i ≤ ∑ i, h i * w i :=
    isMaxOn_iff.1 hwmax _ (subset_closure (mem_range_self θ))
  let e : Θ → E := fun θ => if ∑ i, h i * w i = ∑ i, h i * m.contract θ i then m.effort θ
    else (hmax θ w).choose
  refine ⟨w, e, hw0, fun θ => ?_⟩
  -- The principal gets at least as much from `e(θ)` under `w` as under `w^θ`.
  have hcl := agentPayoff_le_of_mem_closure m θ (m.effort θ) hwS
  have hprin : M.principalPayoff θ (m.effort θ) (m.contract θ) ≤
      M.principalPayoff θ (m.effort θ) w := by
    simp only [Model.agentPayoff] at hcl
    simp only [Model.principalPayoff, mul_sub, sum_sub_distrib]
    linarith
  by_cases heq : ∑ i, h i * w i = ∑ i, h i * m.contract θ i
  · have he : e θ = m.effort θ := by simp only [e, heq, ↓reduceIte]
    rw [he]
    refine ⟨fun e' => ?_, hprin⟩
    have d1 := agentPayoff_sub hMS θ (m.effort θ) e' w
    have d2 := agentPayoff_sub hMS θ (m.effort θ) e' (m.contract θ)
    have hic := m.incentiveCompatible θ θ e'
    rw [heq] at d1
    linarith
  · have he : e θ = (hmax θ w).choose := by simp only [e, heq, ↓reduceIte]
    rw [he]
    have hplus := (hmax θ w).choose_spec
    set ep := (hmax θ w).choose
    refine ⟨hplus, ?_⟩
    have hlt : ∑ i, h i * m.contract θ i < ∑ i, h i * w i := lt_of_le_of_ne (hge θ) (Ne.symm heq)
    have d1 := agentPayoff_sub hMS θ (m.effort θ) ep (m.contract θ)
    have d2 := agentPayoff_sub hMS θ (m.effort θ) ep w
    have i1 := m.incentiveCompatible θ θ ep
    have i2 := hplus (m.effort θ)
    have hprod : 0 ≤ (I (m.effort θ) θ - I ep θ) *
        (∑ i, h i * w i - ∑ i, h i * m.contract θ i) := by
      rw [mul_sub]
      linarith
    have hI : 0 ≤ I (m.effort θ) θ - I ep θ := by
      by_contra hneg
      have : (I (m.effort θ) θ - I ep θ) * (∑ i, h i * w i - ∑ i, h i * m.contract θ i) < 0 :=
        mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith)
      linarith
    have p1 := principalPayoff_sub hMS θ (m.effort θ) ep w
    have : 0 ≤ (I (m.effort θ) θ - I ep θ) * (∑ i, h i * M.output i - ∑ i, h i * w i) :=
      mul_nonneg hI (by linarith)
    linarith

-- The third case: a scaled contract `α w^θ₀`, `α ∈ [0, 1]`, with `H(α w^θ₀) = H(x)`.
private theorem exists_of_scaled
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i)
    (m : Mechanism M) (hmax : ∀ θ u, ∃ e, ∀ e', M.agentPayoff θ e' u ≤ M.agentPayoff θ e u)
    (θ₀ : Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hH : ∑ i, h i * (α * m.contract θ₀ i) = ∑ i, h i * M.output i) :
    ∃ (w : Fin N → ℝ) (e : Θ → E), (∀ i, 0 ≤ w i) ∧ ∀ θ,
      (∀ e', M.agentPayoff θ e' w ≤ M.agentPayoff θ (e θ) w) ∧
        M.principalPayoff θ (m.effort θ) (m.contract θ) ≤ M.principalPayoff θ (e θ) w := by
  classical
  refine ⟨fun i => α * m.contract θ₀ i,
    fun θ => (hmax θ fun i => α * m.contract θ₀ i).choose,
    fun i => mul_nonneg hα0 (m.limitedLiability θ₀ i), fun θ =>
      ⟨(hmax θ fun i => α * m.contract θ₀ i).choose_spec, ?_⟩⟩
  set ep := (hmax θ fun i => α * m.contract θ₀ i).choose
  have p1 := principalPayoff_sub hMS θ (m.effort θ) ep fun i => α * m.contract θ₀ i
  rw [hH, sub_self, mul_zero] at p1
  have hic := m.incentiveCompatible θ θ₀ (m.effort θ)
  have hnn : 0 ≤ ∑ i, M.prob θ (m.effort θ) i * m.contract θ₀ i :=
    sum_nonneg fun i _ => mul_nonneg (M.prob_nonneg _ _ _) (m.limitedLiability θ₀ i)
  have hsc : ∑ i, M.prob θ (m.effort θ) i * (α * m.contract θ₀ i) =
      α * ∑ i, M.prob θ (m.effort θ) i * m.contract θ₀ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hle : α * ∑ i, M.prob θ (m.effort θ) i * m.contract θ₀ i ≤
      ∑ i, M.prob θ (m.effort θ) i * m.contract θ₀ i := by
    nlinarith
  simp only [Model.agentPayoff] at hic
  have hprin : M.principalPayoff θ (m.effort θ) (m.contract θ) ≤
      M.principalPayoff θ (m.effort θ) fun i => α * m.contract θ₀ i := by
    simp only [Model.principalPayoff, mul_sub, sum_sub_distrib]
    linarith
  linarith

/-- **A single contract dominates any bounded menu under multiplicative separability.** Consider
a model $M$ of screening with moral hazard under limited liability whose efforts form a compact
space: a set $\Theta$ of types, efforts $e$, and outputs $x_1 < \dots < x_N$, which a type-$\theta$
agent who exerts effort $e$ produces with the probabilities $p^\theta_{e,i}$, at the cost
$c^\theta_e$, with probabilities and costs continuous in the effort. For each type there is an
effort of nonpositive cost. A contract $w$ pays $w_i$ on
output $x_i$; the agent's payoff is $v^\theta_e(w) = \sum_i p^\theta_{e,i} w_i - c^\theta_e$
(`agentPayoff`) and the principal's is
$u^\theta_e(w) = \sum_i p^\theta_{e,i} (x_i - w_i)$ (`principalPayoff`). A mechanism assigns to each
type $\theta$ a contract $w^\theta$ with nonnegative payments and an effort $e(\theta)$, such that
no type gains by reporting another type or exerting another effort; it is bounded if some real
number bounds all its payments (`Mechanism.IsBounded`). Let the probabilities be multiplicatively
separable with direction $h$ and function $I$:
$p^\theta_{e,i} - p^\theta_{\tilde e,i} = [I(\tilde e, \theta) - I(e, \theta)]\, h_i$ for all
efforts $e$, $\tilde e$, types $\theta$ and outputs $i$.

Let $(w, e)$ be a bounded mechanism. Then there are a contract $\bar w$ with nonnegative payments
and a mechanism that offers it to every type (`Mechanism.OffersSingleContract`), with efforts
$\bar e(\theta)$, such that for every type $\theta$ the effort $\bar e(\theta)$ maximizes
$v^\theta_\cdot(\bar w)$ over the efforts and
$u^\theta_{\bar e(\theta)}(\bar w) \ge u^\theta_{e(\theta)}(w^\theta)$.

Source's version: Gottlieb and Moreira give the argument, in their proof of Theorem 1, for a
feasible mechanism, a pair of Borel-measurable functions satisfying (IC), (IR) and (LL), which
their Lemma 1 lets them take bounded, under their Assumption 1 (a probability measure on the
types, probabilities and costs continuous in the effort and the type, and probabilities bounded
below by some $\underline p > 0$) and with a compact metric space of efforts. Here the mechanism is
any bounded mechanism, measurable or not, the efforts form any compact space, and the measure, the
continuity in the type and the bound $\underline p$ are not used.

Source: [D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*
(Section 2.1, Theorem 1; Appendix A, Lemma 1 and the proof of Theorem 1,
Cases 1–3)][gottlieb2022simple]. -/
theorem single_contract_dominates_bounded_menu [CompactSpace E] (M : Model Θ E N)
    {h : Fin N → ℝ} {I : E → Θ → ℝ}
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i)
    (m : Mechanism M) (hb : m.IsBounded) :
    ∃ (m' : Mechanism M) (w : Fin N → ℝ), (∀ i, 0 ≤ w i) ∧ m'.OffersSingleContract w ∧ ∀ θ,
      (∀ e', M.agentPayoff θ e' w ≤ M.agentPayoff θ (m'.effort θ) w) ∧
        M.principalPayoff θ (m.effort θ) (m.contract θ) ≤ M.principalPayoff θ (m'.effort θ) w := by
  suffices hex : ∃ (w : Fin N → ℝ) (e : Θ → E), (∀ i, 0 ≤ w i) ∧ ∀ θ,
      (∀ e', M.agentPayoff θ e' w ≤ M.agentPayoff θ (e θ) w) ∧
        M.principalPayoff θ (m.effort θ) (m.contract θ) ≤ M.principalPayoff θ (e θ) w by
    obtain ⟨w, e, hw, he⟩ := hex
    exact ⟨⟨fun _ => w, e, fun _ i => hw i, fun θ _ e' => (he θ).1 e'⟩, w, hw, fun _ => rfl, he⟩
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · exact ⟨0, fun θ => isEmptyElim θ, fun _ => le_rfl, fun θ => isEmptyElim θ⟩
  -- The closure of the menu is closed and bounded, so compact (Heine–Borel).
  obtain ⟨B, hB⟩ := hb
  have hSsub : closure (range m.contract) ⊆ Icc 0 (fun _ => B) :=
    closure_minimal (by
      rintro _ ⟨θ, rfl⟩
      exact ⟨fun i => m.limitedLiability θ i, fun i => hB θ i⟩) isClosed_Icc
  have hScpt : IsCompact (closure (range m.contract)) :=
    Metric.isCompact_iff_isClosed_bounded.2
      ⟨isClosed_closure, (Metric.isBounded_Icc 0 fun _ => B).subset hSsub⟩
  have hS0 (u : Fin N → ℝ) (hu : u ∈ closure (range m.contract)) (i : Fin N) : 0 ≤ u i :=
    (hSsub hu).1 i
  -- Each type's payoffs under a contract form a compact image of the efforts, which contains
  -- its greatest element.
  have hmax (θ : Θ) (u : Fin N → ℝ) :
      ∃ e, ∀ e', M.agentPayoff θ e' u ≤ M.agentPayoff θ e u := by
    obtain ⟨e₀, -⟩ := M.exists_cost_nonpos θ
    have : Nonempty E := ⟨e₀⟩
    obtain ⟨_, ⟨e, rfl⟩, he⟩ :=
      (isCompact_range (continuous_agentPayoff_effort M θ u)).exists_isGreatest (range_nonempty _)
    exact ⟨e, fun e' => he (mem_range_self e')⟩
  by_cases h1 : ∀ θ, ∑ i, h i * m.contract θ i ≤ ∑ i, h i * M.output i
  · exact exists_of_le hMS m hScpt hS0 hmax h1
  by_cases h2 : ∀ θ, ∑ i, h i * M.output i ≤ ∑ i, h i * m.contract θ i
  · have hMS' : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i =
        ((fun e θ => -I e θ) e' θ - (fun e θ => -I e θ) e θ) * (fun i => -h i) i :=
      fun e e' θ i => by
        rw [hMS]
        ring
    refine exists_of_le hMS' m hScpt hS0 hmax fun θ => ?_
    simp only [neg_mul, sum_neg_distrib, neg_le_neg_iff]
    exact h2 θ
  simp only [not_forall, not_le] at h1 h2
  obtain ⟨θm, hm⟩ := h1
  obtain ⟨θp, hp⟩ := h2
  rcases le_or_gt 0 (∑ i, h i * M.output i) with hx | hx
  · have hpos : 0 < ∑ i, h i * m.contract θm i := lt_of_le_of_lt hx hm
    refine exists_of_scaled hMS m hmax θm (div_nonneg hx hpos.le) ((div_le_one hpos).2 hm.le) ?_
    have : ∑ i, h i * ((∑ j, h j * M.output j) / (∑ j, h j * m.contract θm j) *
        m.contract θm i) = (∑ j, h j * M.output j) / (∑ j, h j * m.contract θm j) *
          ∑ i, h i * m.contract θm i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this, div_mul_cancel₀ _ hpos.ne']
  · have hneg : ∑ i, h i * m.contract θp i < 0 := lt_trans hp hx
    refine exists_of_scaled hMS m hmax θp (div_nonneg_of_nonpos hx.le hneg.le)
      ((div_le_one_of_neg hneg).2 hp.le) ?_
    have : ∑ i, h i * ((∑ j, h j * M.output j) / (∑ j, h j * m.contract θp j) *
        m.contract θp i) = (∑ j, h j * M.output j) / (∑ j, h j * m.contract θp j) *
          ∑ i, h i * m.contract θp i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this, div_mul_cancel₀ _ hneg.ne]

end Domains.Economics.ScreeningMoralHazardBoundedMenus
