/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! # Existence of Wardrop equilibria

Beckmann, McGuire and Winsten showed that a nonatomic routing instance with continuous
latencies has a Wardrop equilibrium for every nonnegative demand: the feasible flows form a
nonempty compact polytope, the *Beckmann potential* `Φ(f) = ∑ₑ ∫₀^{fₑ} ℓₑ(x) dx` is continuous
on it and so attains its minimum, and at a minimiser no traffic can be shifted from a path to a
cheaper path of the same commodity, because the derivative of `Φ` in that direction is the
difference of the two path latencies.

Only continuity of the latencies on `[0, ∞)` is used for existence. With nondecreasing
latencies, the variational inequality and a one-sided bound on each integral show that
Wardrop equilibria are exactly the minimizers. Strictly increasing latencies then determine
unique edge loads, but not necessarily unique path flows.

## Main results

* `RoutingInstance.isWardrop_iff_isMinOn_beckmannPotential`: the variational characterization
  on feasible flows, for continuous nondecreasing latencies.
* `RoutingInstance.edgeFlow_eq_of_isWardrop_of_strictMonoOn`: uniqueness of edge loads under
  strictly increasing latencies.
* `RoutingInstance.exists_isWardrop`: if every commodity has a path and the demands are
  nonnegative, some feasible flow is a Wardrop equilibrium.
* `RoutingInstance.exists_isWardrop_iff`: equilibria exist exactly at admissible demands;
  commodities without paths are admitted at zero demand.

## References

* M. Beckmann, C. B. McGuire and C. B. Winsten, *Studies in the Economics of
  Transportation*, Yale University Press, 1956.
* N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Chapter 18 (T. Roughgarden), Theorem 18.8 and Proposition 18.11.
-/

namespace MathlibExt.GameTheory.SelfishRouting

open Finset

namespace RoutingInstance

variable {E ι P : Type*} [Fintype E] [Fintype P] [DecidableEq E] [DecidableEq ι]
variable (N : RoutingInstance E ι P)

/-- The latency of edge `e` extended to negative loads by its value at `0`. -/
private noncomputable def clampedLatency (e : E) (x : ℝ) : ℝ :=
  N.latency e (max x 0)

/-- The **Beckmann potential** of a finite routing instance (Beckmann, McGuire and Winsten 1956;
Roughgarden 2007, Proposition 18.11). For a path flow `f` it is `∑ₑ ∫₀^{fₑ} ℓₑ(x) dx`, where `fₑ`
is the induced edge load. Latencies are extended constantly below zero, so the potential is
defined on all path flows and agrees with the usual integral on feasible flows. -/
noncomputable def beckmannPotential (f : P → ℝ) : ℝ :=
  ∑ e, ∫ x in (0 : ℝ)..N.edgeFlow f e, N.latency e (max x 0)

omit [DecidableEq ι] in
/-- For a nonnegative path flow `f`, the Beckmann potential is `∑ₑ ∫₀^{fₑ} ℓₑ(x) dx`, with
`fₑ` the induced edge load and `ℓₑ` the original latency (Roughgarden 2007, Proposition 18.11). -/
theorem beckmannPotential_eq_sum_integral {f : P → ℝ} (hf : ∀ p, 0 ≤ f p) :
    N.beckmannPotential f = ∑ e, ∫ x in (0 : ℝ)..N.edgeFlow f e, N.latency e x := by
  apply sum_congr rfl
  intro e _
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (N.edgeFlow_nonneg hf e)]
  intro x hx
  change N.latency e (max x 0) = N.latency e x
  rw [max_eq_left hx.1]

omit [Fintype E] [Fintype P] [DecidableEq E] [DecidableEq ι] in
private theorem continuous_clampedLatency (hℓ : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0))
    (e : E) : Continuous (N.clampedLatency e) :=
  (hℓ e).comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0

omit [Fintype E] [DecidableEq ι] in
private theorem continuous_edgeFlow (e : E) : Continuous fun f : P → ℝ => N.edgeFlow f e :=
  continuous_finsetSum _ fun p _ => continuous_apply p

omit [DecidableEq ι] in
private theorem continuous_potential (hℓ : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0)) :
    Continuous N.beckmannPotential := by
  refine continuous_finsetSum _ fun e _ => ?_
  have hF : Continuous fun y => ∫ x in (0 : ℝ)..y, N.clampedLatency e x :=
    continuous_iff_continuousAt.2 fun y =>
      ((N.continuous_clampedLatency hℓ e).integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
  exact hF.comp (N.continuous_edgeFlow e)

omit [Fintype E] [DecidableEq ι] in
private theorem edgeFlow_add_smul (f v : P → ℝ) (δ : ℝ) (e : E) :
    N.edgeFlow (f + δ • v) e = N.edgeFlow f e + δ * N.edgeFlow v e := by
  simp [edgeFlow, sum_add_distrib, mul_sum]

omit [Fintype E] [DecidableEq E] in
private theorem isCompact_feasible {r : ι → ℝ} : IsCompact {f : P → ℝ | N.IsFeasible r f} := by
  have hclosed : IsClosed {f : P → ℝ | N.IsFeasible r f} := by
    have : {f : P → ℝ | N.IsFeasible r f} =
        (⋂ p, {f : P → ℝ | 0 ≤ f p}) ∩
          ⋂ i, {f : P → ℝ | ∑ p with N.commodity p = i, f p = r i} := by
      ext f; simp [IsFeasible]
    rw [this]
    exact (isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)).inter
      (isClosed_iInter fun i =>
        isClosed_eq (continuous_finsetSum _ fun p _ => continuous_apply p) continuous_const)
  refine (isCompact_univ_pi fun p => isCompact_Icc (a := (0 : ℝ))
    (b := r (N.commodity p))).of_isClosed_subset hclosed fun f hf p _ => ⟨hf.1 p, ?_⟩
  rw [← hf.2 (N.commodity p)]
  exact single_le_sum (fun q _ => hf.1 q) (by simp)

/-- A feasible minimizer of the Beckmann potential for a fixed demand is a Wardrop equilibrium
(Roughgarden 2007, Proposition 18.11, reverse direction). It suffices that each latency is
continuous on `[0, ∞)`; this direction does not require monotonicity. -/
theorem isWardrop_of_isMinOn_beckmannPotential
    (hℓ : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0)) {r : ι → ℝ} {f : P → ℝ}
    (hf : N.IsFeasible r f) (hmin : IsMinOn N.beckmannPotential {g | N.IsFeasible r g} f) :
    N.IsWardrop f := by
  classical
  let K := {g : P → ℝ | N.IsFeasible r g}
  have hfK : f ∈ K := hf
  intro p q hpq hfp
  by_contra hlt
  push Not at hlt
  have hpq' : p ≠ q := by rintro rfl; exact lt_irrefl _ hlt
  set v : P → ℝ := Pi.single q 1 - Pi.single p 1
  set g : ℝ → ℝ := fun δ => N.beckmannPotential (f + δ • v)
  -- moving `δ ∈ [0, f p]` units from `p` to `q` keeps the flow feasible
  have hmem : ∀ δ ∈ Set.Icc (0 : ℝ) (f p), f + δ • v ∈ K := by
    rintro δ ⟨hδ0, hδ⟩
    refine ⟨fun x => ?_, fun i => ?_⟩
    · by_cases hxq : x = q
      · subst hxq
        simp [v, hpq', hfK.1 x, hδ0, add_nonneg]
      · by_cases hxp : x = p
        · subst hxp; simp [v, hxq]; linarith
        · simp [v, hxq, hxp, hfK.1 x]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      rw [hfK.2 i]
      have : ∑ x with N.commodity x = i, v x = 0 := by
        simp only [v, Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_filter, mem_univ,
          true_and, hpq]
        simp
      rw [this, mul_zero, add_zero]
  have hlocmin : IsLocalMinOn g (Set.Icc 0 (f p)) 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => by
      simpa [g] using hmin (hmem δ hδ)
  -- the derivative of the potential in the direction `v`
  set d := ∑ e, N.clampedLatency e (N.edgeFlow f e) * N.edgeFlow v e
  have hderiv : HasDerivAt g d 0 := by
    have : g = fun δ => ∑ e, ∫ x in (0 : ℝ)..(N.edgeFlow f e + δ * N.edgeFlow v e),
        N.clampedLatency e x := by
      funext δ; simp only [g, beckmannPotential, edgeFlow_add_smul, clampedLatency]
    rw [this]
    refine HasDerivAt.fun_sum fun e _ => ?_
    have hF := ((N.continuous_clampedLatency hℓ e).integral_hasStrictDerivAt 0
      (N.edgeFlow f e + 0 * N.edgeFlow v e)).hasDerivAt
    have hin : HasDerivAt (fun δ : ℝ => N.edgeFlow f e + δ * N.edgeFlow v e)
        (1 * N.edgeFlow v e) 0 :=
      HasDerivAt.const_add (N.edgeFlow f e)
        (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (N.edgeFlow v e))
    have := hF.comp 0 hin
    simpa [Function.comp_def] using this
  have hd : 0 ≤ d := by
    have hseg : segment ℝ (0 : ℝ) (0 + f p) ⊆ Set.Icc 0 (f p) := by
      rw [zero_add, segment_eq_Icc hfp.le]
    have := hlocmin.hasFDerivWithinAt_nonneg hderiv.hasFDerivAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset hseg)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hfp
  have hdeq : d = N.pathLatency f q - N.pathLatency f p := by
    have hclamp : ∀ e, N.clampedLatency e (N.edgeFlow f e) = N.latency e (N.edgeFlow f e) :=
      fun e => by simp [clampedLatency, max_eq_left (edgeFlow_nonneg hfK.1 e)]
    simp only [d, hclamp]
    rw [← sum_pathLatency_mul]
    simp [v, mul_sub, sum_sub_distrib, Pi.single_apply]
  linarith

private theorem mul_sub_le_intervalIntegral_of_monotone {ℓ : ℝ → ℝ} (hc : Continuous ℓ)
    (hm : Monotone ℓ) (x y : ℝ) : ℓ x * (y - x) ≤ ∫ t in x..y, ℓ t := by
  rcases le_total x y with h | h
  · have hconst : Continuous fun _ : ℝ => ℓ x := continuous_const
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h
      (hconst.intervalIntegrable x y) (hc.intervalIntegrable x y) (fun t ht => hm ht.1)
    simpa [smul_eq_mul, mul_comm] using hle
  · have hconst : Continuous fun _ : ℝ => ℓ x := continuous_const
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h
      (hc.intervalIntegrable y x) (hconst.intervalIntegrable y x) (fun t ht => hm ht.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    rw [intervalIntegral.integral_symm y x]
    nlinarith only [hle]

/-- If a nonnegative path flow `f` meets the demand and is a Wardrop equilibrium, then it
minimizes the Beckmann potential among nonnegative flows meeting that demand. The latencies
must be continuous and nondecreasing on `[0, ∞)` (Roughgarden 2007, Proposition 18.11). -/
theorem isMinOn_beckmannPotential_of_isWardrop [Finite ι]
    (hℓ : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0))
    (hmono : ∀ e, MonotoneOn (N.latency e) (Set.Ici 0)) {r : ι → ℝ} {f : P → ℝ}
    (hf : N.IsFeasible r f) (hW : N.IsWardrop f) :
    IsMinOn N.beckmannPotential {g | N.IsFeasible r g} f := by
  intro g hg
  have hg' : N.IsFeasible r g := hg
  have hvar := hW.cost_le_sum_latency_mul_edgeFlow hf hg'
  have hsum : 0 ≤ ∑ e, N.latency e (N.edgeFlow f e) * (N.edgeFlow g e - N.edgeFlow f e) := by
    simpa only [mul_sub, sum_sub_distrib, cost] using sub_nonneg.mpr hvar
  apply sub_nonneg.mp
  rw [beckmannPotential, beckmannPotential, ← sum_sub_distrib]
  refine hsum.trans (sum_le_sum fun e _ => ?_)
  have hc := N.continuous_clampedLatency hℓ e
  have hm : Monotone (N.clampedLatency e) := by
    intro a b hab
    exact hmono e (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have ht := mul_sub_le_intervalIntegral_of_monotone hc hm (N.edgeFlow f e) (N.edgeFlow g e)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 (N.edgeFlow f e))
    (hc.intervalIntegrable (N.edgeFlow f e) (N.edgeFlow g e))
  have he : N.clampedLatency e (N.edgeFlow f e) = N.latency e (N.edgeFlow f e) :=
    by rw [clampedLatency, max_eq_left (N.edgeFlow_nonneg hf.1 e)]
  rw [he] at ht
  change _ ≤ (∫ x in (0 : ℝ)..N.edgeFlow g e, N.clampedLatency e x) -
    ∫ x in (0 : ℝ)..N.edgeFlow f e, N.clampedLatency e x
  linarith only [ht, hsplit]

/-- For finite nonatomic routing with no edge capacities, a feasible path flow `f` is a
Wardrop equilibrium exactly when it minimizes `∑ₑ ∫₀^{fₑ} ℓₑ(x) dx` over nonnegative path flows
meeting the same demands. Here `fₑ` is the induced edge load and the latencies are continuous
and nondecreasing on `[0, ∞)` (Roughgarden 2007, Proposition 18.11). -/
theorem isWardrop_iff_isMinOn_beckmannPotential [Finite ι]
    (hℓ : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0))
    (hmono : ∀ e, MonotoneOn (N.latency e) (Set.Ici 0)) {r : ι → ℝ} {f : P → ℝ}
    (hf : N.IsFeasible r f) : N.IsWardrop f ↔
      IsMinOn N.beckmannPotential {g | N.IsFeasible r g} f :=
  ⟨N.isMinOn_beckmannPotential_of_isWardrop hℓ hmono hf,
    N.isWardrop_of_isMinOn_beckmannPotential hℓ hf⟩

omit [Fintype E] in
/-- For strictly increasing edge latencies on `[0, ∞)`, two Wardrop equilibria with
nonnegative path flows meeting the same demand have identical edge loads
(Roughgarden 2007, Theorem 18.8(b)). -/
theorem edgeFlow_eq_of_isWardrop_of_strictMonoOn [Finite ι] [Finite E]
    (hstrict : ∀ e, StrictMonoOn (N.latency e) (Set.Ici 0)) {r : ι → ℝ} {f g : P → ℝ}
    (hf : N.IsFeasible r f) (hg : N.IsFeasible r g) (hWf : N.IsWardrop f) (hWg : N.IsWardrop g) :
    N.edgeFlow f = N.edgeFlow g := by
  funext e
  exact (hstrict e).injOn (N.edgeFlow_nonneg hf.1 e) (N.edgeFlow_nonneg hg.1 e)
    (hWf.latency_edgeFlow_eq (fun e => (hstrict e).monotoneOn) hf hWg hg e)

omit [Fintype E] in
/-- **Existence of Wardrop equilibria** (Beckmann, McGuire and Winsten 1956; see also
Roughgarden 2007, Theorem 18.8). If every latency is continuous on `[0, ∞)`, every commodity
has at least one path and every demand is nonnegative, then some feasible flow is a Wardrop
equilibrium. The proof minimizes `∑ₑ ∫₀^{fₑ} ℓₑ(x) dx` over the compact set of nonnegative path
flows meeting the demands. -/
theorem exists_isWardrop [Finite E] (hℓ : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0)) {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hpath : ∀ i, ∃ p, N.commodity p = i) :
    ∃ f, N.IsFeasible r f ∧ N.IsWardrop f := by
  classical
  cases nonempty_fintype E
  choose pth hpth using hpath
  set K := {f : P → ℝ | N.IsFeasible r f}
  have hne : K.Nonempty := by
    refine ⟨fun p => if pth (N.commodity p) = p then r (N.commodity p) else 0,
      fun p => by dsimp only; split_ifs <;> simp [hr], fun i => ?_⟩
    have h : ∀ p ∈ univ.filter (fun p => N.commodity p = i),
        (if pth (N.commodity p) = p then r (N.commodity p) else 0) =
          if pth i = p then r i else 0 := by
      intro p hp; rw [(mem_filter.1 hp).2]
    dsimp only
    rw [sum_congr rfl h, sum_ite_eq]
    simp [hpth]
  obtain ⟨f, hfK, hmin⟩ := N.isCompact_feasible.exists_isMinOn hne
    (N.continuous_potential hℓ).continuousOn
  exact ⟨f, hfK, N.isWardrop_of_isMinOn_beckmannPotential hℓ hfK hmin⟩

omit [Fintype E] in
/-- **Wardrop equilibria exist exactly at admissible demands.** If every latency is continuous
on `[0, ∞)`, some flow feasible for the demand `r` is a Wardrop equilibrium exactly when `r` is
nonnegative and vanishes on every commodity that no path serves. This is the admission
condition of `exists_isFeasible_iff`, so under continuity an equilibrium exists whenever a
feasible flow does. It drops the hypothesis of `exists_isWardrop` that every commodity has a
path: a commodity without paths is admitted at zero demand, and positive demand on it admits no
feasible flow at all. The equilibrium notion is `IsWardrop`, unchanged.

Physical reading: on the OD instance of given link-simple routes — `commodity p` the OD
pair `(orig p, dest p)`, edge sets `(edges p).toFinset`, link travel times `t`, over finitely
many links — a user equilibrium meeting the OD demand table `r` exists exactly when `r` is
nonnegative and zero on every OD pair that no given route joins. On link-simple routes the
set-based edge flow and path latency are the traversal-count volume and the route travel time
(`RoutingInstance.edgeFlow_eq_edgeVolume` and `RoutingInstance.pathLatency_eq_sum_map` in
`MathlibExt.GameTheory.SelfishRoutingArcWalkBridge`). Demand and path flows are in one
vehicle-flow unit, travel times in one time unit. -/
theorem exists_isWardrop_iff
    [Finite E] (hℓ : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0)) (r : ι → ℝ) :
    (∃ f, N.IsFeasible r f ∧ N.IsWardrop f) ↔
      (∀ i, 0 ≤ r i) ∧ ∀ i, (∀ p, N.commodity p ≠ i) → r i = 0 := by
  constructor
  · rintro ⟨f, hf, hw⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [← hf.2 i]
      exact Finset.sum_nonneg (fun p _ => hf.1 p)
    · rw [← hf.2 i]
      have hempty : Finset.univ.filter (fun p => N.commodity p = i) = ∅ :=
        Finset.filter_false_of_mem (fun p _ hp => hi p hp)
      rw [hempty, Finset.sum_empty]
  · rintro ⟨hr, h0⟩
    let S : Set ι := {i | ∃ p, N.commodity p = i}
    have hmem : ∀ p : P, N.commodity p ∈ S := by
      intro p
      exact ⟨p, rfl⟩
    let M : RoutingInstance E S P :=
      { commodity := fun p => ⟨N.commodity p, hmem p⟩
        edges := N.edges
        latency := N.latency }
    have hpaths : ∀ s : ↥S, ∃ p, M.commodity p = s := by
      intro s
      have hex : ∃ p, N.commodity p = s.val := s.property
      obtain ⟨p, hp⟩ := hex
      exact ⟨p, Subtype.ext hp⟩
    obtain ⟨f, hfM, hwM⟩ :=
      M.exists_isWardrop hℓ (r := fun s => r s.val) (fun s => hr s.val) hpaths
    refine ⟨f, ⟨hfM.1, fun i => ?_⟩, fun p q hpq hpos => hwM p q (Subtype.ext hpq) hpos⟩
    by_cases hi : ∃ p, N.commodity p = i
    · have hMs := hfM.2 ⟨i, hi⟩
      have hset : Finset.univ.filter (fun p => N.commodity p = i)
          = Finset.univ.filter (fun p => M.commodity p = ⟨i, hi⟩) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          exact Subtype.ext h
        · intro h
          exact congrArg Subtype.val h
      rw [hset]
      exact hMs
    · have hri : r i = 0 := h0 i (fun p hp => hi ⟨p, hp⟩)
      have hempty : Finset.univ.filter (fun p => N.commodity p = i) = ∅ :=
        Finset.filter_false_of_mem (fun p _ hp => hi ⟨p, hp⟩)
      rw [hempty, Finset.sum_empty, hri]

/-- **Wardrop equilibria minimize the Beckmann potential.**

In a finite nonatomic routing instance without edge capacities and with real demands `r`,
continuous nondecreasing latencies on `[0, ∞)` characterize
Wardrop equilibria as global minimizers of the Beckmann potential over feasible
flows. On feasible flows, `beckmannPotential_eq_sum_integral` identifies the
existing potential with `∑ e, ∫ x in 0..N.edgeFlow f e, N.latency e x`.

If every latency is strictly increasing on `[0, ∞)`, any two feasible Wardrop equilibria for
the same demand have identical edge flows.

Source: N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press, 2007, chapter 18 (T. Roughgarden), Theorem 18.8 and Proposition 18.11.
Roughgarden assumes nonnegative demands and nonnegative edge costs (for any feasible flow,
nonnegativity of `r` follows automatically from feasibility); the statement without a separate
demand-sign premise is derived here. Proposition 18.11 gives the minimizer characterization,
and Theorem 18.8(b) gives equality of equilibrium edge costs; strict increase then gives equality of
edge loads. -/
theorem isWardrop_iff_isMinOn_beckmannPotential_and_edgeFlow_unique [Finite ι] (r : ι → ℝ)
    (hcont : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0))
    (hmono : ∀ e, MonotoneOn (N.latency e) (Set.Ici 0)) :
    (∀ f : P → ℝ, N.IsFeasible r f →
      (N.IsWardrop f ↔ IsMinOn N.beckmannPotential {g | N.IsFeasible r g} f)) ∧
    ((∀ e, StrictMonoOn (N.latency e) (Set.Ici 0)) →
      ∀ f g : P → ℝ, N.IsFeasible r f → N.IsFeasible r g → N.IsWardrop f → N.IsWardrop g →
      N.edgeFlow f = N.edgeFlow g) :=
  ⟨fun _ hf => N.isWardrop_iff_isMinOn_beckmannPotential hcont hmono hf,
   fun hstrict _ _ hf hg hWf hWg =>
     N.edgeFlow_eq_of_isWardrop_of_strictMonoOn hstrict hf hg hWf hWg⟩

end RoutingInstance

end MathlibExt.GameTheory.SelfishRouting
