/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Cusps and changes of fold orientation

The flow orients the center line at an ordinary fold. We compare these directions in the
ambient state space, using local coordinates so that a closed curve needs no global frame.

The hypotheses are local data along the fold curve, not an existence theorem for center
manifolds. In particular, `Chart.flow` relates the scalar velocity to the given vector
field. The count does not require assumptions on the transverse eigenvalues once the
center charts are given.
-/

@[expose] public noncomputable section

open Set Filter NormedSpace
open scoped Topology ContDiff

namespace FoldOrientation

/-- The two model parameters. -/
abbrev Parameters := ℝ × ℝ

/-- A curve of equilibria of a two-parameter family. `site` records state and parameters.
The local models below specify which points are cusps and how the flow orients the line
elsewhere. The value of `direction` at a cusp is immaterial. -/
structure Curve (C E : Type*) [TopologicalSpace C] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The vector field at each parameter. -/
  field : Parameters → E → E
  /-- Smooth dependence on parameters and state. -/
  smooth : ContDiff ℝ ∞ (Function.uncurry field)
  /-- A point of the curve gives a state and its two parameters. -/
  site : C → E × Parameters
  /-- The curve has the topology inherited from state-parameter space. -/
  embedded : Topology.IsEmbedding site
  /-- The curve lies in the catastrophe manifold. -/
  rest : ∀ p, field (site p).2 (site p).1 = 0
  /-- The cusp points of the curve. -/
  cusps : Set C
  /-- The unit vector pointing in the direction of the flow at an ordinary fold. -/
  direction : C → E

variable {C E : Type*} [TopologicalSpace C] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Curve

variable (F : Curve C E)

/-- The catastrophe manifold as a set, with projection to the second coordinate. -/
def equilibria : Set (E × Parameters) := {z | F.field z.2 z.1 = 0}

/-- The center direction at a simple fold is the kernel of the state Jacobian. -/
def line (p : C) : Set E := {v | fderiv ℝ (F.field (F.site p).2) (F.site p).1 v = 0}

/-- Points with opposite nonzero one-sided limits of the oriented tangent in a local
parameter through the point. A two-sided parameter excludes endpoints. -/
def switches : Set C := {p | ∃ e : OpenPartialHomeomorph ℝ C, 0 ∈ e.source ∧ e 0 = p ∧
  ∃ v ∈ F.line p, v ≠ 0 ∧ Tendsto (F.direction ∘ e) (𝓝[<] 0) (𝓝 (-v)) ∧
    Tendsto (F.direction ∘ e) (𝓝[>] 0) (𝓝 v)}

/-- Center coordinates over an arc of the fold curve. The coordinate `t` locates an
equilibrium and `h` is displacement from it along its one-dimensional center manifold.
The reduced velocity is specified by the vector field, not by a choice of orientation. -/
structure Chart (p : C) where
  /-- Local parameter on the fold curve. -/
  arc : OpenPartialHomeomorph ℝ C
  /-- The parameter origin represents `p`. -/
  center : arc 0 = p
  /-- Radius of a coordinate rectangle. -/
  δ : ℝ
  /-- The rectangle contains a neighborhood of the origin. -/
  pos : 0 < δ
  /-- The base interval is inside the chart. -/
  domain : Ioo (-δ) δ ⊆ arc.source
  /-- Center-manifold coordinates at the fixed parameter of each equilibrium. -/
  state : ℝ → ℝ → E
  /-- Velocity in these coordinates. -/
  speed : ℝ → ℝ → ℝ
  /-- The reduced velocity is jointly continuous. -/
  continuous : ContinuousOn (Function.uncurry speed) (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
  /-- Zero displacement is the equilibrium. -/
  base : ∀ t ∈ Ioo (-δ) δ, state t 0 = (F.site (arc t)).1
  /-- Distinct displacements give distinct states. -/
  injective : ∀ t ∈ Ioo (-δ) δ, InjOn (state t) (Ioo (-δ) δ)
  /-- Differentiability along each center manifold. -/
  regular : ∀ t ∈ Ioo (-δ) δ, ∀ h ∈ Ioo (-δ) δ, DifferentiableAt ℝ (state t) h
  /-- Tangent vectors vary continuously along each center manifold at the equilibrium. -/
  along : ∀ t ∈ Ioo (-δ) δ, ContinuousAt (deriv (state t)) 0
  /-- The center tangent varies continuously along the base curve. -/
  frame : ContinuousAt (fun t => deriv (state t) 0) 0
  /-- The center tangent is nonzero. -/
  nonzero : ∀ t ∈ Ioo (-δ) δ, deriv (state t) 0 ≠ 0
  /-- The center tangent spans the zero eigenspace. -/
  spans : ∀ t ∈ Ioo (-δ) δ, F.line (arc t) = range (fun r : ℝ => r • deriv (state t) 0)
  /-- Restricting the vector field to this curve gives the scalar velocity. -/
  flow : ∀ t ∈ Ioo (-δ) δ, ∀ h ∈ Ioo (-δ) δ,
    F.field (F.site (arc t)).2 (state t h) = speed t h • deriv (state t) h
  /-- At an ordinary fold the flow approaches the same direction from both sides of the
  equilibrium. This is a limit in `h` for each fixed `t`, not continuity in `t`. -/
  oriented : ∀ t ∈ Ioo (-δ) δ, arc t ∉ F.cusps →
    Tendsto (fun h => normalize (F.field (F.site (arc t)).2 (state t h))) (𝓝[≠] 0)
      (𝓝 (F.direction (arc t)))

namespace Chart

variable {F} {p : C} (A : F.Chart p)

/-- The projection on the equilibrium surface has the fold form `(u,v) ↦ (u²,v)`.
The arc lies on its critical axis, away from cusps. The coordinate patch contains the
center arcs wherever they meet the equilibrium surface. -/
def Ordinary : Prop :=
  (∀ t ∈ Ioo (-A.δ) A.δ, A.arc t ∉ F.cusps) ∧
  ∃ (φ : OpenPartialHomeomorph F.equilibria Parameters)
      (ψ : OpenPartialHomeomorph Parameters Parameters),
    (∀ z ∈ φ.source, z.val.2 ∈ ψ.source ∧ ψ z.val.2 = ((φ z).1 ^ 2, (φ z).2)) ∧
    (∀ t ∈ Ioo (-A.δ) A.δ, (φ ⟨F.site (A.arc t), F.rest _⟩).1 = 0) ∧
    ∀ t ∈ Ioo (-A.δ) A.δ, ∀ h ∈ Ioo (-A.δ) A.δ,
      ∀ hz : (A.state t h, (F.site (A.arc t)).2) ∈ F.equilibria,
        ⟨(A.state t h, (F.site (A.arc t)).2), hz⟩ ∈ φ.source

private lemma zero_mem : (0 : ℝ) ∈ Ioo (-A.δ) A.δ := ⟨neg_lt_zero.mpr A.pos, A.pos⟩

-- In the same projection fiber as an ordinary fold, squaring gives no second point.
private lemma speed_ne (ho : A.Ordinary) {t h : ℝ} (ht : t ∈ Ioo (-A.δ) A.δ)
    (hh : h ∈ Ioo (0 : ℝ) A.δ) : A.speed t h ≠ 0 := by
  obtain ⟨_, φ, ψ, proj, axis, inside⟩ := ho
  have hh' : h ∈ Ioo (-A.δ) A.δ := ⟨A.zero_mem.1.trans hh.1, hh.2⟩
  intro hz
  let z : F.equilibria := ⟨F.site (A.arc t), F.rest _⟩
  have hz' : z ∈ φ.source := by
    have h0 := inside t ht 0 A.zero_mem
    rw [A.base t ht] at h0
    exact h0 z.property
  have rest : (A.state t h, (F.site (A.arc t)).2) ∈ F.equilibria := by
    change F.field (F.site (A.arc t)).2 (A.state t h) = 0
    rw [A.flow t ht h hh', hz, zero_smul]
  let w : F.equilibria := ⟨(A.state t h, z.val.2), rest⟩
  have hw : w ∈ φ.source := inside t ht h hh' rest
  have eq := (proj w hw).2.symm.trans (proj z hz').2
  have first : (φ z).1 = 0 := axis t ht
  have same : w = z := by
    apply φ.injOn hw hz'
    apply Prod.ext
    · have e : (φ w).1 ^ 2 = (φ z).1 ^ 2 := congrArg Prod.fst eq
      simpa [first] using e
    · have second := congrArg Prod.snd eq
      exact second
  exact hh.1.ne' (A.injective t ht hh' A.zero_mem
    ((congrArg (fun z : F.equilibria => z.val.1) same).trans (A.base t ht).symm))

private lemma direction_eq {t b : ℝ} (ht : t ∈ Ioo (-A.δ) A.δ) (hf : A.arc t ∉ F.cusps)
    (hb : b ≠ 0) (hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), SignType.sign (A.speed t h) = SignType.sign b) :
    F.direction (A.arc t) = normalize (b • deriv (A.state t) 0) := by
  have hc : ContinuousAt (fun h => b • deriv (A.state t) h) 0 :=
    continuousAt_const.smul (A.along t ht)
  have hn : ContinuousAt (fun h => normalize (b • deriv (A.state t) h)) 0 :=
    (hc.norm.inv₀ (norm_ne_zero_iff.mpr (smul_ne_zero hb (A.nonzero t ht)))).smul hc
  refine tendsto_nhds_unique ((A.oriented t ht hf).mono_left (nhdsGT_le_nhdsNE 0))
    ((hn.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [hs, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds A.zero_mem)] with h he hh
  rw [A.flow t ht h hh, normalize_smul, normalize_smul, he]

private lemma ordinary_continuous (ho : A.Ordinary) : ContinuousAt F.direction p := by
  have mid : A.δ / 2 ∈ Ioo (0 : ℝ) A.δ := ⟨half_pos A.pos, half_lt_self A.pos⟩
  let b := A.speed 0 (A.δ / 2)
  have hb : b ≠ 0 := A.speed_ne ho A.zero_mem mid
  have hc : ContinuousAt (fun t => b • deriv (A.state t) 0) 0 := continuousAt_const.smul A.frame
  have hn : ContinuousAt (fun t => normalize (b • deriv (A.state t) 0)) 0 :=
    (hc.norm.inv₀ (norm_ne_zero_iff.mpr (smul_ne_zero hb (A.nonzero 0 A.zero_mem)))).smul hc
  have h0 := A.domain A.zero_mem
  rw [← A.center, A.arc.continuousAt_iff_continuousAt_comp_right (A.arc.map_source h0),
    A.arc.left_inv h0]
  apply hn.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds A.zero_mem] with t ht
  apply A.direction_eq ht (ho.1 t ht) hb
  filter_upwards [Ioo_mem_nhdsGT A.pos] with h hh
  have sub : Ioo (0 : ℝ) A.δ ⊆ Ioo (-A.δ) A.δ :=
    fun _ hu => ⟨A.zero_mem.1.trans hu.1, hu.2⟩
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).sign_eq_of_continuousOn
    (A.continuous.mono (prod_mono Subset.rfl sub)) (fun _ hx => A.speed_ne ho hx.1 hx.2)
    (show (t, h) ∈ _ from ⟨ht, hh⟩) (show (0, A.δ / 2) ∈ _ from ⟨A.zero_mem, mid⟩)

/-- At a cusp the center flow has the form `σ x³ + α x + β` in local parameter coordinates,
with `σ = ±1`. The arc parameter `t` is its multiple root: the equilibrium is at `x = t`
and `3 σ t² + α = 0`. Other points of this arc are ordinary folds. -/
def Cusp : Prop :=
  (∀ t ∈ Ioo (-A.δ) A.δ, t ≠ 0 → A.arc t ∉ F.cusps) ∧
  ∃ (σ : ℝ) (ψ : OpenPartialHomeomorph Parameters Parameters), (σ = 1 ∨ σ = -1) ∧
    ∀ t ∈ Ioo (-A.δ) A.δ, (F.site (A.arc t)).2 ∈ ψ.source ∧
      let θ := ψ (F.site (A.arc t)).2
      3 * σ * t ^ 2 + θ.1 = 0 ∧ ∀ h ∈ Ioo (-A.δ) A.δ,
        A.speed t h = σ * (t + h) ^ 3 + θ.1 * (t + h) + θ.2

private lemma cusp_switch (hc : A.Cusp) : p ∈ F.switches := by
  obtain ⟨away, σ, ψ, hσ, cubic⟩ := hc
  have hn : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- Translate the cubic to its multiple root. The third root is at displacement −3t.
  have factor (t : ℝ) (ht : t ∈ Ioo (-A.δ) A.δ) (h : ℝ) (hh : h ∈ Ioo (-A.δ) A.δ) :
      A.speed t h = σ * (h ^ 2 * (3 * t + h)) := by
    have hz : A.speed t 0 = 0 := by
      apply (smul_eq_zero_iff_left (A.nonzero t ht)).mp
      rw [← A.flow t ht 0 A.zero_mem, A.base t ht, F.rest]
    obtain ⟨_, hα, eq⟩ := cubic t ht
    let θ := ψ (F.site (A.arc t)).2
    have e : θ.1 = -(3 * σ * t ^ 2) := eq_neg_of_add_eq_zero_right hα
    rw [eq 0 A.zero_mem, e, add_zero] at hz
    rw [eq h hh, e]
    linear_combination hz
  let v t := normalize (σ • deriv (A.state t) 0)
  have hv : ContinuousAt v 0 := by
    have hd : ContinuousAt (fun t => σ • deriv (A.state t) 0) 0 := continuousAt_const.smul A.frame
    exact (hd.norm.inv₀ (norm_ne_zero_iff.mpr (smul_ne_zero hn (A.nonzero 0 A.zero_mem)))).smul hd
  refine ⟨A.arc, A.domain A.zero_mem, A.center, v 0, ?_, ?_, ?_, ?_⟩
  · rw [← A.center, A.spans 0 A.zero_mem]
    exact ⟨‖σ • deriv (A.state 0) 0‖⁻¹ * σ, mul_smul _ _ _⟩
  · exact (normalize_eq_zero_iff _).not.mpr (smul_ne_zero hn (A.nonzero 0 A.zero_mem))
  · refine (hv.tendsto.neg.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT A.zero_mem.1] with t ht
    have hi : t ∈ Ioo (-A.δ) A.δ := ⟨ht.1, ht.2.trans A.pos⟩
    change -v t = F.direction (A.arc t)
    rw [A.direction_eq hi (away t hi ht.2.ne) (neg_ne_zero.mpr hn) ?_, neg_smul, normalize_neg]
    filter_upwards [Ioo_mem_nhdsGT A.pos, nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.mpr ht.2))]
      with h hh hlt
    have hh' : h ∈ Ioo (-A.δ) A.δ := ⟨A.zero_mem.1.trans hh.1, hh.2⟩
    have neg : 3 * t + h < 0 := by linarith [ht.2, show h < -t from hlt]
    rw [factor t hi h hh', sign_mul, sign_neg (mul_neg_of_pos_of_neg (pow_pos hh.1 2) neg),
      Left.sign_neg, mul_neg_one]
  · refine (hv.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT A.pos] with t ht
    have hi : t ∈ Ioo (-A.δ) A.δ := ⟨A.zero_mem.1.trans ht.1, ht.2⟩
    symm
    apply A.direction_eq hi (away t hi ht.1.ne') hn
    filter_upwards [Ioo_mem_nhdsGT A.pos] with h hh
    have hh' : h ∈ Ioo (-A.δ) A.δ := ⟨A.zero_mem.1.trans hh.1, hh.2⟩
    have pos : 0 < 3 * t + h := by linarith [ht.1, hh.1]
    rw [factor t hi h hh', sign_mul, sign_pos (mul_pos (pow_pos hh.1 2) pos), mul_one]

end Chart

/-- The local hypotheses on a fold curve. Each cusp has a two-sided cusp chart, so no endpoint
is a cusp. Every other point with a two-sided parameter has an ordinary fold chart. -/
def HasLocalModels : Prop :=
  (∀ p ∈ F.cusps, ∃ A : F.Chart p, A.Cusp) ∧
  (∀ p ∉ F.cusps, ∀ e : OpenPartialHomeomorph ℝ C, 0 ∈ e.source → e 0 = p →
    ∃ A : F.Chart p, A.Ordinary)

/-- **Switches of the fold orientation.** For a smooth two-parameter family with local
center-flow charts as in `HasLocalModels`, the cusp points are exactly the points where the
two one-sided limits of the flow direction are opposite. The ordinary model uses the fold
projection, and the cusp model uses either sign of the cubic. No endpoint is a cusp.
This set equality strengthens the counting statement.

Source: David A. Rand, Archishman Raju, Meritxell Saez, Francis Corson and Eric D. Siggia,
*Geometry of gene regulatory dynamics*, Proceedings of the National Academy of Sciences 118
(2021), e2109729118, https://doi.org/10.1073/pnas.2109729118, numbering as in arXiv:2105.13722,
supplementary section *Catastrophe Manifold*, §4 *Counting cusps on fold curves & circles*,
§4A *The fold orientation*, Proposition 3 (not read; unverified). -/
theorem cusps_eq_switches (h : F.HasLocalModels) : F.cusps = F.switches := by
  ext p
  constructor
  · intro hp
    obtain ⟨A, hc⟩ := h.1 p hp
    exact A.cusp_switch hc
  · rintro ⟨e, he, ep, v, _, hv, left, right⟩
    by_contra hp
    obtain ⟨A, ho⟩ := h.2 p hp e he ep
    have hd := A.ordinary_continuous ho
    rw [← ep] at hd
    have hc := (hd.comp (e.continuousAt he)).tendsto
    have eq : -v = v := (tendsto_nhds_unique left (hc.mono_left nhdsWithin_le_nhds)).trans
      (tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) right)
    apply smul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hv
    rw [two_smul]
    simpa only [eq] using neg_add_cancel v

/-- **Cusps count orientation switches.** In a smooth two-parameter family on a real normed
state space, let a fold curve have the ordinary and cubic center-flow charts of `HasLocalModels`,
with no cusp at an endpoint. Its number of cusps equals its number of switches of the fold
orientation. The count is the extended natural cardinality, allowing infinitely many points on
a noncompact curve. This follows from `Curve.cusps_eq_switches`.

Source: David A. Rand, Archishman Raju, Meritxell Saez, Francis Corson and Eric D. Siggia,
*Geometry of gene regulatory dynamics*, Proceedings of the National Academy of Sciences 118
(2021), e2109729118, https://doi.org/10.1073/pnas.2109729118, numbering as in arXiv:2105.13722,
supplementary section *Catastrophe Manifold*, §4 *Counting cusps on fold curves & circles*,
§4A *The fold orientation*, Proposition 3 (not read; unverified). -/
theorem cusp_count_eq_switch_count (h : F.HasLocalModels) :
    F.cusps.encard = F.switches.encard := congrArg Set.encard (F.cusps_eq_switches h)

end Curve
end FoldOrientation
