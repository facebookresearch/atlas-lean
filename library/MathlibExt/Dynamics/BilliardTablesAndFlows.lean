/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Computability.Partrec
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue

/-!
# Billiard tables and billiard flows

A billiard table is an open, connected and bounded set in the plane whose boundary has an inward
unit normal at all but finitely many points. A regular path moves at unit speed along straight
lines inside the table and reflects at the boundary, and a billiard flow is a family of partial
maps of the phase space that follows the regular paths. This module states these notions and
proves that every billiard table carries a billiard flow
(`WantedExt.Dynamics.BilliardTablesAndFlows.billiard_flow`).

## Implementation notes

* The module keeps the names, the statements and the namespace it had in `WantedExt`.
* The flow sends a phase point to the end point of a regular path through it. A regular path is
  determined by its position and velocity at one time: the inward unit normal at a boundary point
  is unique, so each collision has one outcome, and the set of times at which two regular paths
  agree is open and closed in their common time interval.
* Gluing two regular paths that agree at a common time gives the composition law, and a time
  shift gives the reversal law.
* The proof uses only that the table is open.

## References

* E. Miranda and I. Ramos, *Two-dimensional billiards are Turing complete*, Proc. Natl. Acad. Sci.
  USA 123 (2026), no. 37, e2614500123, https://doi.org/10.1073/pnas.2614500123 (not read); read in
  arXiv:2512.19156v5, Section 2.1, pp. 3–4.
-/

@[expose] public section

namespace WantedExt.Dynamics.BilliardTablesAndFlows

open Set
open scoped ContDiff

-- `Plane` keeps the form it had in `WantedExt`, with no docstring.
@[nolint docBlame]
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `n` is the inward unit normal of `B` at `q` when `q ∈ ∂B`, `‖n‖ = 1`, and on an open
neighbourhood `U` of `q` some `C^∞` function `f` has `f q = 0`, `x ∈ B ↔ 0 < f x` for `x ∈ U`,
and `Df(q) w = c ⟨n, w⟩` for every `w`, for some `c > 0`. -/
def IsInwardUnitNormal (B : Set Plane) (q n : Plane) : Prop :=
  q ∈ frontier B ∧ ‖n‖ = 1 ∧
    ∃ U : Set Plane, IsOpen U ∧ q ∈ U ∧
      ∃ f : Plane → ℝ, ContDiffOn ℝ ∞ f U ∧ f q = 0 ∧
        (∀ x ∈ U, x ∈ B ↔ 0 < f x) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ w : Plane, fderiv ℝ f q w = c * inner ℝ n w

/-- The boundary points of `B` at which `B` has no inward unit normal. -/
def singularPoints (B : Set Plane) : Set Plane :=
  {q ∈ frontier B | ¬ ∃ n : Plane, IsInwardUnitNormal B q n}

/-- `B` is a billiard table when it is open, connected (so nonempty) and bounded, and its set
`singularPoints B` of boundary points with no inward unit normal is finite. -/
def IsBilliardTable (B : Set Plane) : Prop :=
  IsOpen B ∧ IsConnected B ∧ Bornology.IsBounded B ∧ (singularPoints B).Finite

/-- Pairs `(q, v)` of an interior position `q ∈ B` and a Euclidean unit velocity `‖v‖ = 1`. -/
abbrev PhaseSpace (B : Set Plane) := {z : Plane × Plane // z.1 ∈ B ∧ ‖z.2‖ = 1}

/-- A regular path in `B`: an open interval `I` of times, a position `q`, continuous on `I`,
and a velocity `v` with `q t ∈ closure B`, `‖v t‖ = 1` and `q t ∉ singularPoints B` for
`t ∈ I`, such that:

- for `a < b` in `I` with `q t ∈ B` on `(a, b)`: `q b = q a + (b - a) v a`, and
  `q t = q a + (t - a) v a` and `v t = v a` for `t ∈ [a, b)`;
- at each `t ∈ I` with `q t ∈ ∂B` there are `δ > 0`, unit vectors `v⁻` and `v⁺`, and an inward
  unit normal `n` at `q t` with `v⁺ = v⁻ - 2 ⟨v⁻, n⟩ n`, `∠(-v⁻, n) = ∠(v⁺, n)` and `v t = v⁺`;
  on `I ∩ (t - δ, t)` the motion is `q s = q t + (s - t) v⁻` inside `B` with velocity `v⁻`, and on
  `I ∩ (t, t + δ)` it is `q s = q t + (s - t) v⁺` inside `B` with velocity `v⁺`. -/
structure RegularPath (B : Set Plane) where
  timeDomain : Set ℝ
  open_timeDomain : IsOpen timeDomain
  interval_timeDomain : OrdConnected timeDomain
  position : ℝ → Plane
  velocity : ℝ → Plane
  continuous_position : ContinuousOn position timeDomain
  position_mem : ∀ t ∈ timeDomain, position t ∈ closure B
  unit_speed : ∀ t ∈ timeDomain, ‖velocity t‖ = 1
  avoids_singularities : ∀ t ∈ timeDomain, position t ∉ singularPoints B
  free_flight : ∀ a ∈ timeDomain, ∀ b ∈ timeDomain, a < b →
    (∀ t ∈ Ioo a b, position t ∈ B) →
    position b = position a + (b - a) • velocity a ∧
      ∀ t ∈ Ico a b,
        position t = position a + (t - a) • velocity a ∧ velocity t = velocity a
  collision : ∀ t ∈ timeDomain, position t ∈ frontier B →
    ∃ δ : ℝ, 0 < δ ∧ ∃ incoming outgoing n : Plane,
      ‖incoming‖ = 1 ∧ ‖outgoing‖ = 1 ∧ IsInwardUnitNormal B (position t) n ∧
      outgoing = incoming - (2 * inner ℝ incoming n) • n ∧
      InnerProductGeometry.angle (-incoming) n = InnerProductGeometry.angle outgoing n ∧
      velocity t = outgoing ∧
      (∀ s ∈ timeDomain ∩ Ioo (t - δ) t,
        position s ∈ B ∧ position s = position t + (s - t) • incoming ∧
          velocity s = incoming) ∧
      (∀ s ∈ timeDomain ∩ Ioo t (t + δ),
        position s ∈ B ∧ position s = position t + (s - t) • outgoing ∧
          velocity s = outgoing)

/-- `Evolves B t z z'`: some regular path `γ` has `0` and `t` in its time interval, position
and velocity `z` at time `0`, and position and velocity `z'` at time `t`. -/
def Evolves (B : Set Plane) (t : ℝ) (z z' : PhaseSpace B) : Prop :=
  ∃ γ : RegularPath B, 0 ∈ γ.timeDomain ∧ t ∈ γ.timeDomain ∧
    γ.position 0 = z.val.1 ∧ γ.velocity 0 = z.val.2 ∧
    γ.position t = z'.val.1 ∧ γ.velocity t = z'.val.2

/-- A billiard flow on `B`: partial maps `φ_t` (`evolve t`) of the phase space with
`z' ∈ φ_t z ↔ Evolves B t z z'`, `z ∈ φ_0 z`, `z' ∈ φ_s z → z'' ∈ φ_t z' → z'' ∈ φ_{s+t} z`,
and `z' ∈ φ_t z → z ∈ φ_{-t} z'`. -/
structure BilliardFlow (B : Set Plane) where
  evolve : ℝ → PhaseSpace B → Part (PhaseSpace B)
  graph : ∀ (t : ℝ) (z z' : PhaseSpace B), z' ∈ evolve t z ↔ Evolves B t z z'
  zero : ∀ z : PhaseSpace B, z ∈ evolve 0 z
  compose : ∀ (s t : ℝ) (z z' z'' : PhaseSpace B),
    z' ∈ evolve s z → z'' ∈ evolve t z' → z'' ∈ evolve (s + t) z
  reverse : ∀ (t : ℝ) (z z' : PhaseSpace B), z' ∈ evolve t z → z ∈ evolve (-t) z'

-- These structure fields keep the form they had in `WantedExt`, with no docstrings.
attribute [nolint docBlame] RegularPath.timeDomain RegularPath.position RegularPath.velocity
  BilliardFlow.evolve

/-- Periodicity requires a positive return time and equality of both phase coordinates. -/
def IsPeriodic (B : Set Plane) (φ : BilliardFlow B) (z : PhaseSpace B) : Prop :=
  ∃ T : ℝ, 0 < T ∧ z ∈ φ.evolve T z

/-- Rational coordinates encoded by signed numerators and positive natural denominators. -/
noncomputable def rationalApproximation (a : (ℤ × ℕ) × (ℤ × ℕ)) : Plane :=
  WithLp.toLp 2 ![(a.1.1 : ℝ) / (a.1.2 + 1 : ℕ), (a.2.1 : ℝ) / (a.2.2 + 1 : ℕ)]

/-- A total computable sequence gives rational approximations with Euclidean error at most 2⁻ⁿ. -/
def IsComputablePoint (q : Plane) : Prop :=
  ∃ a : ℕ → (ℤ × ℕ) × (ℤ × ℕ), Computable a ∧
    ∀ n : ℕ, ‖rationalApproximation (a n) - q‖ ≤ (2 : ℝ)⁻¹ ^ n

/-- A computable direction is a computable point of the Euclidean unit circle. -/
def IsComputableDirection (v : Plane) : Prop :=
  ‖v‖ = 1 ∧ IsComputablePoint v

section Proofs

open Filter Topology

variable {B : Set Plane}

-- Along a direction `w` pointing strictly into the side where a smooth defining function grows,
-- the table contains `q + ε w` for all small `ε > 0`, and along a direction pointing strictly
-- out of it, the table contains none of them.
private theorem IsInwardUnitNormal.eventually_mem_iff {q n w : Plane}
    (h : IsInwardUnitNormal B q n) :
    (0 < inner ℝ n w → ∀ᶠ ε in 𝓝[>] (0 : ℝ), q + ε • w ∈ B) ∧
      (inner ℝ n w < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), q + ε • w ∉ B) := by
  obtain ⟨-, -, U, hU, hqU, f, hf, hfq, hfB, c, hc, hD⟩ := h
  have hdiff : DifferentiableAt ℝ f q :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hqU)
  have hline : HasDerivAt (fun ε : ℝ => q + ε • w) w 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w).const_add q
  have hcomp : HasDerivAt (f ∘ fun ε : ℝ => q + ε • w) (fderiv ℝ f q w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hdiff.hasFDerivAt hline (by simp)
  have hslope := hcomp.tendsto_slope_zero_right
  have hU' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q + ε • w ∈ U := by
    have hcont : Tendsto (fun ε : ℝ => q + ε • w) (𝓝 0) (𝓝 q) := by
      simpa using hline.continuousAt.tendsto
    exact (hcont.eventually (hU.mem_nhds hqU)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  simp only [Function.comp_apply, zero_add, smul_eq_mul, zero_smul, add_zero, hfq,
    sub_zero] at hslope
  rw [hD] at hslope
  constructor
  · intro hw
    filter_upwards [hslope.eventually (lt_mem_nhds (mul_pos hc hw)), hU', hpos] with ε hε hεU hε0
    exact (hfB _ hεU).mpr ((mul_pos_iff_of_pos_left (inv_pos.mpr hε0)).mp hε)
  · intro hw
    filter_upwards [hslope.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hc hw)), hU', hpos]
      with ε hε hεU hε0 hεB
    exact (mul_pos (inv_pos.mpr hε0) ((hfB _ hεU).mp hεB)).not_gt hε

-- The inward unit normal at a boundary point is unique.
private theorem IsInwardUnitNormal.unique {q n₁ n₂ : Plane} (h₁ : IsInwardUnitNormal B q n₁)
    (h₂ : IsInwardUnitNormal B q n₂) : n₁ = n₂ := by
  by_contra hne
  have hn₁ : ‖n₁‖ = 1 := h₁.2.1
  have hn₂ : ‖n₂‖ = 1 := h₂.2.1
  have hlt : inner ℝ n₁ n₂ < 1 := by
    have hpos : 0 < ‖n₁ - n₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsq := norm_sub_sq_real n₁ n₂
    rw [hn₁, hn₂] at hsq
    nlinarith [sq_pos_of_pos hpos]
  have hw₁ : 0 < inner ℝ n₁ (n₁ - n₂) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hn₁]
    linarith
  have hw₂ : inner ℝ n₂ (n₁ - n₂) < 0 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hn₂, real_inner_comm]
    linarith
  obtain ⟨ε, hin, hout⟩ := ((h₁.eventually_mem_iff.1 hw₁).and (h₂.eventually_mem_iff.2 hw₂)).exists
  exact hout hin

-- Reflection in the line orthogonal to a unit vector is an involution.
private theorem reflect_reflect {n v : Plane} (hn : ‖n‖ = 1) :
    (v - (2 * inner ℝ v n) • n) - (2 * inner ℝ (v - (2 * inner ℝ v n) • n) n) • n = v := by
  have h : inner ℝ (v - (2 * inner ℝ v n) • n) n = - inner ℝ v n := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  rw [h, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

namespace RegularPath

/-- The motion of a regular path `γ` in an open set `B` near a time `t` of its time interval.
There are vectors `n` and `i` such that `n` is an inward unit normal of `B` at the position of `γ`
at time `t`, or that position is not in `∂B` and `n = 0`; `i` and the velocity `v` at time `t` are
exchanged by `w ↦ w - 2 ⟨w, n⟩ n`; and at every time `u` near `t` the path is defined, has
velocity `i` for `u < t` and `v` for `u ≥ t`, and has moved from time `t` along a straight line
with that velocity. -/
private theorem exists_eventually_eq (hB : IsOpen B) (γ : RegularPath B) {t : ℝ}
    (ht : t ∈ γ.timeDomain) : ∃ n i : Plane,
      (γ.position t ∉ frontier B ∧ n = 0 ∨ IsInwardUnitNormal B (γ.position t) n) ∧
      i = γ.velocity t - (2 * inner ℝ (γ.velocity t) n) • n ∧
      γ.velocity t = i - (2 * inner ℝ i n) • n ∧
      ∀ᶠ u in 𝓝 t, u ∈ γ.timeDomain ∧
        γ.position u = γ.position t + (u - t) • γ.velocity u ∧
        γ.velocity u = if u < t then i else γ.velocity t := by
  have hdom := γ.open_timeDomain.mem_nhds ht
  by_cases hfr : γ.position t ∈ frontier B
  · obtain ⟨δ, hδ, i, o, n, -, -, hn, hr, -, hv, hb, ha⟩ := γ.collision t ht hfr
    refine ⟨n, i, .inr hn, by rw [hv, hr, reflect_reflect hn.2.1], hv.trans hr, ?_⟩
    filter_upwards [hdom, Ioo_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)] with u hu hut
    rcases lt_trichotomy u t with h | rfl | h
    · obtain ⟨-, hq, hw⟩ := hb u ⟨hu, hut.1, h⟩
      exact ⟨hu, by rw [hw, hq], by rw [ite_eq_left h, hw]⟩
    · simp [hu]
    · obtain ⟨-, hq, hw⟩ := ha u ⟨hu, h, hut.2⟩
      exact ⟨hu, by rw [hw, hq], by rw [ite_eq_right h.not_gt, hw, hv]⟩
  · have htB : γ.position t ∈ B := by
      have := γ.position_mem t ht
      rw [closure_eq_self_union_frontier] at this
      exact this.resolve_right hfr
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hdom
      ((γ.continuous_position.continuousAt hdom).preimage_mem_nhds (hB.mem_nhds htB)))
    obtain ⟨a, hla, hat⟩ := exists_between hl
    obtain ⟨b, htb, hbr⟩ := exists_between hr
    obtain ⟨-, h⟩ := γ.free_flight a (hsub ⟨hla, hat.trans hr⟩).1 b (hsub ⟨hl.trans htb, hbr⟩).1
      (hat.trans htb) fun s hs => (hsub ⟨hla.trans hs.1, hs.2.trans hbr⟩).2
    obtain ⟨hqt, hvt⟩ := h t ⟨hat.le, htb⟩
    refine ⟨0, γ.velocity t, .inl ⟨hfr, rfl⟩, by simp, by simp, ?_⟩
    filter_upwards [Ioo_mem_nhds hat htb] with u hu
    obtain ⟨hqu, hvu⟩ := h u ⟨hu.1.le, hu.2⟩
    exact ⟨(hsub ⟨hla.trans hu.1, hu.2.trans hbr⟩).1, by rw [hqu, hvu, hqt]; module,
      by rw [ite_self, hvu, hvt]⟩

-- Two regular paths with the same position and velocity at a common time have the same
-- position and velocity at every common time.
private theorem eq_of_eq (hB : IsOpen B) (γ₁ γ₂ : RegularPath B) {s₀ : ℝ}
    (h₁ : s₀ ∈ γ₁.timeDomain) (h₂ : s₀ ∈ γ₂.timeDomain)
    (hq : γ₁.position s₀ = γ₂.position s₀) (hv : γ₁.velocity s₀ = γ₂.velocity s₀) :
    ∀ t ∈ γ₁.timeDomain ∩ γ₂.timeDomain,
      γ₁.position t = γ₂.position t ∧ γ₁.velocity t = γ₂.velocity t := by
  have hJ := (γ₁.interval_timeDomain.inter γ₂.interval_timeDomain).isPreconnected
  -- Near each common time `x`, the paths agree at `x` exactly when they agree at the nearby times.
  refine fun t ht => (hJ.induction₂
    (fun x y => (γ₁.position x = γ₂.position x ∧ γ₁.velocity x = γ₂.velocity x) ↔
      (γ₁.position y = γ₂.position y ∧ γ₁.velocity y = γ₂.velocity y))
    (fun x hx => Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_)
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ⟨h₁, h₂⟩ ht).mp ⟨hq, hv⟩
  by_cases hqx : γ₁.position x = γ₂.position x
  · obtain ⟨n₁, i₁, hn₁, hi₁, ho₁, e₁⟩ := exists_eventually_eq hB γ₁ hx.1
    obtain ⟨n₂, i₂, hn₂, hi₂, ho₂, e₂⟩ := exists_eventually_eq hB γ₂ hx.2
    have hn : n₁ = n₂ := by
      rw [← hqx] at hn₂
      rcases hn₁ with ⟨h, rfl⟩ | hn₁ <;> rcases hn₂ with ⟨h', rfl⟩ | hn₂
      exacts [rfl, absurd hn₂.1 h, absurd hn₁.1 h', hn₁.unique hn₂]
    filter_upwards [e₁, e₂] with u ⟨_, hq₁, hv₁⟩ ⟨_, hq₂, hv₂⟩
    have hvu : γ₁.velocity x = γ₂.velocity x ↔ γ₁.velocity u = γ₂.velocity u := by
      rw [hv₁, hv₂]
      split_ifs
      exacts [⟨fun h => by rw [hi₁, hi₂, h, hn], fun h => by rw [ho₁, ho₂, h, hn]⟩, Iff.rfl]
    exact ⟨fun h => ⟨by rw [hq₁, hq₂, hqx, hvu.mp h.2], hvu.mp h.2⟩, fun h => ⟨hqx, hvu.mpr h.2⟩⟩
  · have hc := (γ₁.continuous_position.continuousAt (γ₁.open_timeDomain.mem_nhds hx.1)).sub
      (γ₂.continuous_position.continuousAt (γ₂.open_timeDomain.mem_nhds hx.2))
    filter_upwards [hc.eventually_ne (sub_ne_zero.mpr hqx)] with u hu
    exact iff_of_false (fun h => hqx h.1) fun h => hu (sub_eq_zero.mpr h.1)

-- A short straight segment through a point of the (open) table is a regular path.
private def segment (hB : IsOpen B) (q v : Plane) (hv : ‖v‖ = 1) (ε : ℝ)
    (hseg : ∀ s ∈ Ioo (-ε) ε, q + s • v ∈ B) : RegularPath B where
  timeDomain := Ioo (-ε) ε
  open_timeDomain := isOpen_Ioo
  interval_timeDomain := ordConnected_Ioo
  position := fun s => q + s • v
  velocity := fun _ => v
  continuous_position := (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  position_mem := fun s hs => subset_closure (hseg s hs)
  unit_speed := fun _ _ => hv
  avoids_singularities := fun s hs hsing =>
    Set.eq_empty_iff_forall_notMem.mp hB.inter_frontier_eq _ ⟨hseg s hs, hsing.1⟩
  free_flight := fun a _ b _ _ _ => ⟨by module, fun t _ => ⟨by module, rfl⟩⟩
  collision := fun s hs hfr =>
    (Set.eq_empty_iff_forall_notMem.mp hB.inter_frontier_eq _ ⟨hseg s hs, hfr⟩).elim

-- Every phase point evolves to itself in time zero.
private theorem evolves_zero (hB : IsOpen B) (z : PhaseSpace B) : Evolves B 0 z z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB z.val.1 z.property.1
  refine ⟨segment hB z.val.1 z.val.2 z.property.2 ε (fun s hs => hball ?_),
    ⟨by linarith, hε⟩, ⟨by linarith, hε⟩, by simp [segment], rfl, by simp [segment], rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, z.property.2, mul_one,
    Real.norm_eq_abs, abs_lt]
  exact ⟨hs.1, hs.2⟩

-- The time shift `s ↦ γ (s + c)` of a regular path is a regular path.
private def shift (γ : RegularPath B) (c : ℝ) : RegularPath B where
  timeDomain := {s | s + c ∈ γ.timeDomain}
  open_timeDomain := γ.open_timeDomain.preimage (continuous_id.add continuous_const)
  interval_timeDomain := ⟨fun x hx y hy u hu =>
    γ.interval_timeDomain.out hx hy ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  position := fun s => γ.position (s + c)
  velocity := fun s => γ.velocity (s + c)
  continuous_position :=
    γ.continuous_position.comp (continuous_id.add continuous_const).continuousOn fun _ hs => hs
  position_mem := fun s hs => γ.position_mem _ hs
  unit_speed := fun s hs => γ.unit_speed _ hs
  avoids_singularities := fun s hs => γ.avoids_singularities _ hs
  free_flight := fun a ha b hb hab hB' => by
    obtain ⟨h1, h2⟩ := γ.free_flight (a + c) ha (b + c) hb (by linarith) fun t ht => by
      have := hB' (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa using this
    refine ⟨?_, fun t ht => ?_⟩
    · rw [h1, show b + c - (a + c) = b - a by ring]
    · obtain ⟨h3, h4⟩ := h2 (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [h3, show t + c - (a + c) = t - a by ring]
      exact ⟨rfl, h4⟩
  collision := fun t ht hfr => by
    obtain ⟨δ, hδ, i, o, n, hi, ho, hn, hr, hang, hv, hb, ha⟩ := γ.collision (t + c) ht hfr
    refine ⟨δ, hδ, i, o, n, hi, ho, hn, hr, hang, hv, fun s hs => ?_, fun s hs => ?_⟩
    · simpa only [add_sub_add_right_eq_sub] using
        hb (s + c) ⟨hs.1, by linarith [hs.2.1], by linarith [hs.2.2]⟩
    · simpa only [add_sub_add_right_eq_sub] using
        ha (s + c) ⟨hs.1, by linarith [hs.2.1], by linarith [hs.2.2]⟩

/-- Two regular paths `γ₁` and `γ₂` in an open set `B` that have equal positions and equal
velocities at every common time, and that have a common time, glue: some regular path in `B` has
the union of their time intervals as its time interval and has the position and velocity of `γ₁`
at the times of `γ₁` and those of `γ₂` at the times of `γ₂`. -/
private theorem exists_glue (hB : IsOpen B) (γ₁ γ₂ : RegularPath B)
    (hagree : ∀ t ∈ γ₁.timeDomain ∩ γ₂.timeDomain,
      γ₁.position t = γ₂.position t ∧ γ₁.velocity t = γ₂.velocity t)
    (hne : (γ₁.timeDomain ∩ γ₂.timeDomain).Nonempty) :
    ∃ γ : RegularPath B, γ.timeDomain = γ₁.timeDomain ∪ γ₂.timeDomain ∧
      (∀ t ∈ γ₁.timeDomain, γ.position t = γ₁.position t ∧ γ.velocity t = γ₁.velocity t) ∧
      ∀ t ∈ γ₂.timeDomain, γ.position t = γ₂.position t ∧ γ.velocity t = γ₂.velocity t := by
  classical
  obtain ⟨P, V, h₁, h₂⟩ : ∃ P V : ℝ → Plane,
      (∀ t ∈ γ₁.timeDomain, P t = γ₁.position t ∧ V t = γ₁.velocity t) ∧
      ∀ t ∈ γ₂.timeDomain, P t = γ₂.position t ∧ V t = γ₂.velocity t := by
    refine ⟨γ₁.timeDomain.piecewise γ₁.position γ₂.position,
      γ₁.timeDomain.piecewise γ₁.velocity γ₂.velocity, fun t ht => by simp [ht], fun t ht => ?_⟩
    by_cases h : t ∈ γ₁.timeDomain
    · simpa [h] using hagree t ⟨h, ht⟩
    · simp [h]
  -- Near each of its times the glued path is one of the two given paths.
  have hloc : ∀ t ∈ γ₁.timeDomain ∪ γ₂.timeDomain, ∃ γ : RegularPath B, t ∈ γ.timeDomain ∧
      ∀ s ∈ γ.timeDomain, P s = γ.position s ∧ V s = γ.velocity s := by
    rintro t (h | h)
    exacts [⟨γ₁, h, h₁⟩, ⟨γ₂, h, h₂⟩]
  have hord : OrdConnected (γ₁.timeDomain ∪ γ₂.timeDomain) := by
    obtain ⟨x, hx₁, hx₂⟩ := hne
    exact isPreconnected_iff_ordConnected.mp (IsPreconnected.union x hx₁ hx₂
      γ₁.interval_timeDomain.isPreconnected γ₂.interval_timeDomain.isPreconnected)
  refine ⟨{ timeDomain := γ₁.timeDomain ∪ γ₂.timeDomain
            open_timeDomain := γ₁.open_timeDomain.union γ₂.open_timeDomain
            interval_timeDomain := hord
            position := P
            velocity := V
            continuous_position := fun t ht => ?_
            position_mem := fun t ht => ?_
            unit_speed := fun t ht => ?_
            avoids_singularities := fun t ht => ?_
            free_flight := fun a ha b hb hab hB' => ?_
            collision := fun t ht hfr => ?_ }, rfl, h₁, h₂⟩
  · obtain ⟨γ, h, e⟩ := hloc t ht
    have hdom := γ.open_timeDomain.mem_nhds h
    exact ((γ.continuous_position.continuousAt hdom).congr
      (Filter.eventually_of_mem hdom fun u hu => (e u hu).1.symm)).continuousWithinAt
  · obtain ⟨γ, h, e⟩ := hloc t ht
    exact (e t h).1 ▸ γ.position_mem t h
  · obtain ⟨γ, h, e⟩ := hloc t ht
    exact (e t h).2 ▸ γ.unit_speed t h
  · obtain ⟨γ, h, e⟩ := hloc t ht
    exact (e t h).1 ▸ γ.avoids_singularities t h
  · have hev : ∀ t ∈ Icc a b, ∃ i, (P t ∉ frontier B → i = V t) ∧
        ∀ᶠ u in 𝓝 t, P u = P t + (u - t) • V u ∧ V u = if u < t then i else V t := fun t ht => by
      obtain ⟨γ, h, e⟩ := hloc t (hord.out ha hb ht)
      obtain ⟨n, i, hn, hi, -, he⟩ := exists_eventually_eq hB γ h
      rw [(e t h).1, (e t h).2]
      refine ⟨i, fun hfr => ?_, he.mono fun u hu => by rw [(e u hu.1).1, (e u hu.1).2]; exact hu.2⟩
      rcases hn with ⟨-, rfl⟩ | hn
      exacts [by simpa using hi, absurd hn.1 hfr]
    -- Inside `B` there is no reflection, so the straight motion from time `a` continues up to `b`.
    have key : ∀ t ∈ Ico a b, P t = P a + (t - a) • V a ∧ V t = V a := fun t ht => by
      refine isPreconnected_Ico.induction₂ (fun x y => P y = P x + (y - x) • V x ∧ V y = V x)
        (fun x hx => ?_) (fun x y z _ _ _ h h' => ⟨?_, h'.2.trans h.2⟩)
        (fun x y _ _ h => ⟨?_, h.2.symm⟩) (left_mem_Ico.mpr hab) ht
      · obtain ⟨i, hi, he⟩ := hev x (Ico_subset_Icc_self hx)
        filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with y ⟨hP, hV⟩ hy
        have hVy : V y = V x := by
          rw [hV]
          split_ifs with hyx
          · exact hi fun hfr => Set.eq_empty_iff_forall_notMem.mp hB.inter_frontier_eq _
              ⟨hB' x ⟨hy.1.trans_lt hyx, hx.2⟩, hfr⟩
          · rfl
        exact ⟨hVy ▸ hP, hVy⟩
      · rw [h'.1, h.1, h.2]; module
      · rw [h.1, h.2]; module
    obtain ⟨i, -, he⟩ := hev b (right_mem_Icc.mpr hab.le)
    obtain ⟨u, ⟨hP, -⟩, hu⟩ :=
      ((he.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hab)).exists
    obtain ⟨hPu, hVu⟩ := key u (Ioo_subset_Ico_self hu)
    refine ⟨?_, key⟩
    rw [hPu, hVu] at hP
    rw [← sub_eq_iff_eq_add.mpr hP]
    module
  · obtain ⟨γ, h, e⟩ := hloc t ht
    rw [(e t h).1] at hfr ⊢
    obtain ⟨δ, hδ, i, o, n, hi, ho, hn, hr, hang, hv, hb, ha⟩ := γ.collision t h hfr
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp γ.open_timeDomain t h
    rw [Real.ball_eq_Ioo] at hball
    have hδε := min_le_left δ ε
    have hεδ := min_le_right δ ε
    refine ⟨min δ ε, lt_min hδ hε, i, o, n, hi, ho, hn, hr, hang, (e t h).2.trans hv,
      fun s ⟨_, hs⟩ => ?_, fun s ⟨_, hs⟩ => ?_⟩
    · have hsI : s ∈ γ.timeDomain := hball ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [(e s hsI).1, (e s hsI).2]
      exact hb s ⟨hsI, by linarith [hs.1], hs.2⟩
    · have hsI : s ∈ γ.timeDomain := hball ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [(e s hsI).1, (e s hsI).2]
      exact ha s ⟨hsI, hs.1, by linarith [hs.2]⟩

end RegularPath

end Proofs

/-- **Billiard tables carry billiard flows.** Every billiard table `B` has a billiard flow:
`BilliardFlow B` is nonempty. Only the openness of `B` is used.

Source: derived here, for the billiard flow of E. Miranda and I. Ramos, "Two-dimensional
billiards are Turing complete", arXiv:2512.19156v5, Section 2.1, pp. 3–4, which is described
there for a domain in the plane, by following the free motion until the first collision with the
boundary, applying the reflection law and iterating, and is left undefined at singular points of
the boundary. -/
public theorem billiard_flow (B : Set Plane) (_hB : IsBilliardTable B) :
    Nonempty (BilliardFlow B) := by
  classical
  have hB : IsOpen B := _hB.1
  -- Evolution in time `t` from a phase point has at most one end point.
  have hdet : ∀ (t : ℝ) (z z₁ z₂ : PhaseSpace B),
      Evolves B t z z₁ → Evolves B t z z₂ → z₁ = z₂ := by
    rintro t z z₁ z₂ ⟨γ₁, h0₁, ht₁, hq₁, hv₁, hqt₁, hvt₁⟩ ⟨γ₂, h0₂, ht₂, hq₂, hv₂, hqt₂, hvt₂⟩
    obtain ⟨hq, hv⟩ := RegularPath.eq_of_eq hB γ₁ γ₂ h0₁ h0₂ (hq₁.trans hq₂.symm)
      (hv₁.trans hv₂.symm) t ⟨ht₁, ht₂⟩
    exact Subtype.ext (Prod.ext (hqt₁.symm.trans (hq.trans hqt₂))
      (hvt₁.symm.trans (hv.trans hvt₂)))
  have hgraph : ∀ (t : ℝ) (z z' : PhaseSpace B),
      z' ∈ (⟨∃ z'', Evolves B t z z'', fun h => Classical.choose h⟩ : Part (PhaseSpace B)) ↔
        Evolves B t z z' := by
    intro t z z'
    constructor
    · rintro ⟨h, rfl⟩
      exact Classical.choose_spec h
    · intro h
      exact ⟨⟨z', h⟩, hdet t z _ _ (Classical.choose_spec ⟨z', h⟩) h⟩
  refine ⟨{ evolve := fun t z => ⟨∃ z'', Evolves B t z z'', fun h => Classical.choose h⟩
            graph := hgraph
            zero := fun z => (hgraph 0 z z).mpr (RegularPath.evolves_zero hB z)
            compose := ?_
            reverse := ?_ }⟩
  · intro s t z z' z'' h₁ h₂
    rw [hgraph] at h₁ h₂ ⊢
    obtain ⟨γ₁, h0₁, hs₁, hq₁, hv₁, hqs₁, hvs₁⟩ := h₁
    obtain ⟨γ₂, h0₂, ht₂, hq₂, hv₂, hqt₂, hvt₂⟩ := h₂
    have hs₂ : s ∈ (γ₂.shift (-s)).timeDomain := by simpa [RegularPath.shift] using h0₂
    have hst₂ : s + t ∈ (γ₂.shift (-s)).timeDomain := by simpa [RegularPath.shift] using ht₂
    obtain ⟨γ, hγ, e₁, e₂⟩ := RegularPath.exists_glue hB γ₁ (γ₂.shift (-s))
      (RegularPath.eq_of_eq hB γ₁ (γ₂.shift (-s)) hs₁ hs₂
        (by simp [RegularPath.shift, hqs₁, hq₂]) (by simp [RegularPath.shift, hvs₁, hv₂]))
      ⟨s, hs₁, hs₂⟩
    exact ⟨γ, hγ ▸ Or.inl h0₁, hγ ▸ Or.inr hst₂, (e₁ 0 h0₁).1.trans hq₁, (e₁ 0 h0₁).2.trans hv₁,
      (e₂ _ hst₂).1.trans (by simpa [RegularPath.shift] using hqt₂),
      (e₂ _ hst₂).2.trans (by simpa [RegularPath.shift] using hvt₂)⟩
  · intro t z z' h
    rw [hgraph] at h ⊢
    obtain ⟨γ, h0, ht, hq, hv, hqt, hvt⟩ := h
    exact ⟨γ.shift t, by simpa [RegularPath.shift] using ht, by simpa [RegularPath.shift] using h0,
      by simpa [RegularPath.shift] using hqt, by simpa [RegularPath.shift] using hvt,
      by simpa [RegularPath.shift] using hq, by simpa [RegularPath.shift] using hv⟩

end WantedExt.Dynamics.BilliardTablesAndFlows
