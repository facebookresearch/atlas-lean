/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import PhyslibExt.Relativity.EinsteinKinematics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rindler coordinates

## i. Overview

The Rindler chart identifies positive radial coordinates with the right wedge of
Minkowski spacetime. Its fixed-radius observers have constant proper acceleration.

## ii. Key results

`rindler_coordinates` packages the smooth chart, the metric in accelerated coordinates,
the motion of observers, the boost action and the two horizons.
-/

open Set
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics

/-- **Inertial and accelerated event coordinates.**
A real four-tuple, read as `(t, x, y, z)` or as `(η, ρ, y, z)`. -/
public abbrev RindlerEvent := ℝ × ℝ × ℝ × ℝ

/-- The right wedge in inertial coordinates, given by `x > c |t|` for light speed `c > 0`. -/
public def rindlerWedge (c : SpeedOfLight) : Set RindlerEvent :=
  {p | (c : ℝ) * |p.1| < p.2.1}

/-- The accelerated coordinate domain, consisting of events with `ρ > 0`. -/
public def rindlerDomain : Set RindlerEvent := {q | 0 < q.2.1}

/-- For light speed `c > 0`, the map sends `(η, ρ, y, z)` to
`(ρ sinh η / c, ρ cosh η, y, z)`. The chart uses its restriction to `ρ > 0`. -/
public def rindlerMap (c : SpeedOfLight) (q : RindlerEvent) : RindlerEvent :=
  (q.2.1 * Real.sinh q.1 / c, q.2.1 * Real.cosh q.1, q.2.2.1, q.2.2.2)

/-- For light speed `c > 0`, the inverse coordinates on `x > c |t|` are
`(artanh (ct/x), √(x² - c²t²), y, z)`. The same formula defines the map elsewhere,
with division by zero and square roots of negative numbers giving zero, and
`artanh u = log √((1 + u)/(1 - u))` with `log 0 = 0`. -/
public def rindlerInverse (c : SpeedOfLight) (p : RindlerEvent) : RindlerEvent :=
  (Real.artanh ((c : ℝ) * p.1 / p.2.1),
    Real.sqrt (p.2.1 ^ 2 - (c : ℝ) ^ 2 * p.1 ^ 2), p.2.2.1, p.2.2.2)

/-- **Minkowski bilinear form in coordinate time.**
For light speed `c > 0`, the form on vectors `u, v` is
`−c² u.t v.t + u.x v.x + u.y v.y + u.z v.z`. -/
public def rindlerMetric (c : SpeedOfLight) (u v : RindlerEvent) : ℝ :=
  -(c : ℝ) ^ 2 * u.1 * v.1 + u.2.1 * v.2.1 +
    u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- For light speed `c > 0` and rapidity `θ`, the standard longitudinal boost
at speed `c tanh θ` maps `(t, x, y, z)` to `(t', x', y, z)`, with
`ct' = ct cosh θ - x sinh θ` and `x' = x cosh θ - ct sinh θ`. -/
public def rindlerBoost (c : SpeedOfLight) (θ : ℝ) (p : RindlerEvent) : RindlerEvent :=
  (EinsteinKinematics.boostTime c ((c : ℝ) * Real.tanh θ) p.1 p.2.1,
    EinsteinKinematics.boostPosition c ((c : ℝ) * Real.tanh θ) p.1 p.2.1,
    p.2.2.1, p.2.2.2)

/-- **Future causal separation of two events.**
Events `p, q` satisfy `p.t ≤ q.t` and `g(q − p, q − p) ≤ 0`,
where `g` is the Minkowski bilinear form in coordinate time. -/
public def rindlerCausal (c : SpeedOfLight) (p q : RindlerEvent) : Prop :=
  p.1 ≤ q.1 ∧ rindlerMetric c (q - p) (q - p) ≤ 0

/-- Chart data for light speed `c > 0`: an open partial homeomorphism from `ρ > 0`
to `x > c|t|` with smooth forward and inverse Rindler maps. The required identities
specify the metric `-ρ² dη² + dρ² + dy² + dz²`, future timelike fixed-radius observers
with proper time `ρ η / c` and proper acceleration of magnitude `c² / ρ`, and the
rapidity shift `η ↦ η - θ` under the boost at speed `c tanh θ`. The causal conditions
exclude signals from `x ≤ ct` to the wedge and identify its null boundary pieces
`x = ±ct > 0` and their common edge `t = x = 0`. -/
public structure AcceleratedChartData (c : SpeedOfLight) where
  chart : OpenPartialHomeomorph RindlerEvent RindlerEvent
  source_eq : chart.source = rindlerDomain
  target_eq : chart.target = rindlerWedge c
  map_eq : EqOn chart (rindlerMap c) rindlerDomain
  inverse_eq : EqOn chart.symm (rindlerInverse c) (rindlerWedge c)
  smooth : ContDiffOn ℝ ∞ (chart : RindlerEvent → RindlerEvent) rindlerDomain
  smooth_inverse : ContDiffOn ℝ ∞ (chart.symm : RindlerEvent → RindlerEvent) (rindlerWedge c)
  pullback_metric : ∀ q ∈ rindlerDomain, ∀ u v : RindlerEvent,
    rindlerMetric c (fderiv ℝ (chart : RindlerEvent → RindlerEvent) q u)
      (fderiv ℝ (chart : RindlerEvent → RindlerEvent) q v) =
        -q.2.1 ^ 2 * u.1 * v.1 + u.2.1 * v.2.1 +
          u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2
  observers : ∀ ρ : ℝ, 0 < ρ → ∀ y z : ℝ,
    let γ : ℝ → RindlerEvent := fun η => chart (η, ρ, y, z)
    let τ : ℝ → ℝ := fun η => ρ * η / c
    let Γ : ℝ → RindlerEvent := fun s => γ ((c : ℝ) * s / ρ)
    ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ Γ ∧ τ 0 = 0 ∧
    (∀ η : ℝ,
      0 < (deriv γ η).1 ∧ rindlerMetric c (deriv γ η) (deriv γ η) = -ρ ^ 2 ∧
      HasDerivAt τ (Real.sqrt (-rindlerMetric c (deriv γ η) (deriv γ η)) / c) η ∧
      Γ (τ η) = γ η) ∧
    (∀ s : ℝ,
      rindlerMetric c (deriv Γ s) (deriv Γ s) = -(c : ℝ) ^ 2 ∧
      Real.sqrt (rindlerMetric c (deriv (deriv Γ) s) (deriv (deriv Γ) s)) =
        (c : ℝ) ^ 2 / ρ)
  boosts : ∀ θ : ℝ,
    |(c : ℝ) * Real.tanh θ| < c ∧
    rindlerBoost c θ '' rindlerWedge c = rindlerWedge c ∧
    (∀ p : RindlerEvent,
      (c : ℝ) * (rindlerBoost c θ p).1 =
        (c : ℝ) * p.1 * Real.cosh θ - p.2.1 * Real.sinh θ ∧
      (rindlerBoost c θ p).2.1 =
        p.2.1 * Real.cosh θ - (c : ℝ) * p.1 * Real.sinh θ) ∧
    (∀ q ∈ rindlerDomain,
      rindlerBoost c θ (chart q) = chart (q.1 - θ, q.2.1, q.2.2.1, q.2.2.2))
  causality_horizons :
    (∀ (γ : ℝ → RindlerEvent) (a b : ℝ), a ≤ b →
      ContinuousOn γ (Icc a b) →
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → rindlerCausal c (γ s) (γ t)) →
      (γ a).2.1 ≤ (c : ℝ) * (γ a).1 →
      ∀ s ∈ Icc a b, γ s ∉ rindlerWedge c) ∧
    (∀ (p : RindlerEvent) (ρ : ℝ), 0 < ρ → ∀ η y z : ℝ,
      p.2.1 ≤ (c : ℝ) * p.1 → ¬rindlerCausal c p (chart (η, ρ, y, z))) ∧
    frontier {p : RindlerEvent | p.2.1 ≤ (c : ℝ) * p.1} =
      {p : RindlerEvent | p.2.1 = (c : ℝ) * p.1} ∧
    frontier (rindlerWedge c) = {p : RindlerEvent | p.2.1 = (c : ℝ) * |p.1|} ∧
    (let nFuture : RindlerEvent := (1 / (c : ℝ), 1, 0, 0)
     let nPast : RindlerEvent := (1 / (c : ℝ), -1, 0, 0)
     rindlerMetric c nFuture nFuture = 0 ∧ rindlerMetric c nPast nPast = 0 ∧
     {p : RindlerEvent | p.2.1 = (c : ℝ) * p.1} =
       {p : RindlerEvent | rindlerMetric c nFuture p = 0} ∧
     {p : RindlerEvent | p.2.1 = -(c : ℝ) * p.1} =
       {p : RindlerEvent | rindlerMetric c nPast p = 0}) ∧
    {p : RindlerEvent | p.2.1 = (c : ℝ) * p.1 ∧ 0 < p.2.1} =
      frontier (rindlerWedge c) ∩ {p : RindlerEvent | 0 < p.1} ∧
    {p : RindlerEvent | p.2.1 = -(c : ℝ) * p.1 ∧ 0 < p.2.1} =
      frontier (rindlerWedge c) ∩ {p : RindlerEvent | p.1 < 0}

/-! ## A. The smooth chart -/

private lemma rindlerWedgeBounds (c : SpeedOfLight) {p : RindlerEvent} (hp : p ∈ rindlerWedge c) :
    0 < p.2.1 ∧ (c : ℝ) * p.1 / p.2.1 ∈ Ioo (-1) 1 ∧
      0 < p.2.1 ^ 2 - (c : ℝ) ^ 2 * p.1 ^ 2 := by
  have h : |(c : ℝ) * p.1| < p.2.1 := by rw [abs_mul, abs_of_pos c.pos]; exact hp
  have hx := (abs_nonneg _).trans_lt h
  refine ⟨hx, abs_lt.mp ?_, sub_pos.mpr ?_⟩
  · rwa [abs_div, abs_of_pos hx, div_lt_one hx]
  · rw [← mul_pow, ← sq_abs ((c : ℝ) * p.1)]
    exact (sq_lt_sq₀ (abs_nonneg _) hx.le).mpr h

private lemma rindlerMapInto (c : SpeedOfLight) : MapsTo (rindlerMap c) rindlerDomain
    (rindlerWedge c) := by
  intro q hq
  change 0 < q.2.1 at hq
  change (c : ℝ) * |q.2.1 * Real.sinh q.1 / c| < q.2.1 * Real.cosh q.1
  rw [abs_div, abs_of_pos c.pos, mul_div_cancel₀ _ c.pos.ne', abs_mul, abs_of_pos hq,
    Real.abs_sinh, ← Real.cosh_abs q.1]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_cosh _) hq

private lemma rindlerLeftInv (c : SpeedOfLight) {q : RindlerEvent} (hq : q ∈ rindlerDomain) :
    rindlerInverse c (rindlerMap c q) = q := by
  change 0 < q.2.1 at hq
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change Real.artanh ((c : ℝ) * (q.2.1 * Real.sinh q.1 / c) /
      (q.2.1 * Real.cosh q.1)) = q.1
    rw [mul_div_cancel₀ _ c.pos.ne', mul_div_mul_left _ _ hq.ne',
      ← Real.tanh_eq_sinh_div_cosh, Real.artanh_tanh]
  · change Real.sqrt ((q.2.1 * Real.cosh q.1) ^ 2 -
      (c : ℝ) ^ 2 * (q.2.1 * Real.sinh q.1 / c) ^ 2) = q.2.1
    rw [← mul_pow (c : ℝ), mul_div_cancel₀ _ c.pos.ne', mul_pow, mul_pow, ← mul_sub,
      Real.cosh_sq_sub_sinh_sq, mul_one, Real.sqrt_sq hq.le]

private lemma rindlerRightInv (c : SpeedOfLight) {p : RindlerEvent} (hp : p ∈ rindlerWedge c) :
    rindlerMap c (rindlerInverse c p) = p := by
  obtain ⟨hx, hu, hr⟩ := rindlerWedgeBounds c hp
  have hs : Real.sqrt (1 - ((c : ℝ) * p.1 / p.2.1) ^ 2) =
      Real.sqrt (p.2.1 ^ 2 - (c : ℝ) ^ 2 * p.1 ^ 2) / p.2.1 := by
    rw [div_pow, mul_pow, ← div_self (pow_ne_zero 2 hx.ne'), ← sub_div,
      Real.sqrt_div hr.le, Real.sqrt_sq hx.le]
  have hρ := Real.sqrt_pos.mpr hr
  simp only [rindlerMap, rindlerInverse, Real.sinh_artanh hu, Real.cosh_artanh hu, hs]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp <;> field_simp

private lemma rindlerSmooth (c : SpeedOfLight) : ContDiff ℝ ∞ (rindlerMap c) := by
  unfold rindlerMap
  fun_prop

private lemma rindlerInverseSmooth (c : SpeedOfLight) :
    ContDiffOn ℝ ∞ (rindlerInverse c) (rindlerWedge c) := by
  intro p hp
  obtain ⟨hx, ⟨hl, hu⟩, hr⟩ := rindlerWedgeBounds c hp
  have h : ContDiffAt ℝ ∞ (fun q : RindlerEvent => (c : ℝ) * q.1 / q.2.1) p :=
    (contDiffAt_const.mul contDiffAt_fst).div contDiffAt_snd.fst hx.ne'
  have hd : 0 < 1 - (c : ℝ) * p.1 / p.2.1 := sub_pos.mpr hu
  have hpos := div_pos (show 0 < 1 + (c : ℝ) * p.1 / p.2.1 by linarith) hd
  have hratio : ContDiffAt ℝ ∞ (fun q : RindlerEvent =>
      (1 + (c : ℝ) * q.1 / q.2.1) / (1 - (c : ℝ) * q.1 / q.2.1)) p :=
    (contDiffAt_const.add h).div (contDiffAt_const.sub h) hd.ne'
  have hrad : ContDiffAt ℝ ∞ (fun q : RindlerEvent =>
      q.2.1 ^ 2 - (c : ℝ) ^ 2 * q.1 ^ 2) p := by fun_prop
  apply ContDiffAt.contDiffWithinAt
  exact ((hratio.sqrt hpos.ne').log (Real.sqrt_pos.mpr hpos).ne').prodMk
    ((hrad.sqrt hr.ne').prodMk contDiffAt_snd.snd)

/-- The open chart with accelerated coordinates as source and inertial coordinates as target. -/
private def rindlerChart (c : SpeedOfLight) : OpenPartialHomeomorph RindlerEvent RindlerEvent where
  toFun := rindlerMap c
  invFun := rindlerInverse c
  source := rindlerDomain
  target := rindlerWedge c
  map_source' _ hq := rindlerMapInto c hq
  map_target' _ hp := Real.sqrt_pos.mpr (rindlerWedgeBounds c hp).2.2
  left_inv' _ hq := rindlerLeftInv c hq
  right_inv' _ hp := rindlerRightInv c hp
  open_source := isOpen_lt continuous_const continuous_snd.fst
  open_target := isOpen_lt (continuous_const.mul continuous_fst.abs) continuous_snd.fst
  continuousOn_toFun := (rindlerSmooth c).continuous.continuousOn
  continuousOn_invFun := (rindlerInverseSmooth c).continuousOn

/-! ## B. The metric and the motion of observers -/

private lemma rindlerDifferential (c : SpeedOfLight) (q u : RindlerEvent) :
    fderiv ℝ (rindlerMap c) q u =
      ((q.2.1 * (Real.cosh q.1 * u.1) + Real.sinh q.1 * u.2.1) / c,
        q.2.1 * (Real.sinh q.1 * u.1) + Real.cosh q.1 * u.2.1, u.2.2.1, u.2.2.2) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) q
  have ht := (h.snd.fst.mul h.fst.sinh).mul_const (c : ℝ)⁻¹
  have hx := h.snd.fst.mul h.fst.cosh
  have hd := (ht.prodMk (hx.prodMk h.snd.snd)).fderiv
  unfold rindlerMap
  simp only [div_eq_mul_inv]
  rw [mul_comm _ (c : ℝ)⁻¹]
  exact DFunLike.congr_fun hd u

private lemma rindlerPullback (c : SpeedOfLight) (q u v : RindlerEvent) :
    rindlerMetric c (fderiv ℝ (rindlerMap c) q u) (fderiv ℝ (rindlerMap c) q v) =
      -q.2.1 ^ 2 * u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2 := by
  rw [rindlerDifferential, rindlerDifferential]
  simp only [rindlerMetric]
  field_simp
  linear_combination (u.2.1 * v.2.1 - q.2.1 ^ 2 * u.1 * v.1) * Real.cosh_sq_sub_sinh_sq q.1

private lemma rindlerVelocity (c : SpeedOfLight) (ρ y z η : ℝ) :
    deriv (fun t => rindlerMap c (t, ρ, y, z)) η =
      (ρ * Real.cosh η / c, ρ * Real.sinh η, 0, 0) := by
  exact ((((Real.hasDerivAt_sinh η).const_mul ρ).div_const (c : ℝ)).prodMk
    (((Real.hasDerivAt_cosh η).const_mul ρ).prodMk (hasDerivAt_const η (y, z)))).deriv

private lemma rindlerProperVelocity (c : SpeedOfLight) {ρ : ℝ} (hρ : 0 < ρ) (y z : ℝ) :
    deriv (fun s => rindlerMap c ((c : ℝ) * s / ρ, ρ, y, z)) =
      fun s => (Real.cosh ((c : ℝ) * s / ρ), (c : ℝ) * Real.sinh ((c : ℝ) * s / ρ), 0, 0) := by
  funext s
  have h := (hasDerivAt_const_mul (x := s) (c : ℝ)).div_const ρ
  have ht := (h.sinh.const_mul ρ).div_const (c : ℝ)
  have hx := h.cosh.const_mul ρ
  refine (ht.prodMk (hx.prodMk (hasDerivAt_const s (y, z)))).deriv.trans ?_
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp <;> field_simp

private lemma rindlerAcceleration (c : SpeedOfLight) {ρ : ℝ} (hρ : 0 < ρ) (y z s : ℝ) :
    deriv (deriv (fun t => rindlerMap c ((c : ℝ) * t / ρ, ρ, y, z))) s =
      (Real.sinh ((c : ℝ) * s / ρ) * ((c : ℝ) / ρ),
        (c : ℝ) * (Real.cosh ((c : ℝ) * s / ρ) * ((c : ℝ) / ρ)), 0, 0) := by
  rw [rindlerProperVelocity c hρ]
  have h := (hasDerivAt_const_mul (x := s) (c : ℝ)).div_const ρ
  exact (h.cosh.prodMk ((h.sinh.const_mul (c : ℝ)).prodMk
    (hasDerivAt_const s ((0 : ℝ), (0 : ℝ))))).deriv

/-! ## C. Longitudinal boosts -/

private lemma rindlerBoostCoords (c : SpeedOfLight) (θ : ℝ) (p : RindlerEvent) :
    (c : ℝ) * (rindlerBoost c θ p).1 =
      (c : ℝ) * p.1 * Real.cosh θ - p.2.1 * Real.sinh θ ∧
    (rindlerBoost c θ p).2.1 = p.2.1 * Real.cosh θ - (c : ℝ) * p.1 * Real.sinh θ := by
  have hv : (c : ℝ) * Real.tanh θ / c = Real.tanh θ := by field_simp
  simp only [rindlerBoost, EinsteinKinematics.boostTime, EinsteinKinematics.boostPosition,
    hv, LorentzGroup.γ_tanh]
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor <;> field_simp [(Real.cosh_pos θ).ne']

private lemma rindlerBoostShift (c : SpeedOfLight) (θ : ℝ) (q : RindlerEvent) :
    rindlerBoost c θ (rindlerMap c q) = rindlerMap c (q.1 - θ, q.2.1, q.2.2.1, q.2.2.2) := by
  obtain ⟨ht, hx⟩ := rindlerBoostCoords c θ (rindlerMap c q)
  refine Prod.ext (mul_left_cancel₀ c.pos.ne' ?_) (Prod.ext ?_ rfl)
  · rw [ht]
    simp only [rindlerMap, mul_div_cancel₀ _ c.pos.ne', Real.sinh_sub]
    ring
  · rw [hx]
    simp only [rindlerMap, mul_div_cancel₀ _ c.pos.ne', Real.cosh_sub]
    ring

private lemma rindlerBoostImage (c : SpeedOfLight) (θ : ℝ) :
    rindlerBoost c θ '' rindlerWedge c = rindlerWedge c := by
  have cover : ∀ p ∈ rindlerWedge c, ∃ q ∈ rindlerDomain, rindlerMap c q = p :=
    fun p hp => ⟨rindlerInverse c p, Real.sqrt_pos.mpr (rindlerWedgeBounds c hp).2.2,
      rindlerRightInv c hp⟩
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := cover p hp
    rw [rindlerBoostShift]
    exact rindlerMapInto c hq
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := cover p hp
    refine ⟨rindlerMap c (q.1 + θ, q.2.1, q.2.2.1, q.2.2.2), rindlerMapInto c ?_, ?_⟩
    · exact hq
    · rw [rindlerBoostShift]
      simp only [add_sub_cancel_right]

/-! ## D. Causality and the horizons -/

private lemma rindlerCausalBound (c : SpeedOfLight) {p q : RindlerEvent}
    (hp : p.2.1 ≤ (c : ℝ) * p.1) (h : rindlerCausal c p q) : q ∉ rindlerWedge c := by
  obtain ⟨ht, hg⟩ := h
  simp only [rindlerMetric, Prod.fst_sub, Prod.snd_sub] at hg
  -- The two transverse squares can only decrease the longitudinal travel bound.
  have hs : (q.2.1 - p.2.1) ^ 2 ≤ ((c : ℝ) * (q.1 - p.1)) ^ 2 := by
    linarith only [hg, sq_nonneg (q.2.2.1 - p.2.2.1), sq_nonneg (q.2.2.2 - p.2.2.2)]
  have hx := (le_abs_self _).trans
    (abs_le_of_sq_le_sq hs (mul_nonneg c.pos.le (sub_nonneg.mpr ht)))
  exact not_lt_of_ge (show q.2.1 ≤ (c : ℝ) * |q.1| by
    linarith only [hp, hx, mul_le_mul_of_nonneg_left (le_abs_self q.1) c.pos.le])

private lemma rindlerFrontier {f : ℝ → ℝ} (hf : Continuous f) :
    frontier {p : RindlerEvent | f p.1 < p.2.1} = {p : RindlerEvent | p.2.1 = f p.1} := by
  have ht : Continuous (fun p : RindlerEvent => f p.1) := hf.comp continuous_fst
  have hx : Continuous (fun p : RindlerEvent => p.2.1) := continuous_snd.fst
  refine Subset.antisymm (fun p hp => Eq.symm (frontier_lt_subset_eq ht hx hp)) ?_
  intro p hp
  change p.2.1 = f p.1 at hp
  rw [(isOpen_lt ht hx).frontier_eq]
  refine ⟨?_, not_lt_of_ge hp.le⟩
  -- Approach from inside along the line of fixed time and transverse position.
  have line : MapsTo (fun x : ℝ => (p.1, x, p.2.2)) (Ioi (f p.1))
      {q : RindlerEvent | f q.1 < q.2.1} := fun _ h => h
  have hmem : p.2.1 ∈ closure (Ioi (f p.1)) := by rw [closure_Ioi]; exact hp.ge
  exact line.closure (by fun_prop) hmem

private lemma rindlerHalfspace (c : SpeedOfLight) :
    frontier {p : RindlerEvent | p.2.1 ≤ (c : ℝ) * p.1} =
      {p : RindlerEvent | p.2.1 = (c : ℝ) * p.1} := by
  rw [← frontier_compl, Set.compl_ofPred]
  simp only [not_le]
  exact rindlerFrontier (continuous_const.mul continuous_id)

/-! ## E. The accelerated frame -/

/-- **Rindler coordinates of a uniformly accelerated frame.**
Fix a positive light speed `c`.
The returned chart has source `ρ > 0`, target `x > c|t|`, forward equations
`ct = ρ sinh η`, `x = ρ cosh η`, and inverse `η = artanh(ct/x)`, `ρ = √(x²-c²t²)`;
both maps leave the transverse coordinates fixed and are smooth on their open domains.
Its defining conditions include the pullback metric `-ρ² dη² + dρ² + dy² + dz²`,
future timelike fixed-ρ observers, signed proper time `τ = ρ η / c` with `τ(0) = 0`,
proper-acceleration magnitude `c² / ρ`, and the standard subluminal boost acting by
`η ↦ η - θ` at speed `c tanh θ`.

A causal curve on a closed parameter interval is continuous and every ordered pair of
its events satisfies the Minkowski endpoint cone condition, including arbitrary transverse
motion. Such a curve starting in `x ≤ ct` never enters the wedge; no event of a fixed-ρ
observer receives a causal signal from that half-space. Its boundary has null normal and
is `x = ct`. The future and past horizons are respectively `x = ct > 0` and `x = -ct > 0`;
the common edge `t = x = 0` belongs to the wedge boundary but to neither open half-plane.

Source: David Tong, *General Relativity*, §1.2.4, Eq. (1.26), for the shifted chart, accelerated
observer and metric: https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html.

Source: David Tong, *General Relativity*, §6.1.2, Eqs. (6.259)–(6.260) and Fig. 43, for the right
wedge and its null boundaries: https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html. These
passages do not state the full smooth inverse, passive boost action and endpoint-curve conditions in
this form.

Source: W. Rindler, “Kruskal Space and the Uniformly Accelerated Frame”, American Journal of Physics
34 (1966), 1174–1178, for background: https://doi.org/10.1119/1.1972547. -/
public def rindler_coordinates (c : SpeedOfLight) : AcceleratedChartData c where
  chart := rindlerChart c
  source_eq := rfl
  target_eq := rfl
  map_eq _ _ := rfl
  inverse_eq _ _ := rfl
  smooth := (rindlerSmooth c).contDiffOn
  smooth_inverse := rindlerInverseSmooth c
  pullback_metric q _ u v := rindlerPullback c q u v
  observers := by
    intro ρ hρ y z
    rw [show ⇑(rindlerChart c) = rindlerMap c from rfl]
    dsimp only
    refine ⟨?_, ?_, by simp, ?_, ?_⟩
    · exact (rindlerSmooth c).comp (by fun_prop : ContDiff ℝ ∞ (fun η : ℝ => (η, ρ, y, z)))
    · exact (rindlerSmooth c).comp
        (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => ((c : ℝ) * s / ρ, ρ, y, z)))
    · intro η
      rw [rindlerVelocity]
      have hm : rindlerMetric c (ρ * Real.cosh η / c, ρ * Real.sinh η, 0, 0)
          (ρ * Real.cosh η / c, ρ * Real.sinh η, 0, 0) = -ρ ^ 2 := by
        simp only [rindlerMetric]
        field_simp
        linear_combination -ρ ^ 2 * Real.cosh_sq_sub_sinh_sq η
      refine ⟨div_pos (mul_pos hρ (Real.cosh_pos η)) c.pos, hm, ?_, ?_⟩
      · rw [hm, neg_neg, Real.sqrt_sq hρ.le]
        exact (hasDerivAt_const_mul ρ).div_const (c : ℝ)
      · rw [show (c : ℝ) * (ρ * η / c) / ρ = η by field_simp]
    · intro s
      constructor
      · rw [rindlerProperVelocity c hρ]
        simp only [rindlerMetric]
        linear_combination -(c : ℝ) ^ 2 * Real.cosh_sq_sub_sinh_sq ((c : ℝ) * s / ρ)
      · rw [rindlerAcceleration c hρ, ← Real.sqrt_sq (div_nonneg (sq_nonneg (c : ℝ)) hρ.le)]
        apply congrArg Real.sqrt
        simp only [rindlerMetric]
        field_simp
        linear_combination (c : ℝ) ^ 4 * Real.cosh_sq_sub_sinh_sq ((c : ℝ) * s / ρ)
  boosts := by
    intro θ
    refine ⟨?_, rindlerBoostImage c θ, rindlerBoostCoords c θ, fun q _ => rindlerBoostShift c θ q⟩
    rw [abs_mul, abs_of_pos c.pos]
    simpa using mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one θ) c.pos
  causality_horizons := by
    have hw : frontier (rindlerWedge c) = {p : RindlerEvent | p.2.1 = (c : ℝ) * |p.1|} :=
      rindlerFrontier (continuous_const.mul continuous_id.abs)
    refine ⟨?_, ?_, rindlerHalfspace c, hw, ?_, ?_, ?_⟩
    · intro γ a b hab _hcont hcausal ha s hs
      -- The endpoint condition alone suffices, even without continuity of the curve.
      exact rindlerCausalBound c ha (hcausal a (left_mem_Icc.mpr hab) s hs hs.1)
    · intro p ρ hρ η y z hp hcausal
      exact rindlerCausalBound c hp hcausal (rindlerMapInto c (show (η, ρ, y, z) ∈
        rindlerDomain from hρ))
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [rindlerMetric]; field_simp; ring
      · simp only [rindlerMetric]; field_simp; ring
      · ext p
        simp only [mem_ofPred_eq, rindlerMetric]
        field_simp
        constructor <;> intro h <;> linarith
      · ext p
        simp only [mem_ofPred_eq, rindlerMetric]
        field_simp
        constructor <;> intro h <;> linarith
    · rw [hw]
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨he, hx⟩
        rw [he] at hx
        have ht := pos_of_mul_pos_right hx c.pos.le
        exact ⟨by rwa [abs_of_pos ht], ht⟩
      · rintro ⟨he, ht⟩
        rw [abs_of_pos ht] at he
        exact ⟨he, he.symm ▸ mul_pos c.pos ht⟩
    · rw [hw]
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq, neg_mul, ← mul_neg]
      constructor
      · rintro ⟨he, hx⟩
        rw [he] at hx
        have ht := neg_pos.mp (pos_of_mul_pos_right hx c.pos.le)
        exact ⟨by rwa [abs_of_neg ht], ht⟩
      · rintro ⟨he, ht⟩
        rw [abs_of_neg ht] at he
        exact ⟨he, he.symm ▸ mul_pos c.pos (neg_pos.mpr ht)⟩

end WantedExt.Physics
