/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.PoincareBendixson
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.MonotoneTrajectory
import MathlibExt.Analysis.ODE.TubeBootstrap

/-!
# Unbounded oscillations of the basic Selkov system

For real cooperativity `γ > 1` and `α > 0` the basic Selkov system is
`x' = 1 - x y ^ γ`, `y' = α y (x y ^ (γ - 1) - 1)` on the open positive quadrant.

## Main definitions

* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.Positive`: the open positive quadrant.
* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.selkovField`: the vector field.
* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.IsForwardSolution`:
  solutions which are positive for all nonnegative times.
* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.IsPeriodicSolution`:
  nonconstant positive periodic solutions.
* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.IsOrbitallyAsymptoticallyStable`:
  Lyapunov stability and local attraction of a set.
* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.Oscillates`:
  both coordinates come arbitrarily close to `0` and become arbitrarily large
  at arbitrarily late times.
* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.EscapesMonotonically`:
  from some time on `x` is nondecreasing and `y` nonincreasing, with `x → ∞` and `y → 0`.
* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.PeriodicDiameterDiverges`:
  the diameters of the periodic orbits tend to infinity as the parameter increases to
  a given value.

## Main result

* `WantedExt.Biology.SelkovUnboundedOscillationsWanted.selkov_unbounded_oscillations`: for `γ > 1`,
  positive initial data have positive global forward solutions, and there is a unique
  `α₁ > 1 / (γ - 1)` such that some solution at `α₁` oscillates without bound; for
  `1 / (γ - 1) < α < α₁` there is exactly one periodic orbit, and it is orbitally asymptotically
  stable; for `α > α₁` every positive solution not starting at `(1, 1)` is unbounded and escapes
  monotonically; and the diameters of the periodic orbits tend to infinity as `α` increases
  to `α₁`.

## Proof

Write `α = r ^ 2`. In the coordinate `s = r (x - 1) + (y - 1) / r` and the Liénard coordinate
`G y = ∫ v in 1..y, (v - 1) v ^ (-γ)`, a trajectory above or below the line `y = 1` is an arc of
`z' = φ z - s`, where `φ` is the function `Ph y = (y - 1) / r + r (y ^ (1 - γ) - 1)` read in the
coordinate `G`. For `α ≥ α₀ = 1 / (γ - 1)`, every excursion above `y = 1` returns, and an
excursion below `y = 1` returns or escapes monotonically, giving a return relation on the
half-line `y = 1`, `x > 1`.

* The return value increases with the starting point and with `r`, because arcs are nested.
* Comparing two nested arcs with a common line shows the single-crossing property: if the return
  value at some point is at most the point, then it is smaller than the point at every larger one.
* At `α = 1 / (γ - 1)` every turn is contracting; for larger `α` small turns are expanding; for
  large `α` all returning turns are expanding.
* The threshold is the supremum of the parameters with a turn that is not expanding. At the
  threshold all turns return and are expanding, so the starting points tend to infinity and a
  solution visiting the section oscillates. For `α₀ < α < α₁` the return relation is a map with
  one attracting fixed point, giving the unique stable periodic orbit. Above `α₁` some turn does
  not return, so every solution not starting at the equilibrium escapes.
* The fixed points tend to infinity at the threshold by continuity of the return relation.

The oscillating solution at `α₁` cannot escape monotonically, which makes `α₁` unique.

Source: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis",
Journal of Mathematical Biology (2021), Eqs. (9)–(10), Proposition 1 and Theorem 2
(not read; unverified); E. E. Selkov, "Self-oscillations in glycolysis. I. A simple kinetic
model", European Journal of Biochemistry (1968) (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.SelkovUnboundedOscillationsWanted

open Filter Set
open scoped Topology
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

/-- Strictly positive substrate and product concentrations. -/
def Positive (p : Plane) : Prop :=
  0 < p 0 ∧ 0 < p 1

/-- The basic Selkov vector field `(x, y) ↦ (1 - x y^γ, α y (x y^(γ-1) - 1))`, with parameter `α`
and real cooperativity exponent `γ` (real powers, meant for `y > 0`). -/
noncomputable def selkovField (α γ : ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 ![1 - p 0 * Real.rpow (p 1) γ,
    α * p 1 * (p 0 * Real.rpow (p 1) (γ - 1) - 1)]

/-- A solution defined and positive for all forward times; negative times are unrestricted. -/
def IsForwardSolution (α γ : ℝ) (z : ℝ → Plane) : Prop :=
  IsIntegralCurveOn z (fun _ p => selkovField α γ p) (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ), Positive (z t)

/-- A nonconstant positive periodic solution with a strictly positive period. -/
def IsPeriodicSolution (α γ : ℝ) (z : ℝ → Plane) : Prop :=
  IsIntegralCurve z (fun _ p => selkovField α γ p) ∧
    (∀ t, Positive (z t)) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic z T) ∧
    ∃ s t : ℝ, z s ≠ z t

/-- Lyapunov stability and local attraction to the orbit as a set, allowing phase shifts. -/
def IsOrbitallyAsymptoticallyStable (α γ : ℝ) (K : Set Plane) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℝ → Plane, IsForwardSolution α γ z →
      Metric.infDist (z 0) K < δ →
      ∀ t ∈ Ici (0 : ℝ), Metric.infDist (z t) K < ε) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → Plane, IsForwardSolution α γ z →
    Metric.infDist (z 0) K < δ →
    Tendsto (fun t => Metric.infDist (z t) K) atTop (nhds 0)

/-- For a positive curve, these arbitrarily late threshold crossings express coordinate
liminf zero and limsup positive infinity, separately for both coordinates. -/
def Oscillates (z : ℝ → Plane) : Prop :=
  (∀ (i : Fin 2) (ε : ℝ), 0 < ε → ∀ T : ℝ, ∃ t : ℝ,
    0 ≤ t ∧ T ≤ t ∧ z t i < ε) ∧
  ∀ (i : Fin 2) (R T : ℝ), ∃ t : ℝ, 0 ≤ t ∧ T ≤ t ∧ R < z t i

/-- Eventually the substrate increases and the product decreases, with limits infinity
and zero respectively. Monotonicity is required on one common forward tail. -/
def EscapesMonotonically (z : ℝ → Plane) : Prop :=
  (∃ T : ℝ, 0 ≤ T ∧
    MonotoneOn (fun t => z t 0) (Ici T) ∧ AntitoneOn (fun t => z t 1) (Ici T)) ∧
  Tendsto (fun t => z t 0) atTop atTop ∧
  Tendsto (fun t => z t 1) atTop (nhds 0)

/-- The one-sided limit of periodic-orbit diameters is infinity as `α` approaches `α₁`
from below, within the periodic regime. Quantification over all representatives makes
this independent of a choice of phase or parametrization. -/
def PeriodicDiameterDiverges (γ α₁ : ℝ) : Prop :=
  ∀ R : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ,
    1 / (γ - 1) < α → α < α₁ → α₁ - δ < α →
    ∀ z : ℝ → Plane, IsPeriodicSolution α γ z → R < Metric.diam (range z)

/-! ### The Liénard coordinate and characteristic -/

private theorem le_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope f f' hlt hc hd
    have h1 := h0 c hc1
    rw [hc2] at h1
    have h2 : 0 < b - a := by linarith
    by_contra hn
    linarith [div_neg_of_neg_of_pos (show f b - f a < 0 by linarith) h2]

private theorem lt_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Ioo a b, 0 < f' x) : f a < f b := by
  obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope f f' hab hc hd
  have h1 := h0 c hc1
  rw [hc2] at h1
  have h2 : 0 < b - a := by linarith
  by_contra hn
  linarith [div_nonpos_of_nonpos_of_nonneg (show f b - f a ≤ 0 by linarith) h2.le]

/-- The Liénard coordinate. -/
private noncomputable def G (γ y : ℝ) : ℝ := ∫ v in (1:ℝ)..y, (v - 1) * v ^ (-γ)

/-- The Liénard characteristic. -/
private noncomputable def Ph (γ r y : ℝ) : ℝ := (y - 1) / r + r * (y ^ (1 - γ) - 1)

private theorem G_one (γ : ℝ) : G γ 1 = 0 := by simp [G]

private theorem Ph_one (γ r : ℝ) : Ph γ r 1 = 0 := by simp [Ph]

private theorem G_deriv (γ : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (G γ) ((y - 1) * y ^ (-γ)) y := by
  have hc : ContinuousOn (fun v : ℝ => (v - 1) * v ^ (-γ)) (Ioi 0) := by
    intro v hv
    have hv' : v ≠ 0 := (mem_Ioi.1 hv).ne'
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const v (-γ) (Or.inl hv'))).continuousWithinAt
  have hsub : uIcc 1 y ⊆ Ioi (0 : ℝ) := by
    intro v hv
    have : min 1 y ≤ v := hv.1
    exact lt_of_lt_of_le (lt_min one_pos hy) this
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hy) (hc.continuousAt (Ioi_mem_nhds hy))

private theorem Ph_deriv (γ r : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Ph γ r) (1 / r + r * ((1 - γ) * y ^ (-γ))) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y - 1) / r) (1 / r) y :=
    ((hasDerivAt_id y).sub_const 1).div_const r
  have h2 : HasDerivAt (fun y : ℝ => y ^ (1 - γ)) ((1 - γ) * y ^ (-γ)) y := by
    have := Real.hasDerivAt_rpow_const (x := y) (p := 1 - γ) (Or.inl hy.ne')
    convert this using 2
    ring_nf
  exact h1.add ((h2.sub_const 1).const_mul r)

private theorem G_cont (γ : ℝ) {s : Set ℝ} (hs : ∀ y ∈ s, 0 < y) : ContinuousOn (G γ) s :=
  fun y hy => (G_deriv γ (hs y hy)).continuousAt.continuousWithinAt

private theorem Ph_cont (γ r : ℝ) {s : Set ℝ} (hs : ∀ y ∈ s, 0 < y) : ContinuousOn (Ph γ r) s :=
  fun y hy => (Ph_deriv γ r (hs y hy)).continuousAt.continuousWithinAt

private theorem G_lt_right {γ y1 y2 : ℝ} (h1 : 1 ≤ y1) (h : y1 < y2) : G γ y1 < G γ y2 := by
  refine lt_of_deriv h (G_cont γ fun y hy => by linarith [hy.1])
    (fun y hy => G_deriv γ (by linarith [hy.1])) fun y hy => ?_
  have : 0 < y := by linarith [hy.1]
  exact mul_pos (by linarith [hy.1]) (Real.rpow_pos_of_pos this _)

private theorem G_lt_left {γ y1 y2 : ℝ} (h0 : 0 < y2) (h1 : y1 ≤ 1) (h : y2 < y1) :
    G γ y1 < G γ y2 := by
  have := lt_of_deriv (f := fun y => - G γ y) h
    (G_cont γ fun y hy => by linarith [hy.1]).neg
    (fun y hy => (G_deriv γ (by linarith [hy.1])).neg) fun y hy => ?_
  · simpa using this
  · have h3 : 0 < y := by linarith [hy.1]
    have := mul_pos (show 0 < 1 - y by linarith [hy.2]) (Real.rpow_pos_of_pos h3 (-γ))
    linarith

private theorem G_pos_right {γ y : ℝ} (h : 1 < y) : 0 < G γ y := by
  simpa [G_one] using G_lt_right (γ := γ) le_rfl h

private theorem G_pos_left {γ y : ℝ} (h0 : 0 < y) (h : y < 1) : 0 < G γ y := by
  simpa [G_one] using G_lt_left (γ := γ) h0 le_rfl h

private theorem rpow_neg_mul {γ y : ℝ} (hy : 0 < y) : y ^ (-γ) * y ^ γ = 1 := by
  rw [← Real.rpow_add hy]; simp

private theorem bern {γ y : ℝ} (hγ : 1 < γ) (hy : 0 < y) : γ * (y - 1) ≤ y ^ γ - 1 := by
  have := one_add_mul_self_le_rpow_one_add (s := y - 1) (by linarith) hγ.le
  rw [show 1 + (y - 1) = y by ring] at this
  linarith

private theorem bern_lt {γ y : ℝ} (hγ : 1 < γ) (hy : 0 < y) (h1 : y ≠ 1) :
    γ * (y - 1) < y ^ γ - 1 := by
  have := one_add_mul_self_lt_rpow_one_add (s := y - 1) (by linarith) (sub_ne_zero.2 h1) hγ
  rw [show 1 + (y - 1) = y by ring] at this
  linarith

private theorem bern' {γ y : ℝ} (hγ : 1 < γ) (hy : 1 ≤ y) :
    y ^ γ - 1 ≤ γ * y ^ (γ - 1) * (y - 1) := by
  have h0 : 0 < y := by linarith
  have h := bern hγ (inv_pos.2 h0)
  have hw : 0 < y ^ γ := Real.rpow_pos_of_pos h0 _
  rw [Real.inv_rpow h0.le] at h
  have h2 := mul_le_mul_of_nonneg_right h hw.le
  rw [sub_mul, inv_mul_cancel₀ hw.ne'] at h2
  have h3 : y ^ (γ - 1) = y ^ γ * y⁻¹ := by
    rw [Real.rpow_sub h0, Real.rpow_one, div_eq_mul_inv]
  rw [h3]
  have h4 : γ * (y⁻¹ - 1) * y ^ γ = - (γ * (y ^ γ * y⁻¹) * (y - 1)) := by
    field_simp
    ring
  linarith

/-- One-sided Lipschitz bound to the right of the vertical nullcline. -/
private theorem Ph_right {γ r M y1 y2 : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (h1 : 1 ≤ y1) (h : y1 ≤ y2) (hM : y2 ≤ M) :
    Ph γ r y2 - Ph γ r y1 ≤ γ * M ^ (γ - 1) / r * (G γ y2 - G γ y1) := by
  set C := γ * M ^ (γ - 1) / r with hC
  have := le_of_deriv (f := fun y => C * G γ y - Ph γ r y) h
    (((G_cont γ fun y hy => by linarith [hy.1]).const_smul C).sub
      (Ph_cont γ r fun y hy => by linarith [hy.1]))
    (fun y hy => ((G_deriv γ (by linarith [hy.1])).const_mul C).sub
      (Ph_deriv γ r (by linarith [hy.1]))) fun y hy => ?_
  · linarith
  · have h0 : 1 < y := by linarith [hy.1]
    have h0' : 0 < y := by linarith
    have hu := Real.rpow_pos_of_pos h0' (-γ)
    have huw := rpow_neg_mul (γ := γ) h0'
    have hb1 := bern' hγ h0.le
    have hm : y ^ (γ - 1) ≤ M ^ (γ - 1) :=
      Real.rpow_le_rpow h0'.le (by linarith [hy.2]) (by linarith)
    have e : C * ((y - 1) * y ^ (-γ)) - (1 / r + r * ((1 - γ) * y ^ (-γ))) =
        y ^ (-γ) / r * (γ * M ^ (γ - 1) * (y - 1) - y ^ γ + r ^ 2 * (γ - 1)) := by
      have : (1 : ℝ) / r = y ^ (-γ) * y ^ γ / r := by rw [huw]
      rw [this, hC]
      field_simp
      ring
    rw [e]
    refine mul_nonneg (by positivity) ?_
    have : γ * y ^ (γ - 1) * (y - 1) ≤ γ * M ^ (γ - 1) * (y - 1) := by
      gcongr
    linarith

/-- On the left the characteristic grows at least linearly in the Liénard coordinate. -/
private theorem Ph_left {γ r y1 y2 : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (h0 : 0 < y2) (h : y2 ≤ y1) (h1 : y1 ≤ 1) :
    r * (γ - 1) * (G γ y2 - G γ y1) ≤ Ph γ r y2 - Ph γ r y1 := by
  set k := r * (γ - 1) with hk
  have := le_of_deriv (f := fun y => k * G γ y - Ph γ r y) h
    (((G_cont γ fun y hy => by linarith [hy.1]).const_smul k).sub
      (Ph_cont γ r fun y hy => by linarith [hy.1]))
    (fun y hy => ((G_deriv γ (by linarith [hy.1])).const_mul k).sub
      (Ph_deriv γ r (by linarith [hy.1]))) fun y hy => ?_
  · linarith
  · have h0' : 0 < y := by linarith [hy.1]
    have hy1 : y < 1 := by linarith [hy.2]
    have hu : 1 ≤ y * y ^ (-γ) := by
      have : y * y ^ (-γ) = y ^ (1 - γ) := by
        rw [sub_eq_add_neg, Real.rpow_add h0', Real.rpow_one]
      rw [this]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0' hy1.le (by linarith)
    have e : k * ((y - 1) * y ^ (-γ)) - (1 / r + r * ((1 - γ) * y ^ (-γ))) =
        k * (y * y ^ (-γ)) - 1 / r := by rw [hk]; ring
    rw [e]
    have hk0 : 0 < k := mul_pos hr (by linarith)
    have hk1 : 1 / r ≤ k := by
      rw [div_le_iff₀ hr, hk]; nlinarith
    nlinarith

private theorem Ph_anti_param {γ r1 r2 y : ℝ} (hγ : 1 < γ) (hr : 0 < r1) (h : r1 ≤ r2)
    (hy : 1 ≤ y) :
    Ph γ r2 y ≤ Ph γ r1 y := by
  have h1 : y ^ (1 - γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
  have h2 : (y - 1) / r2 ≤ (y - 1) / r1 := div_le_div_of_nonneg_left (by linarith) hr h
  have h3 : r2 * (y ^ (1 - γ) - 1) ≤ r1 * (y ^ (1 - γ) - 1) :=
    mul_le_mul_of_nonpos_right h (by linarith)
  unfold Ph; linarith

private theorem Ph_mono_param {γ r1 r2 y : ℝ} (hγ : 1 < γ) (hr : 0 < r1) (h : r1 ≤ r2) (h0 : 0 < y)
    (hy : y ≤ 1) : Ph γ r1 y ≤ Ph γ r2 y := by
  have h1 : 1 ≤ y ^ (1 - γ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 hy (by linarith)
  have h2 : (1 - y) / r2 ≤ (1 - y) / r1 := div_le_div_of_nonneg_left (by linarith) hr h
  have h3 : r1 * (y ^ (1 - γ) - 1) ≤ r2 * (y ^ (1 - γ) - 1) :=
    mul_le_mul_of_nonneg_right h (by linarith)
  have h4 : ∀ r, (y - 1) / r = - ((1 - y) / r) := fun r => by ring
  unfold Ph; rw [h4, h4]; linarith

private theorem Ph_pos_left {γ r y : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (h0 : 0 < y) (h1 : y < 1) : 0 < Ph γ r y := by
  have := Ph_left hγ hr hb h0 h1.le le_rfl
  rw [G_one, Ph_one] at this
  have h2 := G_pos_left (γ := γ) h0 h1
  have h3 : 0 < r * (γ - 1) := mul_pos hr (by linarith)
  nlinarith

/-- At the critical parameter the characteristic is compared with a line. -/
private theorem Ph_crit {γ r y1 y2 : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : r ^ 2 * (γ - 1) = 1)
    (h0 : 0 < y1) (h : y1 < y2) (h1 : y2 ≤ 1 ∨ 1 ≤ y1) :
    Ph γ r y1 - γ / r * G γ y1 < Ph γ r y2 - γ / r * G γ y2 := by
  refine lt_of_deriv (f := fun y => Ph γ r y - γ / r * G γ y) h
    ((Ph_cont γ r fun y hy => by linarith [hy.1]).sub
      ((G_cont γ fun y hy => by linarith [hy.1]).const_smul (γ / r)))
    (fun y hy => (Ph_deriv γ r (by linarith [hy.1])).sub
      ((G_deriv γ (by linarith [hy.1])).const_mul (γ / r))) fun y hy => ?_
  have h0' : 0 < y := by linarith [hy.1]
  have hne : y ≠ 1 := by
    rcases h1 with h1 | h1
    · exact (by linarith [hy.2] : y < 1).ne
    · exact (by linarith [hy.1] : 1 < y).ne'
  have hu := Real.rpow_pos_of_pos h0' (-γ)
  have huw := rpow_neg_mul (γ := γ) h0'
  have hb1 := bern_lt hγ h0' hne
  have e : (1 / r + r * ((1 - γ) * y ^ (-γ))) - γ / r * ((y - 1) * y ^ (-γ)) =
      y ^ (-γ) / r * (y ^ γ - r ^ 2 * (γ - 1) - γ * (y - 1)) := by
    have : (1 : ℝ) / r = y ^ (-γ) * y ^ γ / r := by rw [huw]
    rw [this]
    field_simp
    ring
  rw [e, hb]
  exact mul_pos (by positivity) (by linarith)

/-- The characteristic is nonpositive on the right as long as `y ^ γ ≤ r ^ 2 (γ - 1)`. -/
private theorem Ph_nonpos {γ r Y y : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hY : Y ^ γ ≤ r ^ 2 * (γ - 1))
    (h1 : 1 ≤ y) (h : y ≤ Y) : Ph γ r y ≤ 0 := by
  have := le_of_deriv (f := fun y => - Ph γ r y) h1
    (Ph_cont γ r fun y hy => by linarith [hy.1]).neg
    (fun y hy => (Ph_deriv γ r (by linarith [hy.1])).neg) fun v hv => ?_
  · simp only [Ph_one] at this
    linarith
  · have h0' : 0 < v := by linarith [hv.1]
    have hu := Real.rpow_pos_of_pos h0' (-γ)
    have huw := rpow_neg_mul (γ := γ) h0'
    have hle : v ^ γ ≤ Y ^ γ := Real.rpow_le_rpow h0'.le (by linarith [hv.2]) (by linarith)
    have e : -(1 / r + r * ((1 - γ) * v ^ (-γ))) =
        v ^ (-γ) / r * (r ^ 2 * (γ - 1) - v ^ γ) := by
      have : (1 : ℝ) / r = v ^ (-γ) * v ^ γ / r := by rw [huw]
      rw [this]
      field_simp
      ring
    rw [e]
    exact mul_nonneg (by positivity) (by linarith)

/-! ### Arcs over the axis -/

section

open MathlibExt.Analysis.ODE

/-- Positivity barrier with a linear lower bound for the derivative. -/
private theorem barrier {D D' : ℝ → ℝ} {p q C : ℝ} (hc : ContinuousOn D (Icc p q))
    (hd : ∀ s ∈ Ioo p q, HasDerivAt D (D' s) s) (h0 : 0 < D p)
    (h : ∀ s ∈ Ioo p q, 0 < D s → -C * D s ≤ D' s) : ∀ s ∈ Icc p q, 0 < D s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s1, hs1, hD1⟩ := hcon
  set Bad : Set ℝ := Icc p s1 ∩ D ⁻¹' (Iic 0) with hBad
  have hcl : IsClosed Bad :=
    (hc.mono (Icc_subset_Icc_right hs1.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : Bad.Nonempty := ⟨s1, ⟨hs1.1, le_rfl⟩, hD1⟩
  have hbdd : BddBelow Bad := ⟨p, fun x hx => hx.1.1⟩
  have hmem := hcl.csInf_mem hne hbdd
  set s0 := sInf Bad with hs0
  have hs0D : D s0 ≤ 0 := hmem.2
  have hp : p < s0 := by
    rcases hmem.1.1.eq_or_lt with h1 | h1
    · rw [← h1] at hs0D; linarith
    · exact h1
  have hs0q : s0 ≤ q := hmem.1.2.trans hs1.2
  have hpos : ∀ s ∈ Ico p s0, 0 < D s := by
    intro s hs
    by_contra hn
    have : s ∈ Bad := ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.1 hn⟩
    exact absurd (csInf_le hbdd this) (not_le.2 hs.2)
  have key := le_of_deriv (f := fun s => Real.exp (C * s) * D s)
    (f' := fun s => Real.exp (C * s) * C * D s + Real.exp (C * s) * D' s) hp.le
    ((by fun_prop : Continuous fun s => Real.exp (C * s)).continuousOn.mul
      (hc.mono (Icc_subset_Icc_right hs0q)))
    (fun s hs => by
      have h1 : HasDerivAt (fun s => Real.exp (C * s)) (Real.exp (C * s) * C) s := by
        simpa using ((hasDerivAt_id s).const_mul C).exp
      exact h1.mul (hd s ⟨hs.1, hs.2.trans_le hs0q⟩))
    (fun s hs => by
      have h1 := h s ⟨hs.1, hs.2.trans_le hs0q⟩ (hpos s ⟨hs.1.le, hs.2⟩)
      have h2 := Real.exp_pos (C * s)
      nlinarith)
  have h2 := mul_pos (Real.exp_pos (C * p)) h0
  have h3 := mul_nonneg (Real.exp_pos (C * s0)).le (neg_nonneg.2 hs0D)
  nlinarith

/-- A solution of `z' = φ z - s`, positive after its start on the axis. -/
private structure Half (φ : ℝ → ℝ) (b t : ℝ) (z : ℝ → ℝ) : Prop where
  lt : b < t
  cont : ContinuousOn z (Icc b t)
  contφ : ContinuousOn (fun s => φ (z s)) (Icc b t)
  zb : z b = 0
  pos : ∀ s ∈ Ioo b t, 0 < z s
  der : ∀ s ∈ Ioo b t, HasDerivAt z (φ (z s) - s) s
  dif : ∀ s ∈ Ioo b t, ∃ d, HasDerivAt (fun s => φ (z s)) (d * (φ (z s) - s)) s

/-- A solution arc of `z' = φ z - s` over the axis. -/
private structure Arc (φ : ℝ → ℝ) (b t : ℝ) (z : ℝ → ℝ) : Prop extends Half φ b t z where
  zt : z t = 0

private theorem Half.nonneg {φ : ℝ → ℝ} {b t : ℝ} {z : ℝ → ℝ} (h : Half φ b t z) (ht : 0 ≤ z t) :
    ∀ s ∈ Icc b t, 0 ≤ z s := by
  intro s hs
  rcases hs.1.eq_or_lt with h1 | h1
  · rw [← h1, h.zb]
  · rcases hs.2.eq_or_lt with h2 | h2
    · rw [h2]; exact ht
    · exact (h.pos s ⟨h1, h2⟩).le

private theorem Arc.neg_after {φ : ℝ → ℝ} {b t : ℝ} {z : ℝ → ℝ} (h : Arc φ b t z) {s0 : ℝ}
    (hs0 : s0 ∈ Ioo b t) (h0 : φ (z s0) - s0 ≤ 0) : ∀ s ∈ Ioo s0 t, φ (z s) - s < 0 := by
  choose! d hd using h.dif
  have hV : ∀ s ∈ Ioo b t, HasDerivAt (fun s => φ (z s) - s) (d s * (φ (z s) - s) - 1) s :=
    fun s hs => (hd s hs).sub (hasDerivAt_id s)
  have hle : ∀ s ∈ Ioo s0 t, φ (z s) - s ≤ 0 := by
    intro s hs
    refine image_le_of_deriv_right_lt_deriv_boundary (a := s0) (b := s)
      (f := fun s => φ (z s) - s) (f' := fun s => d s * (φ (z s) - s) - 1)
      (B := fun _ => 0) (B' := fun _ => 0) ?_ ?_ h0 (fun _ => hasDerivAt_const _ _) ?_
      ⟨hs.1.le, le_rfl⟩
    · intro u hu
      exact (hV u ⟨by linarith [hu.1, hs0.1],
        by linarith [hu.2, hs.2]⟩).continuousAt.continuousWithinAt
    · intro u hu
      exact (hV u ⟨by linarith [hu.1, hs0.1], by linarith [hu.2, hs.2]⟩).hasDerivWithinAt
    · intro u _ hu
      simp [hu]
  intro s hs
  refine lt_of_le_of_ne (hle s hs) fun heq => ?_
  have h1 := hV s ⟨by linarith [hs.1, hs0.1], hs.2⟩
  rw [heq, mul_zero, zero_sub] at h1
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left
    (nhdsWithin_mono s (fun u (hu : u ∈ Iio s) => (mem_Iio.1 hu).ne))
  have h3 : ∀ᶠ u in 𝓝[<] s, slope (fun s => φ (z s) - s) s u < 0 :=
    h2.eventually (Iio_mem_nhds (by norm_num))
  have h4 : ∀ᶠ u in 𝓝[<] s, u ∈ Ioo s0 s := Ioo_mem_nhdsLT hs.1
  obtain ⟨u, hu1, hu2⟩ := (h3.and h4).exists
  rw [slope_def_field, heq, sub_zero] at hu1
  have h5 := hle u ⟨hu2.1, hu2.2.trans hs.2⟩
  have h6 : 0 ≤ (φ (z u) - u) / (u - s) := div_nonneg_of_nonpos h5 (by linarith [hu2.2])
  linarith

/-- Arcs are unimodal. -/
private theorem Arc.peak {φ : ℝ → ℝ} {b t : ℝ} {z : ℝ → ℝ} (h : Arc φ b t z) :
    ∃ m ∈ Ioo b t, (∀ s ∈ Ioo b m, 0 < φ (z s) - s) ∧ ∀ s ∈ Ioo m t, φ (z s) - s < 0 := by
  have hex1 : ∀ s1 ∈ Ioo b t, ∃ s ∈ Ioo b s1, 0 < φ (z s) - s := by
    intro s1 hs1
    by_contra hcon
    push Not at hcon
    have := le_of_deriv (f := fun s => - z s) (f' := fun s => -(φ (z s) - s)) hs1.1.le
      (h.cont.mono (Icc_subset_Icc_right hs1.2.le)).neg
      (fun s hs => (h.der s ⟨hs.1, hs.2.trans hs1.2⟩).neg)
      (fun s hs => by have := hcon s hs; linarith)
    simp only [h.zb] at this
    linarith [h.pos s1 hs1]
  have hex2 : ∀ s1 ∈ Ioo b t, ∃ s ∈ Ioo s1 t, φ (z s) - s < 0 := by
    intro s1 hs1
    by_contra hcon
    push Not at hcon
    have := le_of_deriv (f := z) (f' := fun s => (φ (z s) - s)) hs1.2.le
      (h.cont.mono (Icc_subset_Icc_left hs1.1.le))
      (fun s hs => (h.der s ⟨hs1.1.trans hs.1, hs.2⟩))
      (fun s hs => hcon s hs)
    rw [h.zt] at this
    linarith [h.pos s1 hs1]
  have hmid : (b + t) / 2 ∈ Ioo b t := ⟨by linarith [h.lt], by linarith [h.lt]⟩
  set A : Set ℝ := {s | s ∈ Ioo b t ∧ 0 < φ (z s) - s} with hA
  obtain ⟨s2, hs2, hs2'⟩ := hex1 _ hmid
  have hs2A : s2 ∈ A := ⟨⟨hs2.1, hs2.2.trans hmid.2⟩, hs2'⟩
  obtain ⟨s3, hs3, hs3'⟩ := hex2 _ hmid
  have hs3m : s3 ∈ Ioo b t := ⟨hmid.1.trans hs3.1, hs3.2⟩
  have hub : ∀ s ∈ A, s ≤ s3 := by
    intro s hs
    by_contra hn
    have := h.neg_after hs3m hs3'.le s ⟨not_le.1 hn, hs.1.2⟩
    linarith [hs.2]
  have hbdd : BddAbove A := ⟨s3, hub⟩
  have hm1 : s2 ≤ sSup A := le_csSup hbdd hs2A
  have hm2 : sSup A ≤ s3 := csSup_le ⟨s2, hs2A⟩ hub
  refine ⟨sSup A, ⟨by linarith [hs2.1], by linarith [hs3.2]⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨s', hs'A, hs'⟩ := exists_lt_of_lt_csSup ⟨s2, hs2A⟩ hs.2
    by_contra hn
    have := h.neg_after ⟨hs.1, hs'.trans hs'A.1.2⟩ (not_lt.1 hn) s' ⟨hs', hs'A.1.2⟩
    linarith [hs'A.2]
  · intro s hs
    have h1 : (sSup A + s) / 2 ∈ Ioo b t := ⟨by linarith [hs2.1, hs.1], by linarith [hs.1, hs.2]⟩
    refine h.neg_after h1 (not_lt.1 fun hp => ?_) s ⟨by linarith [hs.1], hs.2⟩
    have := le_csSup hbdd (show (sSup A + s) / 2 ∈ A from ⟨h1, hp⟩)
    linarith [hs.1]

private theorem strictMono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) := fun _ hx _ hy hxy =>
  lt_of_deriv hxy (hc.mono (Icc_subset_Icc hx.1 hy.2))
    (fun u hu => hd u ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩)
    (fun u hu => h0 u ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩)

/-- Image of an interval under a strictly increasing continuous function. -/
private theorem image_Icc_of_strictMono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) : f '' Icc a b = Icc (f a) (f b) := by
  refine Subset.antisymm ?_ (intermediate_value_Icc hab hc)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hm.monotoneOn ⟨le_rfl, hab⟩ hx hx.1, hm.monotoneOn hx ⟨hab, le_rfl⟩ hx.2⟩

/-- The inverse of a strictly increasing continuous function on a compact interval. -/
private theorem inv_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    ContinuousOn (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) := by
  have him := image_Icc_of_strictMono hab hc hm
  set T := Function.invFunOn f (Icc a b)
  have hT : ∀ x ∈ Icc a b, T (f x) = x := fun x hx => hm.injOn.leftInvOn_invFunOn hx
  rw [continuousOn_iff_isClosed]
  intro K hK
  refine ⟨f '' (Icc a b ∩ K), ?_, ?_⟩
  · exact ((isCompact_Icc.inter_right hK).image_of_continuousOn
      (hc.mono inter_subset_left)).isClosed
  · ext v
    constructor
    · rintro ⟨h1, h2⟩
      rw [← him] at h2
      obtain ⟨x, hx, rfl⟩ := h2
      have h1' : T (f x) ∈ K := h1
      rw [hT x hx] at h1'
      exact ⟨⟨x, ⟨hx, h1'⟩, rfl⟩, him ▸ ⟨x, hx, rfl⟩⟩
    · rintro ⟨⟨x, ⟨hx, hxK⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      change T (f x) ∈ K
      rw [hT x hx]; exact hxK

/-- Comparison of two integrals along increasing branches, level by level. -/
private theorem branch_compare {z1 z2 V1 V2 F1 F2 : ℝ → ℝ} {b1 p1 b2 p2 c : ℝ} (h1 : b1 < p1)
    (h2 : b2 < p2) (hz1 : ContinuousOn z1 (Icc b1 p1)) (hz2 : ContinuousOn z2 (Icc b2 p2))
    (hF1 : ContinuousOn F1 (Icc b1 p1)) (hF2 : ContinuousOn F2 (Icc b2 p2))
    (hd1 : ∀ s ∈ Ioo b1 p1, HasDerivAt z1 (V1 s) s) (hd2 : ∀ s ∈ Ioo b2 p2, HasDerivAt z2 (V2 s) s)
    (hV1 : ∀ s ∈ Ioo b1 p1, 0 < V1 s) (hV2 : ∀ s ∈ Ioo b2 p2, 0 < V2 s)
    (hb : z1 b1 = z2 b2) (hp1 : z1 p1 = c) (hp2 : z2 p2 = c)
    (hcmp : ∀ s1 ∈ Ioo b1 p1, ∀ s2 ∈ Ioo b2 p2, z1 s1 = z2 s2 → F1 s1 / V1 s1 ≤ F2 s2 / V2 s2) :
    ∫ s in b1..p1, F1 s ≤ ∫ s in b2..p2, F2 s := by
  have prep : ∀ {z V F : ℝ → ℝ} {b p : ℝ}, b < p → ContinuousOn z (Icc b p) →
      ContinuousOn F (Icc b p) → (∀ s ∈ Ioo b p, HasDerivAt z (V s) s) →
      (∀ s ∈ Ioo b p, 0 < V s) → ∃ X X' : ℝ → ℝ, ContinuousOn X (Icc (z b) (z p)) ∧
        X (z b) = 0 ∧ X (z p) = ∫ s in b..p, F s ∧
        ∀ v ∈ Ioo (z b) (z p), HasDerivAt X (X' v) v ∧ ∃ s ∈ Ioo b p, z s = v ∧
          X' v = F s / V s := by
    intro z V F b p hbp hz hF hd hV
    have hm := strictMono_of_deriv hz hd hV
    have him := image_Icc_of_strictMono hbp.le hz hm
    set T := Function.invFunOn z (Icc b p) with hTdef
    have hT : ∀ x ∈ Icc b p, T (z x) = x := fun x hx => hm.injOn.leftInvOn_invFunOn hx
    have hTc := inv_continuousOn hbp.le hz hm
    have hU : ContinuousOn (fun s => ∫ u in b..s, F u) (Icc b p) := by
      have := intervalIntegral.continuousOn_primitive_interval
        (μ := MeasureTheory.volume) (f := F) (a := b) (b := p)
        (by rw [uIcc_of_le hbp.le]; exact hF.integrableOn_Icc)
      rwa [uIcc_of_le hbp.le] at this
    have hTm : MapsTo T (Icc (z b) (z p)) (Icc b p) := by
      intro v hv
      rw [← him] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      rw [hT x hx]; exact hx
    refine ⟨(fun s => ∫ u in b..s, F u) ∘ T, fun v => F (T v) / V (T v), hU.comp hTc hTm, ?_, ?_,
      ?_⟩
    · simp [hT b ⟨le_rfl, hbp.le⟩]
    · simp [hT p ⟨hbp.le, le_rfl⟩]
    · intro v hv
      have hv' : v ∈ z '' Icc b p := by rw [him]; exact Ioo_subset_Icc_self hv
      obtain ⟨x, hx, rfl⟩ := hv'
      have hx1 : x ∈ Ioo b p := by
        refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
        · rintro rfl; exact lt_irrefl _ hv.1
        · rintro rfl; exact lt_irrefl _ hv.2
      have hFd : HasDerivAt (fun s => ∫ u in b..s, F u) (F x) x := by
        have hFi : IntervalIntegrable F MeasureTheory.volume b x :=
          ContinuousOn.intervalIntegrable_of_Icc hx1.1.le (hF.mono (Icc_subset_Icc_right hx.2))
        refine intervalIntegral.integral_hasDerivAt_right hFi ?_
          (hF.continuousAt (Icc_mem_nhds hx1.1 hx1.2))
        exact (hF.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hx1
      have := (hasDerivWithinAt_reparametrize hx hz hm (hd x hx1).hasDerivWithinAt
        hFd.hasDerivWithinAt (hV x hx1).ne').2
      rw [him] at this
      refine ⟨?_, x, hx1, rfl, by simp only [hT x hx]⟩
      simp only [hT x hx]
      exact this.hasDerivAt (Icc_mem_nhds hv.1 hv.2)
  obtain ⟨X1, X1', hX1c, hX10, hX1e, hX1d⟩ := prep h1 hz1 hF1 hd1 hV1
  obtain ⟨X2, X2', hX2c, hX20, hX2e, hX2d⟩ := prep h2 hz2 hF2 hd2 hV2
  have hlt : z1 b1 < c := hp1 ▸ strictMono_of_deriv hz1 hd1 hV1 ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1
  rw [hp1] at hX1c hX1e hX1d
  rw [hp2, ← hb] at hX2c hX2d
  rw [hp2] at hX2e
  rw [← hb] at hX20
  have := le_of_deriv (f := fun v => X2 v - X1 v) (f' := fun v => X2' v - X1' v) hlt.le
    (hX2c.sub hX1c) (fun v hv => (hX2d v hv).1.sub (hX1d v hv).1) (fun v hv => by
      obtain ⟨s1, hs1, e1, e1'⟩ := (hX1d v hv).2
      obtain ⟨s2, hs2, e2, e2'⟩ := (hX2d v hv).2
      rw [e1', e2']
      linarith [hcmp s1 hs1 s2 hs2 (e1.trans e2.symm)])
  simp only [hX10, hX20, hX1e, hX2e] at this
  linarith

end

/-! ### Nested arcs -/

private theorem Arc.mono {φ : ℝ → ℝ} {b t m : ℝ} {z : ℝ → ℝ} (h : Arc φ b t z) (hm : m ∈ Ioo b t)
    (hu : ∀ s ∈ Ioo b m, 0 < φ (z s) - s) : StrictMonoOn z (Icc b m) :=
  strictMono_of_deriv (h.cont.mono (Icc_subset_Icc_right hm.2.le))
    (fun s hs => h.der s ⟨hs.1, hs.2.trans hm.2⟩) hu

private theorem Arc.anti {φ : ℝ → ℝ} {b t m : ℝ} {z : ℝ → ℝ} (h : Arc φ b t z) (hm : m ∈ Ioo b t)
    (hu : ∀ s ∈ Ioo m t, φ (z s) - s < 0) : StrictAntiOn z (Icc m t) := by
  have := strictMono_of_deriv (f := fun s => - z s) (f' := fun s => -(φ (z s) - s))
    (h.cont.mono (Icc_subset_Icc_left hm.1.le)).neg
    (fun s hs => (h.der s ⟨hm.1.trans hs.1, hs.2⟩).neg) (fun s hs => by linarith [hu s hs])
  intro x hx y hy hxy
  have := this hx hy hxy
  linarith

private theorem Arc.levels {φ : ℝ → ℝ} {b t m c : ℝ} {z : ℝ → ℝ} (h : Arc φ b t z)
    (hm : m ∈ Ioo b t)
    (hc0 : 0 < c) (hc : c < z m) :
    (∃ p ∈ Ioo b m, z p = c) ∧ ∃ q ∈ Ioo m t, z q = c := by
  constructor
  · have := intermediate_value_Ioo hm.1.le (h.cont.mono (Icc_subset_Icc_right hm.2.le))
    rw [h.zb] at this
    exact this ⟨hc0, hc⟩
  · have := intermediate_value_Ioo' hm.2.le (h.cont.mono (Icc_subset_Icc_left hm.1.le))
    rw [h.zt] at this
    exact this ⟨hc0, hc⟩

private theorem weight_div {e w1 w2 V1 V2 : ℝ} (he : e < 0) (hw2 : 0 < w2) (hw : w2 ≤ w1)
    (hV1 : 0 < V1)
    (hV : V1 ≤ V2) : w1 * e / V1 ≤ w2 * e / V2 := by
  have hV2 : 0 < V2 := hV1.trans_le hV
  rw [div_le_div_iff₀ hV1 hV2]
  have : w2 * V1 ≤ w1 * V2 := mul_le_mul hw hV hV1.le (hw2.trans_le hw).le
  nlinarith

/-- The weighted energy balance of the outer of two nested arcs, nonnegative weights rate. -/
private theorem nested_pos_of_nonneg {φ e : ℝ → ℝ} {κ b1 t1 b2 t2 M z0 : ℝ} {z1 z2 : ℝ → ℝ}
    (hκ : 0 ≤ κ)
    (A1 : Arc φ b1 t1 z1) (A2 : Arc φ b2 t2 z2) (hb : b2 < b1) (ht : t1 < t2)
    (hlt : ∀ s ∈ Icc b1 t1, z1 s < z2 s) (hz0 : 0 < z0) (hM : ∀ s ∈ Icc b2 t2, z2 s ≤ M)
    (he1 : ContinuousOn (fun s => e (z1 s)) (Icc b1 t1))
    (he2 : ContinuousOn (fun s => e (z2 s)) (Icc b2 t2))
    (hneg : ∀ z, 0 < z → z < z0 → z ≤ M → e z < 0) (hzero : z0 ≤ M → e z0 = 0)
    (hmono : ∀ z z', z0 ≤ z → z ≤ z' → z' ≤ M → e z ≤ e z')
    (hpos : ∀ z, z0 < z → z ≤ M → 0 < e z)
    (hU : 0 ≤ ∫ s in b1..t1, Real.exp (-κ * s) * e (z1 s)) :
    0 < ∫ s in b2..t2, Real.exp (-κ * s) * e (z2 s) := by
  obtain ⟨m1, hm1, up1, dn1⟩ := A1.peak
  obtain ⟨m2, hm2, up2, dn2⟩ := A2.peak
  have mono1 := A1.mono hm1 up1
  have mono2 := A2.mono hm2 up2
  have anti1 := A1.anti hm1 dn1
  have anti2 := A2.anti hm2 dn2
  have sub12 : Icc b1 t1 ⊆ Icc b2 t2 := Icc_subset_Icc hb.le ht.le
  have hM1 : ∀ s ∈ Icc b1 t1, z1 s ≤ M := fun s hs => (hlt s hs).le.trans (hM s (sub12 hs))
  have hw : ∀ p, Continuous fun s => Real.exp (-κ * (s - p)) := fun p => by fun_prop
  have hmax1 : ∀ s ∈ Icc b1 t1, z1 s ≤ z1 m1 := by
    intro s hs
    rcases le_total s m1 with h | h
    · exact mono1.monotoneOn ⟨hs.1, h⟩ ⟨hm1.1.le, le_rfl⟩ h
    · exact anti1.antitoneOn ⟨le_rfl, hm1.2.le⟩ ⟨h, hs.2⟩ h
  have hz0m1 : z0 < z1 m1 := by
    by_contra hcon
    have hcon' := not_lt.1 hcon
    have hle : ∀ s ∈ Ioo b1 t1, e (z1 s) ≤ 0 := by
      intro s hs
      have h1 := A1.pos s hs
      have h2 := (hmax1 s (Ioo_subset_Icc_self hs)).trans hcon'
      rcases h2.eq_or_lt with h3 | h3
      · have h4 := hM1 s (Ioo_subset_Icc_self hs)
        rw [h3] at h4 ⊢
        exact (hzero h4).le
      · exact (hneg _ h1 h3 (hM1 s (Ioo_subset_Icc_self hs))).le
    have hc1 : ContinuousOn (fun s => -(Real.exp (-κ * s) * e (z1 s))) (Icc b1 t1) :=
      ((by fun_prop : Continuous fun s => Real.exp (-κ * s)).continuousOn.mul he1).neg
    have hlt' : 0 < ∫ s in b1..t1, -(Real.exp (-κ * s) * e (z1 s)) := by
      have hh : (b1 + m1) / 2 ∈ Ioo b1 m1 := ⟨by linarith [hm1.1], by linarith [hm1.1]⟩
      have hh' : (b1 + m1) / 2 ∈ Ioo b1 t1 := ⟨hh.1, hh.2.trans hm1.2⟩
      have hs1 : z1 ((b1 + m1) / 2) < z0 :=
        (mono1 (Ioo_subset_Icc_self hh) ⟨hm1.1.le, le_rfl⟩ hh.2).trans_le hcon'
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := m1)
        (ContinuousOn.intervalIntegrable_of_Icc hm1.1.le
          (hc1.mono (Icc_subset_Icc_right hm1.2.le)))
        (ContinuousOn.intervalIntegrable_of_Icc hm1.2.le
          (hc1.mono (Icc_subset_Icc_left hm1.1.le)))]
      refine add_pos_of_pos_of_nonneg ?_ ?_
      · refine intervalIntegral.intervalIntegral_pos_of_pos_on
          (ContinuousOn.intervalIntegrable_of_Icc hm1.1.le
          (hc1.mono (Icc_subset_Icc_right hm1.2.le))) (fun s hs => ?_) hm1.1
        have hs' : s ∈ Ioo b1 t1 := ⟨hs.1, hs.2.trans hm1.2⟩
        have h5 := hneg _ (A1.pos s hs')
          ((mono1 (Ioo_subset_Icc_self hs) ⟨hm1.1.le, le_rfl⟩ hs.2).trans_le hcon')
          (hM1 s (Ioo_subset_Icc_self hs'))
        have := mul_pos (Real.exp_pos (-κ * s)) (neg_pos.2 h5)
        linarith
      · refine intervalIntegral.integral_nonneg_of_ae_restrict hm1.2.le ?_
        rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
        refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall ?_)
        intro s hs
        have h5 := hle s ⟨hm1.1.trans hs.1, hs.2⟩
        have := mul_nonneg (Real.exp_pos (-κ * s)).le (neg_nonneg.2 h5)
        simp only [Pi.zero_apply]
        linarith
    rw [intervalIntegral.integral_neg] at hlt'
    linarith
  have hz0m2 : z0 < z2 m2 := by
    have h1 := hlt m1 ⟨hm1.1.le, hm1.2.le⟩
    have h2 : z2 m1 ≤ z2 m2 := by
      rcases le_total m1 m2 with h | h
      · exact mono2.monotoneOn ⟨by linarith [hm1.1], h⟩ ⟨hm2.1.le, le_rfl⟩ h
      · exact anti2.antitoneOn ⟨le_rfl, hm2.2.le⟩ ⟨h, by linarith [hm1.2]⟩ h
    linarith
  obtain ⟨⟨p1, hp1, zp1⟩, q1, hq1, zq1⟩ := A1.levels hm1 hz0 hz0m1
  obtain ⟨⟨p2, hp2, zp2⟩, q2, hq2, zq2⟩ := A2.levels hm2 hz0 hz0m2
  have hz0M : z0 ≤ M := hz0m2.le.trans (hM m2 ⟨hm2.1.le, hm2.2.le⟩)
  have hp : p2 < p1 := by
    by_contra hn
    have hn := not_lt.1 hn
    have h1 := mono2.monotoneOn (a := p1) (b := p2)
      ⟨by linarith [hp1.1], by linarith [hp2.2]⟩ ⟨hp2.1.le, hp2.2.le⟩ hn
    have h2 := hlt p1 ⟨hp1.1.le, by linarith [hp1.2, hm1.2]⟩
    linarith
  have hq : q1 < q2 := by
    by_contra hn
    have hn := not_lt.1 hn
    have h1 := anti2.antitoneOn (a := q2) (b := q1)
      ⟨hq2.1.le, hq2.2.le⟩ ⟨by linarith [hq2.1], by linarith [hq1.2]⟩ hn
    have h2 := hlt q1 ⟨by linarith [hq1.1, hm1.1], hq1.2.le⟩
    linarith
  set d := p1 - p2 with hd
  have hd0 : 0 < d := by linarith
  have hp2' : p1 - d = p2 := by rw [hd]; ring
  -- forward comparison above the level
  have fwd : ∀ s ∈ Icc p1 q1, z1 s ≤ z2 (s - d) := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := z1) (f' := fun s => φ (z1 s) - s)
      (B := fun s => z2 (s - d)) (B' := fun s => φ (z2 (s - d)) - (s - d)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact A1.cont.mono (Icc_subset_Icc hp1.1.le hq1.2.le)
    · intro s hs
      exact (A1.der s ⟨by linarith [hs.1, hp1.1], by linarith [hs.2, hq1.2]⟩).hasDerivWithinAt
    · rw [hp2', zp1, zp2]
    · refine A2.cont.comp (by fun_prop) fun s hs => ⟨?_, ?_⟩
      · linarith [hs.1, hp2.1]
      · linarith [hs.2, hq2.2]
    · intro s hs
      have := (A2.der (s - d) ⟨by linarith [hs.1, hp2.1], by linarith [hs.2, hq2.2]⟩).comp s
        ((hasDerivAt_id s).sub_const d)
      simp only [mul_one] at this
      exact this.hasDerivWithinAt
    · intro s _ hs
      rw [hs]; linarith
  have back : ∀ s ∈ Ioo b1 p1, b2 < s - d → z2 (s - d) ≤ z1 s := by
    intro s hs hsd
    have := image_le_of_deriv_right_lt_deriv_boundary' (a := -p1) (b := -s)
      (f := fun u => z2 (-u - d)) (f' := fun u => -(φ (z2 (-u - d)) - (-u - d)))
      (B := fun u => z1 (-u)) (B' := fun u => -(φ (z1 (-u)) - (-u))) ?_ ?_ ?_ ?_ ?_ ?_
      (x := -s) ⟨by linarith [hs.2], le_rfl⟩
    · simpa using this
    · refine A2.cont.comp (by fun_prop) fun u hu => ⟨?_, ?_⟩
      · linarith [hu.2]
      · linarith [hu.1, hp2.2, hm2.2]
    · intro u hu
      have := (A2.der (-u - d) ⟨by linarith [hu.2], by linarith [hu.1, hp2.2, hm2.2]⟩).comp u
        ((hasDerivAt_neg u).sub_const d)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring
    · simp only [neg_neg, hp2', zp1, zp2, le_refl]
    · refine A1.cont.comp (by fun_prop) fun u hu => ⟨?_, ?_⟩
      · linarith [hu.2, hs.1]
      · linarith [hu.1, hp1.2, hm1.2]
    · intro u hu
      have := (A1.der (-u) ⟨by linarith [hu.2, hs.1], by linarith [hu.1, hp1.2, hm1.2]⟩).comp u
        (hasDerivAt_neg u)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring
    · intro u _ hu
      rw [hu]; linarith
  -- weighted integrands
  set F1 : ℝ → ℝ := fun s => Real.exp (-κ * (s - p1)) * e (z1 s) with hF1
  set F2 : ℝ → ℝ := fun s => Real.exp (-κ * (s - p2)) * e (z2 s) with hF2
  have cF1 : ContinuousOn F1 (Icc b1 t1) := (hw p1).continuousOn.mul he1
  have cF2 : ContinuousOn F2 (Icc b2 t2) := (hw p2).continuousOn.mul he2
  have int1 : ∀ a b, a ≤ b → b1 ≤ a → b ≤ t1 → IntervalIntegrable F1 MeasureTheory.volume a b :=
    fun a b hab h1 h2 => ContinuousOn.intervalIntegrable_of_Icc hab
      (cF1.mono (Icc_subset_Icc h1 h2))
  have int2 : ∀ a b, a ≤ b → b2 ≤ a → b ≤ t2 → IntervalIntegrable F2 MeasureTheory.volume a b :=
    fun a b hab h1 h2 => ContinuousOn.intervalIntegrable_of_Icc hab
      (cF2.mono (Icc_subset_Icc h1 h2))
  have ph1 : ∫ s in b1..p1, F1 s ≤ ∫ s in b2..p2, F2 s := by
    refine branch_compare (z1 := z1) (z2 := z2) (V1 := fun s => φ (z1 s) - s)
      (V2 := fun s => φ (z2 s) - s) (c := z0) hp1.1 hp2.1
      (A1.cont.mono (Icc_subset_Icc_right (by linarith [hp1.2, hm1.2])))
      (A2.cont.mono (Icc_subset_Icc_right (by linarith [hp2.2, hm2.2])))
      (cF1.mono (Icc_subset_Icc_right (by linarith [hp1.2, hm1.2])))
      (cF2.mono (Icc_subset_Icc_right (by linarith [hp2.2, hm2.2])))
      (fun s hs => A1.der s ⟨hs.1, by linarith [hs.2, hp1.2, hm1.2]⟩)
      (fun s hs => A2.der s ⟨hs.1, by linarith [hs.2, hp2.2, hm2.2]⟩)
      (fun s hs => up1 s ⟨hs.1, hs.2.trans hp1.2⟩) (fun s hs => up2 s ⟨hs.1, hs.2.trans hp2.2⟩)
      (by rw [A1.zb, A2.zb]) zp1 zp2 ?_
    intro s1 hs1 s2 hs2 heq
    have hs1' : s1 ∈ Icc b1 t1 := ⟨hs1.1.le, by linarith [hs1.2, hp1.2, hm1.2]⟩
    have h1 : 0 < z1 s1 := A1.pos s1 ⟨hs1.1, by linarith [hs1.2, hp1.2, hm1.2]⟩
    have h2 : z1 s1 < z0 := zp1 ▸ mono1 ⟨hs1.1.le, by linarith [hs1.2, hp1.2]⟩
      ⟨hp1.1.le, hp1.2.le⟩ hs1.2
    have h3 : s2 < s1 := by
      by_contra hn
      have := mono2.monotoneOn (a := s1) (b := s2)
        ⟨by linarith [hs1.1], by linarith [hs2.2, hp2.2]⟩ ⟨hs2.1.le, by linarith [hs2.2, hp2.2]⟩
        (not_lt.1 hn)
      linarith [hlt s1 hs1']
    have h4 : p2 - s2 ≤ p1 - s1 := by
      by_contra hn
      have h5 : s2 < s1 - d := by rw [hd]; linarith
      have h6 := mono2 (a := s2) (b := s1 - d) ⟨hs2.1.le, by linarith [hs2.2, hp2.2]⟩
        ⟨by linarith [hs2.1], by linarith [hs1.2, hp2.2]⟩ h5
      linarith [back s1 hs1 (by linarith [hs2.1])]
    simp only [hF1, hF2]
    rw [← heq]
    refine weight_div (hneg _ h1 h2 (hM1 s1 hs1')) (Real.exp_pos _) ?_
      (up1 s1 ⟨hs1.1, hs1.2.trans hp1.2⟩) (by linarith)
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have ph3 : ∫ s in q1..t1, F1 s ≤ ∫ s in q2..t2, F2 s := by
    have key := branch_compare (z1 := fun s => z1 (-s)) (z2 := fun s => z2 (-s))
      (V1 := fun s => -(φ (z1 (-s)) - (-s))) (V2 := fun s => -(φ (z2 (-s)) - (-s)))
      (F1 := fun s => F1 (-s)) (F2 := fun s => F2 (-s)) (c := z0)
      (neg_lt_neg hq1.2) (neg_lt_neg hq2.2)
      (A1.cont.comp (by fun_prop) fun s hs =>
        ⟨by linarith [hs.2, hq1.1, hm1.1], by linarith [hs.1]⟩)
      (A2.cont.comp (by fun_prop) fun s hs =>
        ⟨by linarith [hs.2, hq2.1, hm2.1], by linarith [hs.1]⟩)
      (cF1.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2, hq1.1, hm1.1], by linarith [hs.1]⟩)
      (cF2.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2, hq2.1, hm2.1], by linarith [hs.1]⟩)
      (fun s hs => ((A1.der (-s) ⟨by linarith [hs.2, hq1.1, hm1.1], by linarith [hs.1]⟩).comp s
        (hasDerivAt_neg s)).congr_deriv (by ring))
      (fun s hs => ((A2.der (-s) ⟨by linarith [hs.2, hq2.1, hm2.1], by linarith [hs.1]⟩).comp s
        (hasDerivAt_neg s)).congr_deriv (by ring))
      (fun s hs => by
        have := dn1 (-s) ⟨by linarith [hs.2, hq1.1], by linarith [hs.1]⟩; linarith)
      (fun s hs => by
        have := dn2 (-s) ⟨by linarith [hs.2, hq2.1], by linarith [hs.1]⟩; linarith)
      (by simp only [neg_neg, A1.zt, A2.zt]) (by simpa using zq1) (by simpa using zq2) ?_
    · rw [intervalIntegral.integral_comp_neg, intervalIntegral.integral_comp_neg] at key
      simpa using key
    · intro s1 hs1 s2 hs2 heq
      have hs1' : -s1 ∈ Icc b1 t1 := ⟨by linarith [hs1.2, hq1.1, hm1.1], by linarith [hs1.1]⟩
      have h1 : 0 < z1 (-s1) := A1.pos _ ⟨by linarith [hs1.2, hq1.1, hm1.1], by linarith [hs1.1]⟩
      have h2 : z1 (-s1) < z0 := zq1 ▸ anti1 ⟨hq1.1.le, hq1.2.le⟩
        ⟨by linarith [hs1.2, hq1.1], by linarith [hs1.1]⟩ (by linarith [hs1.2])
      have h3 : -s1 < -s2 := by
        by_contra hn
        have := anti2.antitoneOn (a := -s2) (b := -s1)
          ⟨by linarith [hs2.2, hq2.1], by linarith [hs2.1]⟩
          ⟨by linarith [hs2.2, hq2.1], by linarith [hs1.1]⟩ (not_lt.1 hn)
        linarith [hlt _ hs1']
      simp only [hF1, hF2]
      rw [← heq]
      refine weight_div (hneg _ h1 h2 (hM1 _ hs1')) (Real.exp_pos _) ?_ ?_ (by linarith)
      · refine Real.exp_le_exp.2 ?_
        nlinarith
      · have := dn1 (-s1) ⟨by linarith [hs1.2, hq1.1], by linarith [hs1.1]⟩
        linarith
  have hp1q1 : p1 < q1 := hp1.2.trans hq1.1
  have hp2q : p2 < q1 - d := by linarith
  have hqd : q1 - d < q2 := by linarith
  have above1 : ∀ s ∈ Icc p1 q1, z0 ≤ z1 s := by
    intro s hs
    rcases le_total s m1 with h | h
    · rw [← zp1]
      exact mono1.monotoneOn ⟨hp1.1.le, hp1.2.le⟩ ⟨by linarith [hs.1, hp1.1], h⟩ hs.1
    · rw [← zq1]
      exact anti1.antitoneOn ⟨h, by linarith [hs.2, hq1.2]⟩ ⟨hq1.1.le, hq1.2.le⟩ hs.2
  have ph2 : ∫ s in p1..q1, F1 s ≤ ∫ s in p2..(q1 - d), F2 s := by
    have e1 : ∫ s in p2..(q1 - d), F2 s = ∫ s in p1..q1, F2 (s - d) := by
      rw [intervalIntegral.integral_comp_sub_right (fun s => F2 s) d, hp2']
    rw [e1]
    refine intervalIntegral.integral_mono_on hp1q1.le (int1 _ _ hp1q1.le hp1.1.le hq1.2.le) ?_ ?_
    · refine ContinuousOn.intervalIntegrable_of_Icc hp1q1.le
        (cF2.comp (by fun_prop) fun s hs => ⟨?_, ?_⟩)
      · linarith [hs.1, hp2.1]
      · linarith [hs.2, hq2.2]
    · intro s hs
      simp only [hF1, hF2]
      have h1 := hmono _ _ (above1 s hs) (fwd s hs)
        (hM (s - d) ⟨by linarith [hs.1, hp2.1], by linarith [hs.2, hq2.2]⟩)
      rw [show s - d - p2 = s - p1 by rw [hd]; ring]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have ph2' : 0 < ∫ s in (q1 - d)..q2, F2 s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (int2 _ _ hqd.le (by linarith [hp2.1]) hq2.2.le) (fun s hs => ?_) hqd
    refine mul_pos (Real.exp_pos _) (hpos _ ?_ (hM s ⟨by linarith [hs.1, hp2.1],
      by linarith [hs.2, hq2.2]⟩))
    rcases le_total s m2 with h | h
    · rw [← zp2]
      exact mono2 ⟨hp2.1.le, hp2.2.le⟩ ⟨by linarith [hs.1, hp2.1], h⟩ (by linarith [hs.1])
    · rw [← zq2]
      exact anti2 ⟨h, by linarith [hs.2, hq2.2]⟩ ⟨hq2.1.le, hq2.2.le⟩ hs.2
  have tot1 : ∫ s in b1..t1, F1 s =
      (∫ s in b1..p1, F1 s) + (∫ s in p1..q1, F1 s) + ∫ s in q1..t1, F1 s := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (int1 _ _ hp1.1.le le_rfl (by linarith [hq1.2])) (int1 _ _ hp1q1.le hp1.1.le hq1.2.le),
      intervalIntegral.integral_add_adjacent_intervals
      (int1 _ _ (by linarith [hp1.1]) le_rfl hq1.2.le)
      (int1 _ _ hq1.2.le (by linarith [hp1.1]) le_rfl)]
  have tot2 : ∫ s in b2..t2, F2 s = (∫ s in b2..p2, F2 s) + (∫ s in p2..(q1 - d), F2 s) +
      (∫ s in (q1 - d)..q2, F2 s) + ∫ s in q2..t2, F2 s := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (int2 _ _ hp2.1.le le_rfl (by linarith [hq2.2])) (int2 _ _ hp2q.le hp2.1.le
        (by linarith [hq2.2])),
      intervalIntegral.integral_add_adjacent_intervals
      (int2 _ _ (by linarith [hp2.1]) le_rfl (by linarith [hq2.2]))
        (int2 _ _ hqd.le (by linarith [hp2.1]) hq2.2.le),
      intervalIntegral.integral_add_adjacent_intervals
      (int2 _ _ (by linarith [hp2.1]) le_rfl hq2.2.le)
        (int2 _ _ hq2.2.le (by linarith [hp2.1]) le_rfl)]
  have scale : ∀ (p b t : ℝ) (z : ℝ → ℝ), ∫ s in b..t, Real.exp (-κ * (s - p)) * e (z s) =
      Real.exp (κ * p) * ∫ s in b..t, Real.exp (-κ * s) * e (z s) := by
    intro p b t z
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have s1 := scale p1 b1 t1 z1
  have s2 := scale p2 b2 t2 z2
  have n1 : 0 ≤ ∫ s in b1..t1, F1 s := by
    rw [hF1, s1]; exact mul_nonneg (Real.exp_pos _).le hU
  have n2 : 0 < ∫ s in b2..t2, F2 s := by linarith
  rw [hF2, s2] at n2
  exact (pos_iff_pos_of_mul_pos n2).1 (Real.exp_pos _)

private theorem Arc.reflect {φ : ℝ → ℝ} {b t : ℝ} {z : ℝ → ℝ} (h : Arc φ b t z) :
    Arc (fun v => -φ v) (-t) (-b) (fun s => z (-s)) where
  lt := neg_lt_neg h.lt
  cont := h.cont.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  contφ := (h.contφ.comp (by fun_prop : ContinuousOn (fun s : ℝ => -s) (Icc (-t) (-b)))
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg
  zb := by simp [h.zt]
  zt := by simp [h.zb]
  pos := fun s hs => h.pos _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  der := fun s hs => ((h.der (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
    (hasDerivAt_neg s)).congr_deriv (by ring)
  dif := fun s hs => by
    obtain ⟨d, hd⟩ := h.dif (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨-d, ((hd.comp s (hasDerivAt_neg s)).neg).congr_deriv (by ring)⟩

/-- The weighted energy balance of the outer of two nested arcs. -/
private theorem nested_pos {φ e : ℝ → ℝ} {κ b1 t1 b2 t2 M z0 : ℝ} {z1 z2 : ℝ → ℝ}
    (A1 : Arc φ b1 t1 z1) (A2 : Arc φ b2 t2 z2) (hb : b2 < b1) (ht : t1 < t2)
    (hlt : ∀ s ∈ Icc b1 t1, z1 s < z2 s) (hz0 : 0 < z0) (hM : ∀ s ∈ Icc b2 t2, z2 s ≤ M)
    (he1 : ContinuousOn (fun s => e (z1 s)) (Icc b1 t1))
    (he2 : ContinuousOn (fun s => e (z2 s)) (Icc b2 t2))
    (hneg : ∀ z, 0 < z → z < z0 → z ≤ M → e z < 0) (hzero : z0 ≤ M → e z0 = 0)
    (hmono : ∀ z z', z0 ≤ z → z ≤ z' → z' ≤ M → e z ≤ e z')
    (hpos : ∀ z, z0 < z → z ≤ M → 0 < e z)
    (hU : 0 ≤ ∫ s in b1..t1, Real.exp (-κ * s) * e (z1 s)) :
    0 < ∫ s in b2..t2, Real.exp (-κ * s) * e (z2 s) := by
  rcases le_total 0 κ with hκ | hκ
  · exact nested_pos_of_nonneg hκ A1 A2 hb ht hlt hz0 hM he1 he2 hneg hzero hmono hpos hU
  · have conv : ∀ (b t : ℝ) (z : ℝ → ℝ), ∫ s in (-t)..(-b), Real.exp (-(-κ) * s) * e (z (-s)) =
        ∫ s in b..t, Real.exp (-κ * s) * e (z s) := by
      intro b t z
      have := intervalIntegral.integral_comp_neg (a := -t) (b := -b)
        (fun s => Real.exp (-κ * s) * e (z s))
      rw [neg_neg, neg_neg] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp
    rw [← conv]
    refine nested_pos_of_nonneg (neg_nonneg.2 hκ) A1.reflect A2.reflect (neg_lt_neg ht)
      (neg_lt_neg hb) (fun s hs => hlt _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) hz0
      (fun s hs => hM _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (he1.comp (by fun_prop : ContinuousOn (fun s : ℝ => -s) (Icc (-t1) (-b1)))
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (he2.comp (by fun_prop : ContinuousOn (fun s : ℝ => -s) (Icc (-t2) (-b2)))
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      hneg hzero hmono hpos ?_
    rw [conv]
    exact hU

/-! ### Right and left half-arcs -/

/-- The characteristic on the right side as a function of the Liénard coordinate. -/
private noncomputable def phR (γ r z : ℝ) : ℝ := Ph γ r (Function.invFunOn (G γ) (Ici 1) z)

/-- The characteristic on the left side as a function of the Liénard coordinate. -/
private noncomputable def phL (γ r z : ℝ) : ℝ := Ph γ r (Function.invFunOn (G γ) (Ioc 0 1) z)

private theorem phR_G {γ r y : ℝ} (hy : 1 ≤ y) : phR γ r (G γ y) = Ph γ r y := by
  have : InjOn (G γ) (Ici 1) :=
    StrictMonoOn.injOn fun a ha b _ hab => G_lt_right (γ := γ) ha hab
  rw [phR, this.leftInvOn_invFunOn hy]

private theorem phL_G {γ r y : ℝ} (h0 : 0 < y) (hy : y ≤ 1) : phL γ r (G γ y) = Ph γ r y := by
  have : InjOn (G γ) (Ioc 0 1) :=
    StrictAntiOn.injOn fun a ha b hb hab => G_lt_left (γ := γ) ha.1 hb.2 hab
  rw [phL, this.leftInvOn_invFunOn ⟨h0, hy⟩]

/-- Right half-arcs. -/
private def RA (γ r b a : ℝ) (z : ℝ → ℝ) : Prop :=
  Arc (phR γ r) b a z ∧ ∀ s ∈ Icc b a, ∃ y, 1 ≤ y ∧ z s = G γ y

/-- Left half-arcs, not necessarily closing up. -/
private def LH (γ r b a : ℝ) (z : ℝ → ℝ) : Prop :=
  Half (phL γ r) b a z ∧ ∀ s ∈ Icc b a, ∃ y, 0 < y ∧ y ≤ 1 ∧ z s = G γ y

/-- Left half-arcs. -/
private def LA (γ r b a : ℝ) (z : ℝ → ℝ) : Prop := LH γ r b a z ∧ z a = 0

private theorem LA.arc {γ r b a : ℝ} {z : ℝ → ℝ} (h : LA γ r b a z) : Arc (phL γ r) b a z :=
  ⟨h.1.1, h.2⟩

private theorem G_nonneg_right {γ y : ℝ} (h : 1 ≤ y) : 0 ≤ G γ y := by
  rcases h.eq_or_lt with h | h
  · rw [← h, G_one]
  · exact (G_pos_right h).le

private theorem G_nonneg_left {γ y : ℝ} (h0 : 0 < y) (h : y ≤ 1) : 0 ≤ G γ y := by
  rcases h.eq_or_lt with h | h
  · rw [h, G_one]
  · exact (G_pos_left h0 h).le

/-- An arc on the right stays below a level attained by the Liénard coordinate. -/
private theorem RA.bound {γ r b a : ℝ} {z : ℝ → ℝ} (h : RA γ r b a z) :
    ∃ Y, 1 ≤ Y ∧ ∀ s ∈ Icc b a, ∃ y, 1 ≤ y ∧ y ≤ Y ∧ z s = G γ y := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h.1.lt.le) h.1.cont
  obtain ⟨Y, hY, hYm⟩ := h.2 m hm
  refine ⟨Y, hY, fun s hs => ?_⟩
  obtain ⟨y, hy, hys⟩ := h.2 s hs
  refine ⟨y, hy, ?_, hys⟩
  by_contra hn
  have h1 := G_lt_right (γ := γ) hY (not_le.1 hn)
  have h2 : z s ≤ z m := hmax hs
  linarith

private theorem LH.bound {γ r b a : ℝ} {z : ℝ → ℝ} (h : LH γ r b a z) :
    ∃ Y, 0 < Y ∧ Y ≤ 1 ∧ ∀ s ∈ Icc b a, ∃ y, Y ≤ y ∧ y ≤ 1 ∧ z s = G γ y := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h.1.lt.le) h.1.cont
  obtain ⟨Y, hY0, hY, hYm⟩ := h.2 m hm
  refine ⟨Y, hY0, hY, fun s hs => ?_⟩
  obtain ⟨y, hy0, hy, hys⟩ := h.2 s hs
  refine ⟨y, ?_, hy, hys⟩
  by_contra hn
  have h1 := G_lt_left (γ := γ) hy0 hY (not_le.1 hn)
  have h2 : z s ≤ z m := hmax hs
  linarith

/-- Nesting of right arcs, monotone in the parameter. -/
private theorem RA.nest {γ r1 r2 b1 a1 b2 a2 : ℝ} {z1 z2 : ℝ → ℝ} (hγ : 1 < γ) (hr : 0 < r1)
    (hb : 1 ≤ r1 ^ 2 * (γ - 1)) (hr12 : r1 ≤ r2) (h1 : RA γ r1 b1 a1 z1) (h2 : RA γ r2 b2 a2 z2)
    (ha : a1 < a2) (hba : b2 < a1) : b2 < b1 ∧ ∀ s ∈ Icc b1 a1, z1 s < z2 s := by
  obtain ⟨Y, hY1, hY⟩ := h2.bound
  set q := max b1 b2 with hq
  have hqa : q < a1 := max_lt h1.1.lt hba
  have key := barrier (D := fun u => z2 (-u) - z1 (-u))
    (D' := fun u => -(phR γ r2 (z2 (-u)) - (-u)) - -(phR γ r1 (z1 (-u)) - (-u)))
    (p := -a1) (q := -q) (C := γ * Y ^ (γ - 1) / r1) ?_ ?_ ?_ ?_
  · have key' : ∀ s ∈ Icc q a1, z1 s < z2 s := by
      intro s hs
      have := key (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simp only [neg_neg] at this
      linarith
    have hlt : b2 < b1 := by
      by_contra hn
      have hq2 : q = b2 := max_eq_right (not_lt.1 hn)
      have := key' b2 ⟨hq2.le, hba.le⟩
      rw [h2.1.zb] at this
      obtain ⟨y, hy, hyz⟩ := h1.2 b2 ⟨not_lt.1 hn, hba.le⟩
      linarith [G_nonneg_right (γ := γ) hy]
    refine ⟨hlt, fun s hs => key' s ⟨?_, hs.2⟩⟩
    rw [hq, max_eq_left hlt.le]; exact hs.1
  · refine (h2.1.cont.comp (by fun_prop) fun u hu => ⟨?_, ?_⟩).sub
      (h1.1.cont.comp (by fun_prop) fun u hu => ⟨?_, ?_⟩)
    · linarith [hu.2, le_max_right b1 b2]
    · linarith [hu.1]
    · linarith [hu.2, le_max_left b1 b2]
    · linarith [hu.1]
  · intro u hu
    exact (((h2.1.der (-u) ⟨by linarith [hu.2, le_max_right b1 b2], by linarith [hu.1]⟩).comp u
      (hasDerivAt_neg u)).congr_deriv (by ring)).sub
      (((h1.1.der (-u) ⟨by linarith [hu.2, le_max_left b1 b2], by linarith [hu.1]⟩).comp u
      (hasDerivAt_neg u)).congr_deriv (by ring))
  · simp only [neg_neg, h1.1.zt]
    linarith [h2.1.pos a1 ⟨hba, ha⟩]
  · intro u hu hD
    obtain ⟨y1, hy1, e1⟩ := h1.2 (-u) ⟨by linarith [hu.2, le_max_left b1 b2], by linarith [hu.1]⟩
    obtain ⟨y2, hy2, hy2Y, e2⟩ := hY (-u)
      ⟨by linarith [hu.2, le_max_right b1 b2], by linarith [hu.1]⟩
    simp only [e1, e2, phR_G hy1, phR_G hy2] at hD ⊢
    have hle : y1 ≤ y2 := by
      by_contra hn
      linarith [G_lt_right (γ := γ) hy2 (not_le.1 hn)]
    have h3 := Ph_right hγ hr hb hy1 hle hy2Y
    have h4 := Ph_anti_param hγ hr hr12 hy2
    linarith

/-- Nesting of left half-arcs with exponential growth of the gap. -/
private theorem LH.nest {γ r1 r2 b1 t1 b2 t2 t : ℝ} {z1 z2 : ℝ → ℝ} (hγ : 1 < γ) (hr : 0 < r1)
    (hb : 1 ≤ r1 ^ 2 * (γ - 1)) (hr12 : r1 ≤ r2) (h1 : LH γ r1 b1 t1 z1) (h2 : LH γ r2 b2 t2 z2)
    (ht1 : t ≤ t1) (ht2 : t ≤ t2) (hb12 : b2 ≤ b1) {s0 : ℝ} (hs0 : b1 ≤ s0)
    (h0 : z1 s0 < z2 s0) : ∀ s ∈ Icc s0 t, z1 s < z2 s ∧
      (z2 s0 - z1 s0) * Real.exp (r2 * (γ - 1) * (s - s0)) ≤ z2 s - z1 s := by
  set k := r2 * (γ - 1) with hk
  have hk0 : 0 < k := mul_pos (by linarith) (by linarith)
  have hb2 : 1 ≤ r2 ^ 2 * (γ - 1) := by
    have : r1 ^ 2 ≤ r2 ^ 2 := by nlinarith
    nlinarith
  have low : ∀ s ∈ Ioo s0 t, z1 s < z2 s →
      k * (z2 s - z1 s) ≤ (phL γ r2 (z2 s) - s) - (phL γ r1 (z1 s) - s) := by
    intro s hs hD
    obtain ⟨y1, hy10, hy1, e1⟩ := h1.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨y2, hy20, hy2, e2⟩ := h2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [e1, e2] at hD ⊢
    rw [phL_G hy10 hy1, phL_G hy20 hy2]
    have hle : y2 ≤ y1 := by
      by_contra hn
      linarith [G_lt_left (γ := γ) hy10 hy2 (not_le.1 hn)]
    have h3 := Ph_left hγ (hr.trans_le hr12) hb2 hy20 hle hy1
    have h4 := Ph_mono_param hγ hr hr12 hy10 hy1
    linarith
  have hc : ContinuousOn (fun s => z2 s - z1 s) (Icc s0 t) :=
    (h2.1.cont.mono (Icc_subset_Icc (by linarith) ht2)).sub
      (h1.1.cont.mono (Icc_subset_Icc hs0 ht1))
  have hd : ∀ s ∈ Ioo s0 t, HasDerivAt (fun s => z2 s - z1 s)
      ((phL γ r2 (z2 s) - s) - (phL γ r1 (z1 s) - s)) s := fun s hs =>
    (h2.1.der s ⟨by linarith [hs.1], by linarith [hs.2]⟩).sub
      (h1.1.der s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have key := barrier (C := 0) hc hd (by simpa using h0) (fun s hs hD => by
    have := low s hs (by linarith)
    have := mul_pos hk0 hD
    linarith)
  intro s hs
  refine ⟨by linarith [key s hs], ?_⟩
  have := le_of_deriv (f := fun u => Real.exp (-k * (u - s0)) * (z2 u - z1 u))
    (f' := fun u => Real.exp (-k * (u - s0)) * (-k) * (z2 u - z1 u) +
      Real.exp (-k * (u - s0)) * ((phL γ r2 (z2 u) - u) - (phL γ r1 (z1 u) - u))) hs.1
    ((by fun_prop : Continuous fun u => Real.exp (-k * (u - s0))).continuousOn.mul
      (hc.mono (Icc_subset_Icc_right hs.2)))
    (fun u hu => by
      have h5 : HasDerivAt (fun u => Real.exp (-k * (u - s0)))
          (Real.exp (-k * (u - s0)) * (-k)) u := by
        simpa using (((hasDerivAt_id u).sub_const s0).const_mul (-k)).exp
      exact h5.mul (hd u ⟨hu.1, hu.2.trans_le hs.2⟩))
    (fun u hu => by
      have hu' : u ∈ Ioo s0 t := ⟨hu.1, hu.2.trans_le hs.2⟩
      have h6 := low u hu' (by linarith [key u (Ioo_subset_Icc_self hu')])
      have h7 := Real.exp_pos (-k * (u - s0))
      nlinarith)
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at this
  have h8 : Real.exp (-k * (s - s0)) * Real.exp (k * (s - s0)) = 1 := by
    rw [← Real.exp_add]; simp
  have h9 := mul_le_mul_of_nonneg_right this (Real.exp_pos (k * (s - s0))).le
  calc _ ≤ _ := h9
    _ = (z2 s - z1 s) * (Real.exp (-k * (s - s0)) * Real.exp (k * (s - s0))) := by ring
    _ = _ := by rw [h8, mul_one]

/-- Energy balance along an arc against a line. -/
private theorem Arc.balance {φ : ℝ → ℝ} {b t : ℝ} {z : ℝ → ℝ} (h : Arc φ b t z) (κ c : ℝ) :
    ∫ s in b..t, Real.exp (-κ * s) * (φ (z s) - κ * z s - c) =
      -∫ s in b..t, Real.exp (-κ * s) * (c - s) := by
  have hexp : Continuous fun s => Real.exp (-κ * s) := by fun_prop
  have c1 : ContinuousOn (fun s => Real.exp (-κ * s) * (φ (z s) - κ * z s - c)) (Icc b t) :=
    hexp.continuousOn.mul ((h.contφ.sub (h.cont.const_smul κ)).sub continuousOn_const)
  have c2 : ContinuousOn (fun s => Real.exp (-κ * s) * (c - s)) (Icc b t) := by fun_prop
  have i1 := ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h.lt.le c1
  have i2 := ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h.lt.le c2
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.lt.le
    (f := fun s => Real.exp (-κ * s) * z s)
    (f' := fun s => Real.exp (-κ * s) * (φ (z s) - κ * z s - c) + Real.exp (-κ * s) * (c - s))
    (hexp.continuousOn.mul h.cont) (fun s hs => by
      have h5 : HasDerivAt (fun u => Real.exp (-κ * u)) (Real.exp (-κ * s) * (-κ)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-κ)).exp
      exact (h5.mul (h.der s hs)).congr_deriv (by ring)) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2, h.zb, h.zt] at this
  linarith

private theorem line_integral {κ : ℝ} (hκ : κ ≠ 0) (b a c : ℝ) :
    ∫ s in b..a, Real.exp (-κ * s) * (c - s) =
      Real.exp (-κ * a) * ((a - c) / κ + 1 / κ ^ 2) -
        Real.exp (-κ * b) * ((b - c) / κ + 1 / κ ^ 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.exp (-κ * s) * ((s - c) / κ + 1 / κ ^ 2)) (fun s _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h5 : HasDerivAt (fun u => Real.exp (-κ * u)) (Real.exp (-κ * s) * (-κ)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-κ)).exp
  have h6 : HasDerivAt (fun s : ℝ => (s - c) / κ + 1 / κ ^ 2) (1 / κ) s :=
    (((hasDerivAt_id s).sub_const c).div_const κ).add_const _
  refine (h5.mul h6).congr_deriv ?_
  field_simp
  ring

/-- A line whose two return maps match two nested pairs of return times. -/
private theorem exists_line {b1 a1 b2 a2 : ℝ} (hb : b2 < b1) (hba : b1 < a1) (ha : a1 < a2) :
    ∃ κ c : ℝ, (∫ s in b1..a1, Real.exp (-κ * s) * (c - s)) = 0 ∧
      (∫ s in b2..a2, Real.exp (-κ * s) * (c - s)) = 0 := by
  set m : ℝ → ℝ → ℝ → ℝ := fun b a κ => ∫ s in b..a, Real.exp (-κ * s) with hm
  set n : ℝ → ℝ → ℝ → ℝ := fun b a κ => ∫ s in b..a, Real.exp (-κ * s) * s with hn
  have split : ∀ b a κ c, ∫ s in b..a, Real.exp (-κ * s) * (c - s) = c * m b a κ - n b a κ := by
    intro b a κ c
    rw [hm, hn]
    simp only
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have mpos : ∀ κ, 0 < m b1 a1 κ := fun κ =>
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun s _ => Real.exp_pos _) hba
  have mpos2 : ∀ κ, 0 < m b2 a2 κ := fun κ =>
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun s _ => Real.exp_pos _) (by linarith)
  have mc : ∀ b a, Continuous (m b a) := fun b a =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun κ s => Real.exp (-κ * s)) (by unfold Function.uncurry; fun_prop) b a
  have nc : ∀ b a, Continuous (n b a) := fun b a =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun κ s => Real.exp (-κ * s) * s) (by unfold Function.uncurry; fun_prop) b a
  have low : ∀ κ, b1 * m b1 a1 κ ≤ n b1 a1 κ := by
    intro κ
    have : 0 ≤ -(∫ s in b1..a1, Real.exp (-κ * s) * (b1 - s)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hba.le fun s hs => ?_
      have := mul_nonneg (Real.exp_pos (-κ * s)).le (sub_nonneg.2 hs.1)
      linarith
    rw [split] at this; linarith
  have up : ∀ κ, n b1 a1 κ ≤ a1 * m b1 a1 κ := by
    intro κ
    have : 0 ≤ (∫ s in b1..a1, Real.exp (-κ * s) * (a1 - s)) := by
      refine intervalIntegral.integral_nonneg hba.le fun s hs => ?_
      exact mul_nonneg (Real.exp_pos (-κ * s)).le (sub_nonneg.2 hs.2)
    rw [split] at this; linarith
  set K : ℝ → ℝ := fun κ => n b1 a1 κ / m b1 a1 κ * m b2 a2 κ - n b2 a2 κ with hK
  have hKc : Continuous K :=
    (((nc _ _).div (mc _ _) fun κ => (mpos κ).ne').mul (mc _ _)).sub (nc _ _)
  set h := (b1 - b2) / 2 with hh
  have hh0 : 0 < h := by linarith
  set h' := (a2 - a1) / 2 with hh'
  have hh0' : 0 < h' := by linarith
  have K1 : 0 < K h⁻¹ := by
    have e := split b2 a2 h⁻¹ b1
    rw [line_integral (inv_pos.2 hh0).ne'] at e
    simp only [div_inv_eq_mul, inv_pow] at e
    have h1 : 0 < Real.exp (-h⁻¹ * a2) * ((a2 - b1) * h + h ^ 2) :=
      mul_pos (Real.exp_pos _) (by nlinarith)
    have h2 : (b2 - b1) * h + 1 * h ^ 2 = -h ^ 2 := by rw [hh]; ring
    rw [h2, one_mul] at e
    have h3 : 0 < Real.exp (-h⁻¹ * b2) * h ^ 2 := by positivity
    have h4 : b1 ≤ n b1 a1 h⁻¹ / m b1 a1 h⁻¹ := (le_div_iff₀ (mpos _)).2 (low _)
    have h5 := mul_le_mul_of_nonneg_right h4 (mpos2 h⁻¹).le
    simp only [hK]
    linarith
  have K2 : K (-h'⁻¹) < 0 := by
    have e := split b2 a2 (-h'⁻¹) a1
    rw [line_integral (neg_ne_zero.2 (inv_pos.2 hh0').ne')] at e
    have e1 : (a2 - a1) / (-h'⁻¹) + 1 / (-h'⁻¹) ^ 2 = -h' ^ 2 := by
      field_simp; rw [hh']; ring
    have e2 : (b2 - a1) / (-h'⁻¹) + 1 / (-h'⁻¹) ^ 2 = (a1 - b2) * h' + h' ^ 2 := by
      field_simp; ring
    rw [e1, e2] at e
    have h1 : 0 < Real.exp (-(-h'⁻¹) * b2) * ((a1 - b2) * h' + h' ^ 2) :=
      mul_pos (Real.exp_pos _) (by nlinarith)
    have h3 : 0 < Real.exp (-(-h'⁻¹) * a2) * h' ^ 2 := by positivity
    have h4 : n b1 a1 (-h'⁻¹) / m b1 a1 (-h'⁻¹) ≤ a1 := (div_le_iff₀ (mpos _)).2 (up _)
    have h5 := mul_le_mul_of_nonneg_right h4 (mpos2 (-h'⁻¹)).le
    simp only [hK]
    linarith
  have hle : -h'⁻¹ ≤ h⁻¹ := by linarith [inv_pos.2 hh0, inv_pos.2 hh0']
  obtain ⟨κ, -, hκ⟩ := intermediate_value_Icc hle hKc.continuousOn ⟨K2.le, K1.le⟩
  refine ⟨κ, n b1 a1 κ / m b1 a1 κ, ?_, ?_⟩
  · rw [split, div_mul_cancel₀ _ (mpos κ).ne', sub_self]
  · rw [split]; exact hκ

/-! ### The single-crossing property -/

private theorem shape {H D : ℝ → ℝ} {U : ℝ} (hd : ∀ u ∈ Icc 0 U, HasDerivAt H (D u) u)
    (h0 : H 0 ≤ 0)
    (hD0 : D 0 < 0) (hB : ∀ ξ v, 0 < ξ → ξ < v → v ≤ U → 0 ≤ D ξ → 0 < D v) :
    ∃ u0, 0 < u0 ∧ (∀ u, 0 < u → u < u0 → u ≤ U → H u < 0) ∧ (u0 ≤ U → H u0 = 0) ∧
      ∀ u v, u0 ≤ u → u < v → v ≤ U → H u < H v := by
  have F : ∀ y, 0 < y → y ≤ U → 0 ≤ H y → ∀ u v, y ≤ u → u < v → v ≤ U → H u < H v := by
    intro y hy hyU hHy u v hu huv hv
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope H D hy
      (fun u hu => (hd u ⟨hu.1, hu.2.trans hyU⟩).continuousAt.continuousWithinAt)
      (fun u hu => hd u ⟨hu.1.le, hu.2.le.trans hyU⟩)
    have hDξ : 0 ≤ D ξ := by
      rw [e]; exact div_nonneg (by linarith) (by linarith)
    exact lt_of_deriv huv
      (fun w hw => (hd w ⟨by linarith [hw.1], hw.2.trans hv⟩).continuousAt.continuousWithinAt)
      (fun w hw => hd w ⟨by linarith [hw.1], hw.2.le.trans hv⟩)
      (fun w hw => hB ξ w hξ.1 (by linarith [hξ.2, hw.1]) (hw.2.le.trans hv) hDξ)
  by_cases hS : ∃ y, 0 < y ∧ y ≤ U ∧ 0 ≤ H y
  · obtain ⟨y1, hy1, hy1U, hHy1⟩ := hS
    have : ∃ y0, 0 < y0 ∧ y0 ≤ U ∧ H y0 = 0 := by
      have h2 := (hasDerivAt_iff_tendsto_slope.1 (hd 0 ⟨le_rfl, by linarith⟩)).mono_left
        (nhdsWithin_mono 0 (fun u (hu : u ∈ Ioi 0) => (mem_Ioi.1 hu).ne'))
      have h3 : ∀ᶠ u in 𝓝[>] (0 : ℝ), slope H 0 u < 0 := h2.eventually (Iio_mem_nhds hD0)
      have h4 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 y1 := Ioo_mem_nhdsGT hy1
      obtain ⟨u, hu1, hu2⟩ := (h3.and h4).exists
      rw [slope_def_field, sub_zero] at hu1
      have hu3 : H u < 0 := by
        by_contra hn
        linarith [div_nonneg (show 0 ≤ H u - H 0 by linarith) hu2.1.le]
      obtain ⟨y0, hy0, e⟩ := intermediate_value_Icc hu2.2.le
        (fun w hw => (hd w ⟨by linarith [hw.1, hu2.1],
          hw.2.trans hy1U⟩).continuousAt.continuousWithinAt) ⟨hu3.le, hHy1⟩
      exact ⟨y0, by linarith [hy0.1, hu2.1], hy0.2.trans hy1U, e⟩
    obtain ⟨y0, hy0, hy0U, e⟩ := this
    refine ⟨y0, hy0, fun u hu huy huU => ?_, fun _ => e, F y0 hy0 hy0U e.ge⟩
    by_contra hn
    have := F u hu huU (not_lt.1 hn) u y0 le_rfl huy hy0U
    linarith [not_lt.1 hn]
  · push Not at hS
    refine ⟨|U| + 1, by positivity, fun u hu _ huU => hS u hu huU,
      fun h => ?_, fun u v h1 h2 h3 => ?_⟩
    · linarith [le_abs_self U]
    · linarith [le_abs_self U]

private theorem bracket_pos {γ β K ξ v t : ℝ} (hγ : 1 < γ) (hβ : 1 < β) (hv : 0 < v) (hv1 : v ≠ 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hξ : ξ = 1 + t * (v - 1)) (h : 0 ≤ ξ ^ γ - β - K * (ξ - 1)) :
    0 < v ^ γ - β - K * (v - 1) := by
  have hc := (strictConvexOn_rpow hγ).2 (show (1 : ℝ) ∈ Ici 0 by simp) (show v ∈ Ici 0 from hv.le)
    hv1.symm (show 0 < 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_one, Real.one_rpow] at hc
  rw [show 1 - t + t * v = ξ by rw [hξ]; ring] at hc
  have h1 : ξ - 1 = t * (v - 1) := by rw [hξ]; ring
  rw [h1] at h
  have h2 : β - 1 < t * (v ^ γ - 1 - K * (v - 1)) := by nlinarith
  have h3 : 0 < v ^ γ - 1 - K * (v - 1) := by
    by_contra hn
    nlinarith [not_lt.1 hn]
  nlinarith

private theorem line_shape {γ r κ c ε U : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 < r ^ 2 * (γ - 1))
    (hε : ε ^ 2 = 1) (hUy : 0 < 1 + ε * U) (hc : 0 ≤ ε * c) :
    ∃ u0, 0 < u0 ∧ (∀ u, 0 < u → u < u0 → u ≤ U →
        ε * (Ph γ r (1 + ε * u) - κ * G γ (1 + ε * u) - c) < 0) ∧
      (u0 ≤ U → ε * (Ph γ r (1 + ε * u0) - κ * G γ (1 + ε * u0) - c) = 0) ∧
      ∀ u v, u0 ≤ u → u < v → v ≤ U →
        ε * (Ph γ r (1 + ε * u) - κ * G γ (1 + ε * u) - c) <
          ε * (Ph γ r (1 + ε * v) - κ * G γ (1 + ε * v) - c) := by
  have hyp : ∀ u, 0 ≤ u → u ≤ U → 0 < 1 + ε * u := by
    intro u h1 h2
    have h3 : 0 ≤ ε ∨ ε ≤ 0 := le_total _ _
    rcases h3 with h3 | h3
    · nlinarith
    · nlinarith
  refine shape (H := fun u => ε * (Ph γ r (1 + ε * u) - κ * G γ (1 + ε * u) - c))
    (D := fun u => (1 + ε * u) ^ (-γ) / r *
      ((1 + ε * u) ^ γ - r ^ 2 * (γ - 1) - κ * r * ((1 + ε * u) - 1))) ?_ ?_ ?_ ?_
  · intro u hu
    have hy := hyp u hu.1 hu.2
    have hin : HasDerivAt (fun u => 1 + ε * u) ε u := by
      simpa using ((hasDerivAt_id u).const_mul ε).const_add 1
    have h1 := (Ph_deriv γ r hy).comp u hin
    have h2 := (G_deriv γ hy).comp u hin
    refine (((h1.sub (h2.const_mul κ)).sub_const c).const_mul ε).congr_deriv ?_
    have huw := rpow_neg_mul (γ := γ) hy
    set y := 1 + ε * u
    have e : (1 : ℝ) / r = y ^ (-γ) * y ^ γ / r := by rw [huw]
    rw [e]
    have e2 : ε * ((y ^ (-γ) * y ^ γ / r + r * ((1 - γ) * y ^ (-γ))) * ε -
        κ * ((y - 1) * y ^ (-γ) * ε)) = ε ^ 2 * ((y ^ (-γ) * y ^ γ / r +
        r * ((1 - γ) * y ^ (-γ))) - κ * ((y - 1) * y ^ (-γ))) := by ring
    rw [e2, hε]
    field_simp
    ring
  · simp only [mul_zero, add_zero, G_one, Ph_one]
    linarith
  · simp only [mul_zero, add_zero, Real.one_rpow, sub_self, sub_zero]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  · intro ξ v h0 h1 h2 h3
    have hyξ := hyp ξ h0.le (h1.le.trans h2)
    have hyv := hyp v (h0.trans h1).le h2
    have hf := Real.rpow_pos_of_pos hyξ (-γ)
    have hf' := Real.rpow_pos_of_pos hyv (-γ)
    have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
    have h4 : 0 ≤ (1 + ε * ξ) ^ γ - r ^ 2 * (γ - 1) - κ * r * ((1 + ε * ξ) - 1) := by
      by_contra hn
      have := mul_neg_of_pos_of_neg (div_pos hf hr) (not_le.1 hn)
      linarith
    have hv0 : 0 < v := h0.trans h1
    refine mul_pos (div_pos hf' hr) (bracket_pos (t := ξ / v) hγ hb hyv ?_ (div_pos h0 hv0)
      ((div_lt_one hv0).2 h1) ?_ h4)
    · intro h5
      have : ε * v = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hε0 h
      · exact hv0.ne' h
    · field_simp
      ring

/-- Transfer of the sign pattern to the Liénard coordinate. -/
private theorem level_shape {H g e : ℝ → ℝ} {U M u0 : ℝ} (hU : 0 ≤ U)
    (hg : StrictMonoOn g (Icc 0 U))
    (hgc : ContinuousOn g (Icc 0 U)) (g0 : g 0 = 0) (gU : g U = M)
    (he : ∀ u ∈ Icc 0 U, e (g u) = H u) (hu0 : 0 < u0)
    (h1 : ∀ u, 0 < u → u < u0 → u ≤ U → H u < 0) (h2 : u0 ≤ U → H u0 = 0)
    (h3 : ∀ u v, u0 ≤ u → u < v → v ≤ U → H u < H v) :
    ∃ z0, 0 < z0 ∧ (∀ z, 0 < z → z < z0 → z ≤ M → e z < 0) ∧ (z0 ≤ M → e z0 = 0) ∧
      (∀ z z', z0 ≤ z → z ≤ z' → z' ≤ M → e z ≤ e z') ∧ ∀ z, z0 < z → z ≤ M → 0 < e z := by
  have surj : ∀ z, 0 ≤ z → z ≤ M → ∃ u ∈ Icc 0 U, g u = z := fun z hz hzM =>
    intermediate_value_Icc hU hgc ⟨by rw [g0]; exact hz, by rw [gU]; exact hzM⟩
  rcases le_or_gt u0 U with hle | hlt
  · have hu0m : u0 ∈ Icc 0 U := ⟨hu0.le, hle⟩
    have hz0 : 0 < g u0 := g0 ▸ hg ⟨le_rfl, hU⟩ hu0m hu0
    have mono' : ∀ u v, u ∈ Icc 0 U → v ∈ Icc 0 U → g u ≤ g v → u ≤ v :=
      fun u v hu hv h => (hg.le_iff_le hu hv).1 h
    have key : ∀ z z', g u0 ≤ z → z ≤ z' → z' ≤ M → e z ≤ e z' := by
      intro z z' hz hzz' hz'
      obtain ⟨u, hu, rfl⟩ := surj z (hz0.le.trans hz) (hzz'.trans hz')
      obtain ⟨v, hv, rfl⟩ := surj z' ((hz0.le.trans hz).trans hzz') hz'
      rw [he u hu, he v hv]
      rcases (mono' u v hu hv hzz').eq_or_lt with h | h
      · rw [h]
      · exact (h3 u v (mono' u0 u hu0m hu hz) h hv.2).le
    refine ⟨g u0, hz0, ?_, fun _ => by rw [he u0 hu0m, h2 hle], key, ?_⟩
    · intro z hz hz' hzM
      obtain ⟨u, hu, rfl⟩ := surj z hz.le hzM
      rw [he u hu]
      have h4 : u < u0 := (hg.lt_iff_lt hu hu0m).1 hz'
      have h5 : 0 < u := by
        refine lt_of_le_of_ne hu.1 fun h => ?_
        rw [← h, g0] at hz; exact lt_irrefl _ hz
      exact h1 u h5 h4 hu.2
    · intro z hz hzM
      obtain ⟨u, hu, rfl⟩ := surj z (hz0.trans hz).le hzM
      rw [he u hu, ← h2 hle]
      exact h3 u0 u le_rfl ((hg.lt_iff_lt hu0m hu).1 hz) hu.2
  · have hM : 0 ≤ M := by
      rw [← g0, ← gU]; exact hg.monotoneOn ⟨le_rfl, hU⟩ ⟨hU, le_rfl⟩ hU
    refine ⟨M + 1, by linarith, ?_, fun h => ?_, fun z z' h4 h5 h6 => ?_, fun z h4 h5 => ?_⟩
    · intro z hz _ hzM
      obtain ⟨u, hu, rfl⟩ := surj z hz.le hzM
      rw [he u hu]
      have h5 : 0 < u := by
        refine lt_of_le_of_ne hu.1 fun h => ?_
        rw [← h, g0] at hz; exact lt_irrefl _ hz
      exact h1 u h5 (hu.2.trans_lt hlt) hu.2
    · linarith
    · linarith
    · linarith

private theorem weight_int {κ c b t : ℝ} : IntervalIntegrable (fun s => Real.exp (-κ * s) * (c - s))
    MeasureTheory.volume b t := Continuous.intervalIntegrable (by fun_prop) _ _

/-- The single-crossing property of the return map. -/
private theorem single_crossing {γ r b1 a1 c1 b2 a2 c2 : ℝ} {R1 R2 L1 L2 : ℝ → ℝ} (hγ : 1 < γ)
    (hr : 0 < r) (hb : 1 < r ^ 2 * (γ - 1)) (hR1 : RA γ r b1 a1 R1) (hL1 : LA γ r b1 c1 L1)
    (hR2 : RA γ r b2 a2 R2) (hL2 : LA γ r b2 c2 L2) (hb1 : b1 < 0) (hb2 : b2 < 0)
    (ha1 : 0 < a1) (hc2 : 0 < c2) (h : c1 ≤ a1) (ha : a1 < a2) : c2 < a2 := by
  obtain ⟨hbb, nR⟩ := RA.nest hγ hr hb.le le_rfl hR1 hR2 ha (hb2.trans ha1)
  have hc12 : c1 < c2 ∧ ∀ s ∈ Icc b1 c1, L1 s < L2 s := by
    have hcb : b1 < c1 := hL1.1.1.lt
    have hbc : b1 < c2 := hb1.trans hc2
    have h0 : L1 b1 < L2 b1 := by
      rw [hL1.1.1.zb]; exact hL2.1.1.pos b1 ⟨hbb, hbc⟩
    have hlt : c1 < c2 := by
      by_contra hn
      have := (LH.nest hγ hr hb.le le_rfl hL1.1 hL2.1 (not_lt.1 hn) le_rfl hbb.le le_rfl
        h0 c2 ⟨hbc.le, le_rfl⟩).1
      rw [hL2.2] at this
      linarith [hL1.1.1.nonneg hL1.2.ge c2 ⟨hbc.le, not_lt.1 hn⟩]
    exact ⟨hlt, fun s hs => (LH.nest hγ hr hb.le le_rfl hL1.1 hL2.1 le_rfl hlt.le hbb.le le_rfl
      h0 s hs).1⟩
  obtain ⟨hcc, nL⟩ := hc12
  obtain ⟨κ, c, I1, I2⟩ := exists_line hbb hL1.1.1.lt hcc
  have hcc1 : c < c1 := by
    by_contra hn
    have := intervalIntegral.intervalIntegral_pos_of_pos_on (weight_int (κ := κ) (c := c))
      (fun s (hs : s ∈ Ioo b1 c1) => mul_pos (Real.exp_pos _)
        (show 0 < c - s by linarith [hs.2, not_lt.1 hn])) hL1.1.1.lt
    linarith
  rcases le_or_gt 0 c with hc | hc
  · -- right arcs
    obtain ⟨Y, hY1, hY⟩ := hR2.bound
    obtain ⟨u0, hu0, s1, s2, s3⟩ := line_shape (κ := κ) (c := c) (ε := 1) (U := Y - 1) hγ hr hb
      (by norm_num) (by linarith) (by linarith)
    obtain ⟨z0, hz0, e1, e2, e3, e4⟩ := level_shape (g := fun u => G γ (1 + 1 * u))
      (e := fun z => phR γ r z - κ * z - c) (M := G γ Y)
      (H := fun u => 1 * (Ph γ r (1 + 1 * u) - κ * G γ (1 + 1 * u) - c)) (U := Y - 1)
      (by linarith) (fun u hu v hv huv => G_lt_right (by linarith [hu.1]) (by linarith))
      ((G_cont γ (s := Ici 1) fun y hy => lt_of_lt_of_le one_pos hy).comp (by fun_prop)
        fun u hu => by have := hu.1; simp only [mem_Ici]; linarith)
      (by simp [G_one]) (by simp) (fun u hu => by
        rw [phR_G (by linarith [hu.1]), one_mul (Ph γ r _ - _ - _)]) hu0 s1 s2 s3
    have cont : ∀ {b a : ℝ} {z : ℝ → ℝ}, RA γ r b a z →
        ContinuousOn (fun s => phR γ r (z s) - κ * z s - c) (Icc b a) := fun h =>
      (h.1.contφ.sub (h.1.cont.const_smul κ)).sub continuousOn_const
    have res := nested_pos (e := fun z => phR γ r z - κ * z - c) (κ := κ) (M := G γ Y) hR1.1 hR2.1
      hbb ha nR hz0 (fun s hs => by
        obtain ⟨y, hy, hyY, e⟩ := hY s hs
        rw [e]
        rcases hyY.eq_or_lt with h | h
        · rw [h]
        · exact (G_lt_right hy h).le) (cont hR1) (cont hR2) e1 e2 e3 e4 (by
        rw [hR1.1.balance, ← intervalIntegral.integral_add_adjacent_intervals (b := c1)
          weight_int weight_int, I1, zero_add, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_nonneg h fun s hs => ?_
        have := mul_nonneg (Real.exp_pos (-κ * s)).le (show 0 ≤ s - c by linarith [hs.1])
        linarith)
    rw [hR2.1.balance] at res
    by_contra hn
    have hn := not_lt.1 hn
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a2) weight_int weight_int] at I2
    rcases le_or_gt c a2 with hca | hca
    · have : 0 ≤ ∫ s in a2..c2, -(Real.exp (-κ * s) * (c - s)) := by
        refine intervalIntegral.integral_nonneg hn fun s hs => ?_
        have := mul_nonneg (Real.exp_pos (-κ * s)).le (show 0 ≤ s - c by linarith [hs.1])
        linarith
      rw [intervalIntegral.integral_neg] at this
      linarith
    · have : 0 ≤ ∫ s in b2..a2, (Real.exp (-κ * s) * (c - s)) := by
        refine intervalIntegral.integral_nonneg hR2.1.lt.le fun s hs => ?_
        exact mul_nonneg (Real.exp_pos (-κ * s)).le (by linarith [hs.2])
      linarith
  · -- left arcs
    exfalso
    obtain ⟨Y, hY0, hY1, hY⟩ := hL2.1.bound
    obtain ⟨u0, hu0, s1, s2, s3⟩ := line_shape (κ := κ) (c := c) (ε := -1) (U := 1 - Y) hγ hr hb
      (by norm_num) (by linarith) (by linarith)
    obtain ⟨z0, hz0, e1, e2, e3, e4⟩ := level_shape (g := fun u => G γ (1 + -1 * u))
      (e := fun z => -(phL γ r z - κ * z - c)) (M := G γ Y)
      (H := fun u => -1 * (Ph γ r (1 + -1 * u) - κ * G γ (1 + -1 * u) - c)) (U := 1 - Y)
      (by linarith) (fun u hu v hv huv => G_lt_left (by linarith [hv.2]) (by linarith [hu.1])
        (by linarith))
      ((G_cont γ (s := Ioi 0) fun y hy => hy).comp (by fun_prop)
        fun u hu => by have := hu.2; simp only [mem_Ioi]; linarith)
      (by simp [G_one]) (by simp) (fun u hu => by
        rw [phL_G (by linarith [hu.2]) (by linarith [hu.1])]; ring) hu0 s1 s2 s3
    have cont : ∀ {b a : ℝ} {z : ℝ → ℝ}, LA γ r b a z →
        ContinuousOn (fun s => -(phL γ r (z s) - κ * z s - c)) (Icc b a) := fun h =>
      ((h.1.1.contφ.sub (h.1.1.cont.const_smul κ)).sub continuousOn_const).neg
    have bal : ∀ {b a : ℝ} {z : ℝ → ℝ}, LA γ r b a z →
        ∫ s in b..a, Real.exp (-κ * s) * -(phL γ r (z s) - κ * z s - c) =
          ∫ s in b..a, Real.exp (-κ * s) * (c - s) := by
      intro b a z h
      have := h.arc.balance κ c
      rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at this
      rw [this, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => by ring
    have res := nested_pos (e := fun z => -(phL γ r z - κ * z - c)) (κ := κ) (M := G γ Y) hL1.arc
      hL2.arc hbb hcc nL hz0 (fun s hs => by
        obtain ⟨y, hyY, hy, e⟩ := hY s hs
        rw [e]
        rcases hyY.eq_or_lt with h | h
        · rw [h]
        · exact (G_lt_left hY0 hy h).le) (cont hL1) (cont hL2) e1 e2 e3 e4 (by
        rw [bal hL1, I1])
    rw [bal hL2, I2] at res
    exact lt_irrefl _ res

/-! ### Trapping, small and critical arcs -/

/-- Once above the trapping line a left half-arc cannot close. -/
private theorem LA.trap {γ r b a s0 : ℝ} {z : ℝ → ℝ} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1)) (h : LA γ r b a z) (ha : 0 < a) (hs0 : s0 ∈ Icc b a)
    (h0 : s0 / (r * (γ - 1)) + 1 / (r * (γ - 1)) ^ 2 ≤ z s0) : False := by
  set k := r * (γ - 1) with hk
  have hk0 : 0 < k := mul_pos hr (by linarith)
  have := le_of_deriv (f := fun u => Real.exp (-k * u) * (z u - (u / k + 1 / k ^ 2)))
    (f' := fun u => Real.exp (-k * u) * (-k) * (z u - (u / k + 1 / k ^ 2)) +
      Real.exp (-k * u) * ((phL γ r (z u) - u) - 1 / k)) hs0.2
    ((by fun_prop : Continuous fun u => Real.exp (-k * u)).continuousOn.mul
      ((h.1.1.cont.mono (Icc_subset_Icc_left hs0.1)).sub (by fun_prop)))
    (fun u hu => by
      have h5 : HasDerivAt (fun u => Real.exp (-k * u)) (Real.exp (-k * u) * (-k)) u := by
        simpa using ((hasDerivAt_id u).const_mul (-k)).exp
      have h6 : HasDerivAt (fun s : ℝ => s / k + 1 / k ^ 2) (1 / k) u :=
        ((hasDerivAt_id u).div_const k).add_const _
      exact h5.mul ((h.1.1.der u ⟨hs0.1.trans_lt hu.1, hu.2⟩).sub h6))
    (fun u hu => by
      obtain ⟨y, hy0, hy1, e⟩ := h.1.2 u ⟨(hs0.1.trans_lt hu.1).le, hu.2.le⟩
      have h7 := Ph_left hγ hr hb hy0 hy1 le_rfl
      rw [G_one, Ph_one] at h7
      rw [e, phL_G hy0 hy1]
      have h8 : Real.exp (-k * u) * (-k) * (G γ y - (u / k + 1 / k ^ 2)) +
          Real.exp (-k * u) * ((Ph γ r y - u) - 1 / k) =
          Real.exp (-k * u) * (Ph γ r y - k * G γ y) := by field_simp; ring
      rw [h8]
      exact mul_nonneg (Real.exp_pos _).le (by linarith))
  simp only [h.2] at this
  have h1 := mul_nonneg (Real.exp_pos (-k * s0)).le (sub_nonneg.2 h0)
  have h2 : 0 < Real.exp (-k * a) * (a / k + 1 / k ^ 2) := by positivity
  linarith

private theorem LA.trap_start {γ r b a : ℝ} {z : ℝ → ℝ} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1)) (h : LA γ r b a z) (ha : 0 < a) : -(1 / (r * (γ - 1))) < b := by
  by_contra hn
  have hk0 : 0 < r * (γ - 1) := mul_pos hr (by linarith)
  refine h.trap hγ hr hb ha ⟨le_rfl, h.1.1.lt.le⟩ ?_
  rw [h.1.1.zb]
  have h1 := div_le_div_of_nonneg_right (not_lt.1 hn) hk0.le
  have h2 : -(1 / (r * (γ - 1))) / (r * (γ - 1)) = -(1 / (r * (γ - 1)) ^ 2) := by
    field_simp
  linarith

private theorem RA.small {γ r b a δ : ℝ} {z : ℝ → ℝ} (h : RA γ r b a z) (hb0 : b < 0) (ha : 0 < a)
    (hφ : ∀ y, 1 ≤ y → G γ y ≤ δ ^ 2 / 2 → Ph γ r y ≤ 0) (hbδ : -δ < b) : a ≤ -b := by
  have hc : ContinuousOn (fun s => δ ^ 2 / 2 - (z s + s ^ 2 / 2)) (Icc b a) :=
    continuousOn_const.sub (h.1.cont.add (by fun_prop))
  have hd : ∀ s ∈ Ioo b a, HasDerivAt (fun s => δ ^ 2 / 2 - (z s + s ^ 2 / 2))
      (-phR γ r (z s)) s := by
    intro s hs
    have h6 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      have := (hasDerivAt_pow 2 s).div_const 2
      exact this.congr_deriv (by norm_num)
    exact (((h.1.der s hs).add h6).const_sub _).congr_deriv (by ring)
  have low : ∀ s ∈ Icc b a, 0 < δ ^ 2 / 2 - (z s + s ^ 2 / 2) → 0 ≤ -phR γ r (z s) := by
    intro s hs hD
    obtain ⟨y, hy, e⟩ := h.2 s hs
    rw [e] at hD ⊢
    rw [phR_G hy]
    have := hφ y hy (by nlinarith [sq_nonneg s])
    linarith
  have key := barrier (C := 0) hc hd (by simp only [h.1.zb]; nlinarith)
    (fun s hs hD => by have := low s (Ioo_subset_Icc_self hs) hD; linarith)
  have := le_of_deriv h.1.lt.le hc hd
    (fun s hs => low s (Ioo_subset_Icc_self hs) (key s (Ioo_subset_Icc_self hs)))
  simp only [h.1.zb, h.1.zt] at this
  nlinarith

private theorem LA.grow {γ r b a : ℝ} {z : ℝ → ℝ} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1)) (h : LA γ r b a z) (hb0 : b < 0) (ha : 0 < a) : -b < a := by
  have := lt_of_deriv (f := fun s => z s + s ^ 2 / 2) (f' := fun s => phL γ r (z s)) h.1.1.lt
    (h.1.1.cont.add (by fun_prop)) (fun s hs => by
      have h6 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
        have := (hasDerivAt_pow 2 s).div_const 2
        exact this.congr_deriv (by norm_num)
      exact ((h.1.1.der s hs).add h6).congr_deriv (by ring)) (fun s hs => by
      obtain ⟨y, hy0, hy, e⟩ := h.1.2 s (Ioo_subset_Icc_self hs)
      have h1 := h.1.1.pos s hs
      rw [e] at h1 ⊢
      rw [phL_G hy0 hy]
      refine Ph_pos_left hγ hr hb hy0 (lt_of_le_of_ne hy ?_)
      rintro rfl
      rw [G_one] at h1
      exact lt_irrefl _ h1)
  simp only [h.1.1.zb, h.2] at this
  nlinarith

private theorem G_le_right {γ Y y : ℝ} (hY : 1 ≤ Y) (h : G γ y ≤ G γ Y) : y ≤ Y := by
  by_contra hn
  linarith [G_lt_right (γ := γ) hY (not_le.1 hn)]

private theorem exists_small {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 < r ^ 2 * (γ - 1)) :
    ∃ δ, 0 < δ ∧ ∀ y, 1 ≤ y → G γ y ≤ δ ^ 2 / 2 → Ph γ r y ≤ 0 := by
  set Y := (r ^ 2 * (γ - 1)) ^ (1 / γ) with hY
  have hY1 : 1 < Y := Real.one_lt_rpow hb (by positivity)
  have hYγ : Y ^ γ = r ^ 2 * (γ - 1) := by
    rw [hY, ← Real.rpow_mul (by linarith), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hG := G_pos_right (γ := γ) hY1
  refine ⟨Real.sqrt (2 * G γ Y), Real.sqrt_pos.2 (by linarith), fun y hy h => ?_⟩
  rw [Real.sq_sqrt (by linarith)] at h
  exact Ph_nonpos hγ hr hYγ.le hy (G_le_right hY1.le (by linarith))

private theorem exists_large {γ : ℝ} (hγ : 1 < γ) : ∃ R, 1 ≤ R ∧ ∀ r, R ≤ r → 1 < r ^ 2 * (γ - 1) ∧
    ∀ y, 1 ≤ y → G γ y ≤ (2 / (r * (γ - 1))) ^ 2 / 2 → Ph γ r y ≤ 0 := by
  have hγ' : 0 < γ - 1 := by linarith
  have hG := G_pos_right (γ := γ) (y := 2) (by norm_num)
  have h2 : (1 : ℝ) < 2 ^ γ := Real.one_lt_rpow (by norm_num) (by linarith)
  refine ⟨1 + 2 ^ γ / (γ - 1) + 2 / ((γ - 1) ^ 2 * G γ 2), ?_, fun r hr => ?_⟩
  · have : 0 < 2 ^ γ / (γ - 1) := by positivity
    have : 0 < 2 / ((γ - 1) ^ 2 * G γ 2) := by positivity
    linarith
  · have p1 : 0 < 2 ^ γ / (γ - 1) := by positivity
    have p2 : 0 < 2 / ((γ - 1) ^ 2 * G γ 2) := by positivity
    have hr1 : 1 ≤ r := by linarith
    have hr2 : r ≤ r ^ 2 := by nlinarith
    have e1 : (2 : ℝ) ^ γ ≤ r ^ 2 * (γ - 1) := by
      have : 2 ^ γ / (γ - 1) ≤ r ^ 2 := by linarith
      exact (div_le_iff₀ hγ').1 this
    have e2 : (2 / (r * (γ - 1))) ^ 2 / 2 ≤ G γ 2 := by
      have h3 : 2 / ((γ - 1) ^ 2 * G γ 2) ≤ r ^ 2 := by linarith
      rw [div_le_iff₀ (by positivity)] at h3
      rw [div_pow, div_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact ⟨by linarith, fun y hy h => Ph_nonpos hγ (by linarith) e1 hy
      (G_le_right (by norm_num) (h.trans e2))⟩

/-- The comparison function at the critical parameter. -/
private noncomputable def Hc (C s : ℝ) : ℝ := Real.exp (-C * s) * (s / C + 1 / C ^ 2)

private theorem Hc_deriv {C : ℝ} (hC : 0 < C) (s : ℝ) : HasDerivAt (Hc C)
    (-(s * Real.exp (-C * s))) s := by
  have h5 : HasDerivAt (fun u => Real.exp (-C * u)) (Real.exp (-C * s) * (-C)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-C)).exp
  have h6 : HasDerivAt (fun s : ℝ => s / C + 1 / C ^ 2) (1 / C) s :=
    ((hasDerivAt_id s).div_const C).add_const _
  refine (h5.mul h6).congr_deriv ?_
  field_simp
  ring

private theorem Hc_anti {C a c : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (h : a ≤ c) : Hc C c ≤ Hc C a := by
  have := le_of_deriv (f := fun s => -Hc C s) h
    (fun s _ => (Hc_deriv hC s).neg.continuousAt.continuousWithinAt)
    (fun s _ => (Hc_deriv hC s).neg) (fun s hs => by
      have := mul_nonneg (ha.trans hs.1.le) (Real.exp_pos (-C * s)).le
      linarith)
  linarith

private theorem Hc_tendsto {C : ℝ} (hC : 0 < C) : Tendsto (Hc C) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hC)
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp (tendsto_id.const_mul_atTop hC)
  have := (h1.const_mul (1 / C ^ 2)).add (h0.const_mul (1 / C ^ 2))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun s => ?_
  simp only [Function.comp, id, pow_one, pow_zero, one_mul, Hc]
  rw [neg_mul]
  field_simp

private theorem crit_deriv {φ : ℝ → ℝ} {b t C s : ℝ} {z : ℝ → ℝ} (h : Half φ b t z)
    (hs : s ∈ Ioo b t)
    (hC : 0 < C) : HasDerivAt (fun s => Real.exp (-C * s) * z s - Hc C s)
      (Real.exp (-C * s) * (φ (z s) - C * z s)) s := by
  have h5 : HasDerivAt (fun u => Real.exp (-C * u)) (Real.exp (-C * s) * (-C)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-C)).exp
  exact ((h5.mul (h.der s hs)).sub (Hc_deriv hC s)).congr_deriv (by ring)

private theorem crit_cont {φ : ℝ → ℝ} {b t C : ℝ} {z : ℝ → ℝ} (h : Half φ b t z) (hC : 0 < C) :
    ContinuousOn (fun s => Real.exp (-C * s) * z s - Hc C s) (Icc b t) :=
  ((by fun_prop : Continuous fun u => Real.exp (-C * u)).continuousOn.mul h.cont).sub
    (fun s _ => (Hc_deriv hC s).continuousAt.continuousWithinAt)

private theorem RA.crit {γ r b a : ℝ} {z : ℝ → ℝ} (hγ : 1 < γ) (hr : 0 < r)
    (hb : r ^ 2 * (γ - 1) = 1)
    (h : RA γ r b a z) : Hc (γ / r) a < Hc (γ / r) b := by
  have hC : 0 < γ / r := by positivity
  have := lt_of_deriv h.1.lt (crit_cont h.1.toHalf hC) (fun s hs => crit_deriv h.1.toHalf hs hC)
    (fun s hs => by
      obtain ⟨y, hy, e⟩ := h.2 s (Ioo_subset_Icc_self hs)
      have h1 := h.1.pos s hs
      rw [e] at h1 ⊢
      rw [phR_G hy]
      have hy1 : 1 < y := lt_of_le_of_ne hy (by rintro rfl; rw [G_one] at h1; exact lt_irrefl _ h1)
      have h2 := Ph_crit hγ hr hb one_pos hy1 (Or.inr le_rfl)
      rw [G_one, Ph_one] at h2
      exact mul_pos (Real.exp_pos _) (by linarith))
  simp only [h.1.zb, h.1.zt] at this
  linarith

private theorem LH.crit {γ r b a : ℝ} {z : ℝ → ℝ} (hγ : 1 < γ) (hr : 0 < r)
    (hb : r ^ 2 * (γ - 1) = 1)
    (h : LH γ r b a z) : Hc (γ / r) b < Hc (γ / r) a := by
  have hC : 0 < γ / r := by positivity
  have := lt_of_deriv (f := fun s => -(Real.exp (-(γ / r) * s) * z s - Hc (γ / r) s)) h.1.lt
    (crit_cont h.1 hC).neg (fun s hs => (crit_deriv h.1 hs hC).neg)
    (fun s hs => by
      obtain ⟨y, hy0, hy, e⟩ := h.2 s (Ioo_subset_Icc_self hs)
      have h1 := h.1.pos s hs
      rw [e] at h1 ⊢
      rw [phL_G hy0 hy]
      have hy1 : y < 1 := lt_of_le_of_ne hy (by rintro rfl; rw [G_one] at h1; exact lt_irrefl _ h1)
      have h2 := Ph_crit hγ hr hb hy0 hy1 (Or.inl le_rfl)
      rw [G_one, Ph_one] at h2
      have := mul_pos (Real.exp_pos (-(γ / r) * s))
        (show 0 < -(Ph γ r y - γ / r * G γ y) by linarith)
      linarith)
  obtain ⟨y, hy0, hy, e⟩ := h.2 a ⟨h.1.lt.le, le_rfl⟩
  have h3 : 0 ≤ z a := e ▸ G_nonneg_left hy0 hy
  have h4 := mul_nonneg (Real.exp_pos (-(γ / r) * a)).le h3
  simp only [h.1.zb] at this
  linarith

/-! ### Existence, uniqueness and continuous dependence -/

private theorem field_zero (α γ : ℝ) (p : Plane) : selkovField α γ p 0 = 1 - p 0 * p 1 ^ γ := by
  simp [selkovField]

private theorem field_one (α γ : ℝ) (p : Plane) :
    selkovField α γ p 1 = α * p 1 * (p 0 * p 1 ^ (γ - 1) - 1) := by
  simp [selkovField]

private theorem coord_cont (i : Fin 2) : Continuous fun p : Plane => p i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem isOpen_positive : IsOpen {p : Plane | Positive p} :=
  (isOpen_lt continuous_const (coord_cont 0)).inter (isOpen_lt continuous_const (coord_cont 1))

private theorem field_contDiffAt (α γ : ℝ) {p : Plane} (hp : Positive p) :
    ContDiffAt ℝ 1 (selkovField α γ) p := by
  have c : ∀ i : Fin 2, ContDiffAt ℝ 1 (fun p : Plane => p i) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hne : p 1 ≠ 0 := hp.2.ne'
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun p => selkovField α γ p 0) p
    simp only [field_zero]
    exact contDiffAt_const.sub ((c 0).mul ((c 1).rpow_const_of_ne hne))
  · change ContDiffAt ℝ 1 (fun p => selkovField α γ p 1) p
    simp only [field_one]
    exact (contDiffAt_const.mul (c 1)).mul
      (((c 0).mul ((c 1).rpow_const_of_ne hne)).sub contDiffAt_const)

private theorem field_continuousOn (α γ : ℝ) : ContinuousOn (selkovField α γ) {p | Positive p} :=
  fun _ hp => (field_contDiffAt α γ hp).continuousAt.continuousWithinAt

/-- Continuous dependence on the initial point and the parameter, on compact time intervals. -/
private theorem cont_dep {α γ T ε : ℝ} {z : ℝ → Plane} (hz : IsForwardSolution α γ z)
    (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ (α' : ℝ) (w : ℝ → Plane), |α' - α| < δ →
      IsForwardSolution α' γ w → dist (w 0) (z 0) < δ → ∀ t ∈ Icc 0 T, dist (w t) (z t) < ε := by
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht =>
    ((hz.1 t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hK0 : IsCompact (z '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hzc
  have hKU : z '' Icc 0 T ⊆ {p | Positive p} := by
    rintro _ ⟨t, ht, rfl⟩; exact hz.2 t ht.1
  obtain ⟨m, hm, hmU⟩ := hK0.exists_cthickening_subset_open isOpen_positive hKU
  have hKc : IsCompact (Metric.cthickening m (z '' Icc 0 T)) := hK0.cthickening
  have hfd : ContinuousOn (fderiv ℝ (selkovField α γ)) {p | Positive p} :=
    ContDiffOn.continuousOn_fderiv_of_isOpen
      (fun p hp => (field_contDiffAt α γ hp).contDiffWithinAt) isOpen_positive le_rfl
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hfd.mono hmU)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (((field_continuousOn 1 γ).sub (field_continuousOn 0 γ)).mono hmU)
  set K : NNReal := Real.toNNReal C with hK
  set M' := max M 0 with hM'
  set margin := min m (ε / 2) with hmar
  have hmar0 : 0 < margin := lt_min hm (by linarith)
  have hball : ∀ t ∈ Icc 0 T, Metric.closedBall (z t) margin ⊆
      Metric.cthickening m (z '' Icc 0 T) := fun t ht =>
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
      (Metric.closedBall_subset_cthickening (mem_image_of_mem z ht) m)
  have hcont : Continuous fun δ : ℝ => gronwallBound δ K (δ * M') T := by
    by_cases h0 : (K : ℝ) = 0
    · simp only [gronwallBound, h0, ite_true]; fun_prop
    · simp only [gronwallBound, h0, ite_false]; fun_prop
  have h00 : gronwallBound 0 K (0 * M') T = 0 := by
    by_cases h0 : (K : ℝ) = 0
    · simp [gronwallBound, h0]
    · simp [gronwallBound, h0]
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), gronwallBound δ K (δ * M') T < margin :=
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by rw [h00]; exact hmar0))
  obtain ⟨δ, hδ, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ0
  refine ⟨δ, hδ0, fun α' w hα hw hwz t ht => ?_⟩
  have key := MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap
    (v := fun _ p => selkovField α γ p) (f := z) (g := w)
    (g' := fun t => selkovField α' γ (w t)) (K := K) (ε := δ * M') (δ := δ) (margin := margin)
    (T := T) (by positivity) hmar0 hδ ?_ hzc ?_ ?_ ?_ (by rw [dist_comm]; exact hwz.le) t ht
  · have h1 := Metric.mem_closedBall.1 key.1
    have h2 : margin ≤ ε / 2 := min_le_right _ _
    linarith
  · intro t ht
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun p hp => (field_contDiffAt α γ (hmU (hball t ht hp))).differentiableAt one_ne_zero)
      (fun p hp => ?_) (convex_closedBall _ _)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC p (hball t ht hp)).trans (Real.le_coe_toNNReal C)
  · intro t ht
    exact (hz.1 t ht.1).mono (Ici_subset_Ici.2 ht.1)
  · exact fun t ht => ((hw.1 t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  · intro t ht hball'
    refine ⟨(hw.1 t ht.1).mono (Ici_subset_Ici.2 ht.1), ?_⟩
    have h1 := hM (w t) (hball t ⟨ht.1, ht.2.le⟩ hball')
    have h2 : selkovField α' γ (w t) - selkovField α γ (w t) =
        (α' - α) • (selkovField 1 γ (w t) - selkovField 0 γ (w t)) := by
      ext i
      fin_cases i
      · simp [field_zero]
      · simp [field_one]; ring
    rw [dist_eq_norm, h2, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hα.le (h1.trans (le_max_left _ _)) (norm_nonneg _) hδ0.le

/-- Forward uniqueness. -/
private theorem sol_unique {α γ : ℝ} {z w : ℝ → Plane} (hz : IsForwardSolution α γ z)
    (hw : IsForwardSolution α γ w) (h : w 0 = z 0) : ∀ t, 0 ≤ t → w t = z t := by
  intro t ht
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := cont_dep (T := t) hz hε
  exact (H α w (by simpa using hδ) hw (by simpa [h] using hδ) t ⟨ht, le_rfl⟩).le

private theorem comp_deriv {z : ℝ → Plane} {v : Plane} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt z v s t)
    (i : Fin 2) : HasDerivWithinAt (fun t => z t i) (v i) s t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t h

private theorem plane_box (m1 M1 m2 M2 : ℝ) :
    IsCompact {p : Plane | p 0 ∈ Icc m1 M1 ∧ p 1 ∈ Icc m2 M2} := by
  have h1 : IsCompact (Icc ![m1, m2] ![M1, M2] : Set (Fin 2 → ℝ)) := isCompact_Icc
  have h2 := h1.image (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ)
  convert h2 using 1
  ext p
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨fun i => p i, ⟨fun i => ?_, fun i => ?_⟩, rfl⟩
    · fin_cases i
      · exact h3.1
      · exact h4.1
    · fin_cases i
      · exact h3.2
      · exact h4.2
  · rintro ⟨q, ⟨h3, h4⟩, rfl⟩
    exact ⟨⟨h3 0, h4 0⟩, ⟨h3 1, h4 1⟩⟩

/-- Global forward existence. -/
private theorem sol_exists {α γ : ℝ} (hα : 0 < α) (hγ : 1 < γ) {p : Plane} (hp : Positive p) :
    ∃ z : ℝ → Plane, z 0 = p ∧ IsForwardSolution α γ z := by
  obtain ⟨I, z, hz0, hIo, h0I, hIc, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      (E := Plane) (univ ×ˢ {p | Positive p}) (fun q => selkovField α γ q.2) 0 p
      (isOpen_univ.prod isOpen_positive) ⟨mem_univ _, hp⟩
      ((field_continuousOn α γ).comp continuousOn_snd fun q hq => hq.2) (by
        rintro ⟨t, q⟩ hq
        obtain ⟨K, s, hs, hK⟩ := (field_contDiffAt α γ hq.2).exists_lipschitzOnWith
        refine ⟨K, univ ×ˢ s, prod_mem_nhds univ_mem hs, fun t x y hx hy => ?_⟩
        exact hK.dist_le_mul x hx.1.2 y hy.1.2)
  have hpos : ∀ t ∈ I, Positive (z t) := fun t ht => (hsol t ht).1.2
  have hx : ∀ t ∈ I, HasDerivAt (fun t => z t 0) (1 - z t 0 * z t 1 ^ γ) t := by
    intro t ht
    have := comp_deriv (hsol t ht).2.hasDerivWithinAt (s := univ) 0
    rw [field_zero] at this
    exact hasDerivWithinAt_univ.1 this
  have hy : ∀ t ∈ I, HasDerivAt (fun t => z t 1) (α * (z t 0 * z t 1 ^ γ - z t 1)) t := by
    intro t ht
    have := comp_deriv (hsol t ht).2.hasDerivWithinAt (s := univ) 1
    rw [field_one] at this
    refine (hasDerivWithinAt_univ.1 this).congr_deriv ?_
    have : z t 1 ^ γ = z t 1 * z t 1 ^ (γ - 1) := by
      rw [← Real.rpow_one_add' (hpos t ht).2.le (by linarith)]; ring_nf
    rw [this]; ring
  suffices hI : Ici 0 ⊆ I from ⟨z, hz0, fun t ht => (hsol t (hI ht)).2.hasDerivWithinAt,
    fun t ht => hpos t (hI ht)⟩
  intro T hT
  by_contra hTI
  have hT : 0 ≤ T := hT
  have hsub : ∀ t ∈ I, 0 ≤ t → Icc 0 t ⊆ I := fun t ht _ => hIc 0 h0I t ht
  have hltT : ∀ t ∈ I, 0 ≤ t → t < T := by
    intro t ht h0
    by_contra hn
    exact hTI (hsub t ht h0 ⟨hT, not_lt.1 hn⟩)
  have cx : ∀ t ∈ I, 0 ≤ t → ContinuousOn (fun t => z t 0) (Icc 0 t) := fun t ht h0 s hs =>
    (hx s (hsub t ht h0 hs)).continuousAt.continuousWithinAt
  have cy : ∀ t ∈ I, 0 ≤ t → ContinuousOn (fun t => z t 1) (Icc 0 t) := fun t ht h0 s hs =>
    (hy s (hsub t ht h0 hs)).continuousAt.continuousWithinAt
  have hw : ∀ t ∈ I, 0 < z t 1 ^ γ := fun t ht => Real.rpow_pos_of_pos (hpos t ht).2 _
  have b1 : ∀ t ∈ I, 0 ≤ t → z t 0 ≤ p 0 + T := by
    intro t ht h0
    have := le_of_deriv (f := fun s => s - z s 0) h0 (continuousOn_id.sub (cx t ht h0))
      (fun s hs => (hasDerivAt_id s).sub (hx s (hsub t ht h0 (Ioo_subset_Icc_self hs))))
      (fun s hs => by
        have hsI := hsub t ht h0 (Ioo_subset_Icc_self hs)
        have := mul_pos (hpos s hsI).1 (hw s hsI)
        linarith)
    simp only [hz0] at this
    linarith [hltT t ht h0]
  set M2 := α * (p 0 + T) + p 1 with hM2
  have hp1 : 0 < p 0 := hp.1
  have hp2 : 0 < p 1 := hp.2
  have b2 : ∀ t ∈ I, 0 ≤ t → z t 1 ≤ M2 := by
    intro t ht h0
    have := le_of_deriv (f := fun s => α * s - (α * z s 0 + z s 1)) h0
      ((by fun_prop : ContinuousOn (fun s : ℝ => α * s) _).sub
        (((cx t ht h0).const_smul α).add (cy t ht h0)))
      (fun s hs => ((hasDerivAt_id s).const_mul α).sub
        (((hx s (hsub t ht h0 (Ioo_subset_Icc_self hs))).const_mul α).add
          (hy s (hsub t ht h0 (Ioo_subset_Icc_self hs)))))
      (fun s hs => by
        have hsI := hsub t ht h0 (Ioo_subset_Icc_self hs)
        have := mul_pos hα (hpos s hsI).2
        linarith)
    simp only [hz0] at this
    have h1 := mul_pos hα (hpos t ht).1
    have h2 := mul_le_mul_of_nonneg_left (hltT t ht h0).le hα.le
    rw [hM2]; linarith
  have b3 : ∀ t ∈ I, 0 ≤ t → p 1 * Real.exp (-α * T) ≤ z t 1 := by
    intro t ht h0
    have := le_of_deriv (f := fun s => Real.exp (α * s) * z s 1) h0
      ((by fun_prop : Continuous fun s => Real.exp (α * s)).continuousOn.mul (cy t ht h0))
      (fun s hs => (by simpa using ((hasDerivAt_id s).const_mul α).exp :
        HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * s) * α) s).mul
          (hy s (hsub t ht h0 (Ioo_subset_Icc_self hs))))
      (fun s hs => by
        have hsI := hsub t ht h0 (Ioo_subset_Icc_self hs)
        have h1 := mul_pos (hpos s hsI).1 (hw s hsI)
        have h2 := mul_pos (mul_pos (Real.exp_pos (α * s)) hα) h1
        linarith)
    simp only [hz0, mul_zero, Real.exp_zero, one_mul] at this
    have h3 : Real.exp (-α * T) * Real.exp (α * t) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have := mul_le_mul_of_nonneg_left (hltT t ht h0).le hα.le
      linarith
    calc p 1 * Real.exp (-α * T) ≤ Real.exp (α * t) * z t 1 * Real.exp (-α * T) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = z t 1 * (Real.exp (-α * T) * Real.exp (α * t)) := by ring
      _ ≤ z t 1 * 1 := mul_le_mul_of_nonneg_left h3 (hpos t ht).2.le
      _ = z t 1 := mul_one _
  set L := M2 ^ γ with hL
  have hM20 : 0 < M2 := by positivity
  have hL0 : 0 < L := Real.rpow_pos_of_pos hM20 _
  have b4 : ∀ t ∈ I, 0 ≤ t → p 0 * Real.exp (-L * T) ≤ z t 0 := by
    intro t ht h0
    have := le_of_deriv (f := fun s => Real.exp (L * s) * z s 0) h0
      ((by fun_prop : Continuous fun s => Real.exp (L * s)).continuousOn.mul (cx t ht h0))
      (fun s hs => (by simpa using ((hasDerivAt_id s).const_mul L).exp :
        HasDerivAt (fun s => Real.exp (L * s)) (Real.exp (L * s) * L) s).mul
          (hx s (hsub t ht h0 (Ioo_subset_Icc_self hs))))
      (fun s hs => by
        have hsI := hsub t ht h0 (Ioo_subset_Icc_self hs)
        have h1 : z s 1 ^ γ ≤ L :=
          Real.rpow_le_rpow (hpos s hsI).2.le (b2 s hsI hs.1.le) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (hpos s hsI).1.le
        have h3 := mul_nonneg (Real.exp_pos (L * s)).le
          (show 0 ≤ L * z s 0 + (1 - z s 0 * z s 1 ^ γ) by linarith)
        linarith)
    simp only [hz0, mul_zero, Real.exp_zero, one_mul] at this
    have h3 : Real.exp (-L * T) * Real.exp (L * t) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have := mul_le_mul_of_nonneg_left (hltT t ht h0).le hL0.le
      linarith
    calc p 0 * Real.exp (-L * T) ≤ Real.exp (L * t) * z t 0 * Real.exp (-L * T) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = z t 0 * (Real.exp (-L * T) * Real.exp (L * t)) := by ring
      _ ≤ z t 0 * 1 := mul_le_mul_of_nonneg_left h3 (hpos t ht).1.le
      _ = z t 0 := mul_one _
  obtain ⟨⟨c, hcI, hc⟩, -⟩ := hexit (Icc 0 T ×ˢ {q : Plane |
      q 0 ∈ Icc (p 0 * Real.exp (-L * T)) (p 0 + T) ∧ q 1 ∈ Icc (p 1 * Real.exp (-α * T)) M2})
    (isCompact_Icc.prod (plane_box _ _ _ _)) (by
      rintro ⟨t, q⟩ ⟨-, hq1, hq2⟩
      exact ⟨mem_univ _, lt_of_lt_of_le (by positivity) hq1.1,
        lt_of_lt_of_le (by positivity) hq2.1⟩)
  have hmI : max c 0 ∈ I := by
    rcases max_choice c 0 with h | h <;> rw [h] <;> assumption
  have hm0 : 0 ≤ max c 0 := le_max_right _ _
  exact hc _ hmI (le_max_left _ _) ⟨⟨hm0, (hltT _ hmI hm0).le⟩,
    ⟨b4 _ hmI hm0, b1 _ hmI hm0⟩, ⟨b3 _ hmI hm0, b2 _ hmI hm0⟩⟩

/-! ### Excursions on either side of the section -/

section

/-- The conserved-type coordinate along which arcs are parametrized. -/
private noncomputable def sg (r : ℝ) (p : Plane) : ℝ := r * (p 0 - 1) + (p 1 - 1) / r

/-- The point of the section `y = 1` with coordinate `a`. -/
private noncomputable def pt (r a : ℝ) : Plane := WithLp.toLp 2 ![1 + a / r, 1]

private theorem pt_zero' (r a : ℝ) : pt r a 0 = 1 + a / r := by simp [pt]

private theorem pt_one' (r a : ℝ) : pt r a 1 = 1 := by simp [pt]

private theorem sg_pt {r : ℝ} (hr : 0 < r) (a : ℝ) : sg r (pt r a) = a := by
  rw [sg, pt_zero', pt_one']; field_simp; ring

private theorem eq_pt {r : ℝ} (hr : 0 < r) {p : Plane} (h : p 1 = 1) : p = pt r (sg r p) := by
  ext i
  fin_cases i
  · change p 0 = pt r (sg r p) 0
    rw [pt_zero', sg, h]; field_simp; ring
  · change p 1 = pt r (sg r p) 1
    rw [pt_one', h]

section Sol

variable {α γ r : ℝ} {z : ℝ → Plane}

private theorem cont_z (hz : IsForwardSolution α γ z) : ContinuousOn z (Ici 0) := fun t ht =>
  (hz.1 t ht).continuousWithinAt

private theorem cont_i (hz : IsForwardSolution α γ z) (i : Fin 2) :
    ContinuousOn (fun t => z t i) (Ici 0) := (coord_cont i).comp_continuousOn (cont_z hz)

private theorem cont_sg (r : ℝ) (hz : IsForwardSolution α γ z) :
    ContinuousOn (fun t => sg r (z t)) (Ici 0) :=
  (((cont_i hz 0).sub continuousOn_const).const_smul r).add
    (((cont_i hz 1).sub continuousOn_const).div_const r)

private theorem cont_G (hz : IsForwardSolution α γ z) : ContinuousOn (fun t => G γ (z t 1))
    (Ici 0) :=
  (G_cont γ (s := Ioi 0) fun _ hy => hy).comp (cont_i hz 1) fun t ht => (hz.2 t ht).2

private theorem cont_Ph (r : ℝ) (hz : IsForwardSolution α γ z) :
    ContinuousOn (fun t => Ph γ r (z t 1)) (Ici 0) :=
  (Ph_cont γ r (s := Ioi 0) fun _ hy => hy).comp (cont_i hz 1) fun t ht => (hz.2 t ht).2

private theorem field_y {p : Plane} (hp : Positive p) :
    selkovField (r ^ 2) γ p 1 = -(r * p 1 ^ γ * (Ph γ r (p 1) - sg r p)) := by
  have h0 := hp.2
  rw [field_one, Ph, sg]
  have h1 : p 1 ^ γ = p 1 * p 1 ^ (γ - 1) := by
    rw [Real.rpow_sub_one h0.ne']; field_simp
  have h2 : p 1 ^ (1 - γ) * p 1 ^ (γ - 1) = 1 := by
    rw [← Real.rpow_add h0]; simp
  rw [h1]
  have : -(r * (p 1 * p 1 ^ (γ - 1)) * ((p 1 - 1) / r + r * (p 1 ^ (1 - γ) - 1) -
      (r * (p 0 - 1) + (p 1 - 1) / r))) = r ^ 2 * p 1 * (p 0 * p 1 ^ (γ - 1) -
      p 1 ^ (1 - γ) * p 1 ^ (γ - 1)) := by ring
  rw [this, h2]

private theorem sol_x (hz : IsForwardSolution α γ z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => z t 0) (1 - z t 0 * z t 1 ^ γ) t := by
  have := (comp_deriv (hz.1 t ht.le) 0).hasDerivAt (Ici_mem_nhds ht)
  rwa [field_zero] at this

private theorem sol_y (hz : IsForwardSolution (r ^ 2) γ z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => z t 1) (-(r * z t 1 ^ γ * (Ph γ r (z t 1) - sg r (z t)))) t := by
  have := (comp_deriv (hz.1 t ht.le) 1).hasDerivAt (Ici_mem_nhds ht)
  rwa [field_y (hz.2 t ht.le)] at this

private theorem sol_sg (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => sg r (z t)) (r * (1 - z t 1)) t := by
  have h0 := (hz.2 t ht.le).2
  have h2 : z t 1 ^ (1 - γ) * z t 1 ^ γ = z t 1 := by
    rw [← Real.rpow_add h0]; simp
  refine ((((sol_x hz ht).sub_const 1).const_mul r).add
    (((sol_y hz ht).sub_const 1).div_const r)).congr_deriv ?_
  have e : Ph γ r (z t 1) - sg r (z t) = r * (z t 1 ^ (1 - γ) - z t 0) := by
    rw [Ph, sg]; ring
  rw [e]
  have : r * (1 - z t 0 * z t 1 ^ γ) + -(r * z t 1 ^ γ * (r * (z t 1 ^ (1 - γ) - z t 0))) / r =
      r * (1 - z t 1 ^ (1 - γ) * z t 1 ^ γ) := by field_simp; ring
  rw [this, h2]

private theorem sol_G (hz : IsForwardSolution (r ^ 2) γ z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => G γ (z t 1))
      (r * (1 - z t 1) * (Ph γ r (z t 1) - sg r (z t))) t := by
  have h0 := (hz.2 t ht.le).2
  refine ((G_deriv γ h0).comp t (sol_y hz ht)).congr_deriv ?_
  have := rpow_neg_mul (γ := γ) h0
  calc (z t 1 - 1) * z t 1 ^ (-γ) * -(r * z t 1 ^ γ * (Ph γ r (z t 1) - sg r (z t)))
      = (z t 1 ^ (-γ) * z t 1 ^ γ) * (r * (1 - z t 1) * (Ph γ r (z t 1) - sg r (z t))) := by ring
    _ = _ := by rw [this, one_mul]

private theorem sol_shift (hz : IsForwardSolution α γ z) {t0 : ℝ} (h0 : 0 ≤ t0) :
    IsForwardSolution α γ (fun t => z (t0 + t)) := by
  refine ⟨fun t ht => ?_, fun t ht => hz.2 _ (add_nonneg h0 ht)⟩
  have h1 : HasDerivWithinAt (fun t => t0 + t) 1 (Ici 0) t :=
    ((hasDerivAt_id t).const_add t0).hasDerivWithinAt
  have := (hz.1 (t0 + t) (add_nonneg h0 ht)).scomp t h1 fun s hs => add_nonneg h0 hs
  rw [one_smul] at this
  exact this

private theorem first_hit {f : ℝ → ℝ} {η t1 : ℝ} (hf : ContinuousOn f (Ici 0)) (hη : 0 < η)
    (h : ∀ t ∈ Ioc 0 η, 0 < f t) (ht1 : 0 < t1) (h1 : f t1 ≤ 0) :
    ∃ T, η < T ∧ T ≤ t1 ∧ f T = 0 ∧ ∀ t ∈ Ioo 0 T, 0 < f t := by
  have hηt : η < t1 := by
    by_contra hn; linarith [h t1 ⟨ht1, not_lt.1 hn⟩]
  set B : Set ℝ := Icc η t1 ∩ f ⁻¹' Iic 0
  have hc : ContinuousOn f (Icc η t1) := hf.mono fun t ht => hη.le.trans ht.1
  have hcl : IsClosed B := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : B.Nonempty := ⟨t1, ⟨hηt.le, le_rfl⟩, h1⟩
  have hbd : BddBelow B := ⟨η, fun t ht => ht.1.1⟩
  have hm := hcl.csInf_mem hne hbd
  set T := sInf B
  have hT0 : f T ≤ 0 := hm.2
  have hηT : η < T := by
    refine lt_of_le_of_ne hm.1.1 fun e => ?_
    have := h η ⟨hη, le_rfl⟩
    rw [e] at this; linarith
  have hpos : ∀ t ∈ Ioo 0 T, 0 < f t := by
    intro t ht
    rcases le_or_gt t η with h2 | h2
    · exact h t ⟨ht.1, h2⟩
    · by_contra hn
      exact absurd (csInf_le hbd ⟨⟨h2.le, ht.2.le.trans hm.1.2⟩, not_lt.1 hn⟩) (not_le.2 ht.2)
  refine ⟨T, hηT, hm.1.2, le_antisymm hT0 ?_, hpos⟩
  have hct : Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    (hf.continuousAt (Ici_mem_nhds (hη.trans hηT))).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hct ?_
  filter_upwards [Ioo_mem_nhdsLT (hη.trans hηT)] with t ht using (hpos t ht).le

private theorem pos_start {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivWithinAt f f' (Ici 0) 0) (h0 : f 0 = 0)
    (hf' : 0 < f') : ∃ η, 0 < η ∧ ∀ t ∈ Ioc 0 η, 0 < f t := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
    (hf.mono Ioi_subset_Ici_self)
  have h2 := h1.eventually (Ioi_mem_nhds hf')
  obtain ⟨η, hη, h3⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 h2
  refine ⟨η, hη, fun t ht => ?_⟩
  have h4 : 0 < slope f 0 t := h3 ht
  rw [slope_def_field, h0, sub_zero, sub_zero] at h4
  have := mul_pos h4 ht.1
  rwa [div_mul_cancel₀ _ ht.1.ne'] at this

private theorem start_y (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {a : ℝ}
    (h0 : z 0 = pt r a) :
    HasDerivWithinAt (fun t => z t 1) (r * a) (Ici 0) 0 := by
  have := comp_deriv (hz.1 0 self_mem_Ici) 1
  rw [field_y (hz.2 0 self_mem_Ici)] at this
  refine this.congr_deriv ?_
  rw [h0, sg_pt hr, pt_one', Ph_one, Real.one_rpow]; ring

private theorem start_right (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {a : ℝ} (ha : 0 < a)
    (h0 : z 0 = pt r a) : ∃ η, 0 < η ∧ ∀ t ∈ Ioc 0 η, 1 < z t 1 := by
  obtain ⟨η, hη, h⟩ := pos_start (f := fun t => z t 1 - 1) ((start_y hr hz h0).sub_const 1)
    (by simp [h0, pt_one']) (mul_pos hr ha)
  exact ⟨η, hη, fun t ht => by linarith [h t ht]⟩

private theorem start_left (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {a : ℝ} (ha : a < 0)
    (h0 : z 0 = pt r a) : ∃ η, 0 < η ∧ ∀ t ∈ Ioc 0 η, z t 1 < 1 := by
  obtain ⟨η, hη, h⟩ := pos_start (f := fun t => 1 - z t 1) ((start_y hr hz h0).const_sub 1)
    (by simp [h0, pt_one']) (by nlinarith)
  exact ⟨η, hη, fun t ht => by linarith [h t ht]⟩

private theorem sg_anti (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {t1 t2 : ℝ} (h1 : 0 ≤ t1)
    (h12 : t1 ≤ t2) (hy : ∀ t ∈ Ioo t1 t2, 1 ≤ z t 1) : sg r (z t2) ≤ sg r (z t1) := by
  have := le_of_deriv (f := fun t => -sg r (z t)) h12
    ((cont_sg r hz).mono fun t (ht : t ∈ Icc t1 t2) => h1.trans ht.1).neg
    (fun t ht => (sol_sg hr hz (h1.trans_lt ht.1)).neg) (fun t ht => by nlinarith [hy t ht])
  linarith

private theorem sg_mono (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {t1 t2 : ℝ} (h1 : 0 ≤ t1)
    (h12 : t1 ≤ t2) (hy : ∀ t ∈ Ioo t1 t2, z t 1 ≤ 1) : sg r (z t1) ≤ sg r (z t2) :=
  le_of_deriv (f := fun t => sg r (z t)) h12
    ((cont_sg r hz).mono fun t ht => h1.trans ht.1)
    (fun t ht => (sol_sg hr hz (h1.trans_lt ht.1))) (fun t ht => by nlinarith [hy t ht])

private theorem sg_lower (hr : 0 < r) {p : Plane} (hp : Positive p) (h : 1 ≤ p 1) :
    -r ≤ sg r p := by
  have h1 : 0 ≤ (p 1 - 1) / r := div_nonneg (by linarith) hr.le
  have h2 := mul_pos hr hp.1
  rw [sg]; linarith

private theorem Hc_max {C : ℝ} (hC : 0 < C) (s : ℝ) : Hc C s ≤ Hc C 0 := by
  rcases le_total 0 s with h | h
  · exact Hc_anti hC le_rfl h
  · exact le_of_deriv (f := Hc C) h
      (fun s _ => (Hc_deriv hC s).continuousAt.continuousWithinAt)
      (fun s _ => Hc_deriv hC s) (fun s hs => by
        have := mul_nonneg (neg_nonneg.2 hs.2.le) (Real.exp_pos (-C * s)).le
        linarith)

/-- The constant used in the weighted balance on the right. -/
private noncomputable def CC (γ r s : ℝ) : ℝ := γ * (1 + r * (s + r)) ^ (γ - 1) / r

private theorem right_Q (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (hz : IsForwardSolution (r ^ 2) γ z) {T : ℝ} (hT : 0 ≤ T) (hy : ∀ t ∈ Icc 0 T, 1 ≤ z t 1) :
    0 < CC γ r (sg r (z 0)) ∧ Real.exp (-CC γ r (sg r (z 0)) * sg r (z 0)) * G γ (z 0 1) -
      Hc (CC γ r (sg r (z 0))) (sg r (z 0)) ≤
      Real.exp (-CC γ r (sg r (z 0)) * sg r (z T)) * G γ (z T 1) -
      Hc (CC γ r (sg r (z 0))) (sg r (z T)) := by
  have hs0 := sg_lower hr (hz.2 0 self_mem_Ici) (hy 0 ⟨le_rfl, hT⟩)
  have hM0 : 0 < 1 + r * (sg r (z 0) + r) := by
    have := mul_nonneg hr.le (show 0 ≤ sg r (z 0) + r by linarith)
    linarith
  have hC : 0 < CC γ r (sg r (z 0)) := by
    have := Real.rpow_pos_of_pos hM0 (γ - 1)
    unfold CC; positivity
  refine ⟨hC, ?_⟩
  set C := CC γ r (sg r (z 0)) with hCd
  have hyM : ∀ t ∈ Icc 0 T, z t 1 ≤ 1 + r * (sg r (z 0) + r) := by
    intro t ht
    have h1 := sg_anti hr hz le_rfl ht.1 fun u hu => hy u ⟨hu.1.le, hu.2.le.trans ht.2⟩
    have h2 := mul_pos hr (hz.2 t ht.1).1
    have h3 : (z t 1 - 1) / r ≤ sg r (z 0) + r := by
      have : sg r (z t) = r * (z t 0 - 1) + (z t 1 - 1) / r := rfl
      linarith
    rw [div_le_iff₀ hr] at h3
    linarith
  refine le_of_deriv (f := fun t => Real.exp (-C * sg r (z t)) * G γ (z t 1) - Hc C (sg r (z t)))
    (f' := fun t => Real.exp (-C * sg r (z t)) * (r * (1 - z t 1)) *
      (Ph γ r (z t 1) - C * G γ (z t 1))) hT ?_ ?_ ?_
  · have hsub : Icc 0 T ⊆ Ici 0 := fun t ht => ht.1
    refine ContinuousOn.sub (ContinuousOn.mul ?_ ((cont_G hz).mono hsub)) ?_
    · exact Real.continuous_exp.comp_continuousOn (((cont_sg r hz).mono hsub).const_smul (-C))
    · exact (continuous_iff_continuousAt.2 fun s => (Hc_deriv hC s).continuousAt).comp_continuousOn
        ((cont_sg r hz).mono hsub)
  · intro t ht
    have h1 := sol_sg hr hz ht.1
    have h2 : HasDerivAt (fun t => Real.exp (-C * sg r (z t)))
      (Real.exp (-C * sg r (z t)) * (-C * (r * (1 - z t 1)))) t := (h1.const_mul (-C)).exp
    refine ((h2.mul (sol_G hz ht.1)).sub ((Hc_deriv hC _).comp t h1)).congr_deriv ?_
    ring
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h1 := Ph_right hγ hr hb le_rfl (hy t ht') (hyM t ht')
    rw [G_one, Ph_one, sub_zero, sub_zero] at h1
    have h2 : Ph γ r (z t 1) - C * G γ (z t 1) ≤ 0 := by
      rw [hCd, CC]; linarith
    have h3 : r * (1 - z t 1) ≤ 0 := by nlinarith [hy t ht']
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h3) h2

private theorem right_hits (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (hz : IsForwardSolution (r ^ 2) γ z) (h0 : 1 < z 0 1) : ∃ t, 0 < t ∧ z t 1 ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hy : ∀ t, 0 ≤ t → 1 < z t 1 := by
    intro t ht
    rcases ht.eq_or_lt with h | h
    · rw [← h]; exact h0
    · exact hcon t h
  have hC := (right_Q hγ hr hb hz le_rfl fun t ht => (hy t ht.1).le).1
  have hQ := fun T (hT : 0 ≤ T) => (right_Q hγ hr hb hz hT fun t ht => (hy t ht.1).le).2
  set C := CC γ r (sg r (z 0)) with hCd
  set s0 := sg r (z 0) with hs0
  have hanti : ∀ t1 t2, 0 ≤ t1 → t1 ≤ t2 → sg r (z t2) ≤ sg r (z t1) := fun t1 t2 h1 h2 =>
    sg_anti hr hz h1 h2 fun t ht => (hy t (h1.trans ht.1.le)).le
  set g0 := Real.exp (-C * s0) * G γ (z 0 1) with hg0
  have hg0p : 0 < g0 := mul_pos (Real.exp_pos _) (G_pos_right h0)
  -- arbitrarily late times close to the section
  have late : ∀ ε, 0 < ε → ∀ T0, 0 ≤ T0 → ∃ t, T0 ≤ t ∧ z t 1 < 1 + ε := by
    intro ε hε T0 hT0
    by_contra hn
    push Not at hn
    set τ := (sg r (z T0) + r + 1) / (r * ε) with hτ
    have hrε : 0 < r * ε := mul_pos hr hε
    have hτ0 : 0 ≤ τ := div_nonneg
      (by linarith [sg_lower hr (hz.2 T0 hT0) (hy T0 hT0).le]) hrε.le
    have := le_of_deriv (f := fun t => -sg r (z t) - r * ε * t)
      (f' := fun t => -(r * (1 - z t 1)) - r * ε) (show T0 ≤ T0 + τ by linarith)
      (((cont_sg r hz).mono fun t (ht : t ∈ Icc T0 (T0 + τ)) => hT0.trans ht.1).neg.sub
        (by fun_prop))
      (fun t ht => ((sol_sg hr hz (hT0.trans_lt ht.1)).neg).sub
        (by simpa using (hasDerivAt_id t).const_mul (r * ε)))
      (fun t ht => by nlinarith [hn t ht.1.le])
    have h1 : r * ε * τ = sg r (z T0) + r + 1 := by rw [hτ]; field_simp
    have h2 := sg_lower hr (hz.2 (T0 + τ) (by simp only [mem_Ici]; linarith))
      (hy _ (by linarith)).le
    linarith
  -- a neighbourhood of zero where the balance stays positive
  have hcH : ContinuousAt (Hc C) 0 := (Hc_deriv hC 0).continuousAt
  obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1 hcH (g0 / 2) (by linarith)
  have low : ∀ t, 0 ≤ t → -(ν / 2) ≤ sg r (z t) →
      Real.exp (-C * (ν / 2)) * (g0 / 2) ≤ G γ (z t 1) := by
    intro t ht hst
    have h1 := hQ t ht
    have h2 : Hc C s0 - g0 / 2 ≤ Hc C (sg r (z t)) := by
      rcases le_total 0 (sg r (z t)) with h | h
      · have := Hc_anti hC h (hanti 0 t le_rfl ht)
        linarith
      · have h3 := hν' (x := sg r (z t)) (by rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
                                             constructor <;> linarith)
        rw [Real.dist_eq, abs_lt] at h3
        linarith [Hc_max hC s0]
    have h3 : g0 / 2 ≤ Real.exp (-C * sg r (z t)) * G γ (z t 1) := by linarith
    have h4 : Real.exp (-C * sg r (z t)) ≤ Real.exp (C * (ν / 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h5 : g0 / 2 ≤ Real.exp (C * (ν / 2)) * G γ (z t 1) :=
      h3.trans (mul_le_mul_of_nonneg_right h4 (G_nonneg_right (hy t ht).le))
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-C * (ν / 2))).le
    have h7 : Real.exp (-C * (ν / 2)) * Real.exp (C * (ν / 2)) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rw [← mul_assoc, h7, one_mul] at h6
    exact h6
  set m := Real.exp (-C * (ν / 2)) * (g0 / 2) with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨ε1, hε1, hG⟩ := Metric.continuousAt_iff.1 (G_deriv γ one_pos).continuousAt m hm0
  obtain ⟨t1, ht1, hyt1⟩ := late ε1 hε1 0 le_rfl
  have hs1 : sg r (z t1) < -(ν / 2) := by
    by_contra hn
    have h1 := low t1 ht1 (not_lt.1 hn)
    have h2 := hG (x := z t1 1) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy t1 ht1])
    rw [G_one, Real.dist_eq, abs_lt] at h2
    linarith
  obtain ⟨ε2, hε2, hP⟩ := Metric.continuousAt_iff.1 (Ph_deriv γ r one_pos).continuousAt (ν / 4)
    (by linarith)
  obtain ⟨t2, ht2, hyt2⟩ := late (ε2 / 2) (by linarith) t1 ht1
  have ht20 : 0 ≤ t2 := ht1.trans ht2
  have hV : ∀ t, t2 ≤ t → z t 1 ≤ 1 + ε2 / 2 → ν / 4 ≤ Ph γ r (z t 1) - sg r (z t) := by
    intro t ht hyt
    have h1 := hP (x := z t 1) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy t (ht20.trans ht)])
    rw [Ph_one, Real.dist_eq, abs_lt] at h1
    linarith [hanti t1 t ht1 (ht2.trans ht)]
  have hdec : ∀ t, t2 ≤ t → z t 1 ≤ 1 + ε2 / 2 →
      -(r * z t 1 ^ γ * (Ph γ r (z t 1) - sg r (z t))) ≤ -(r * (ν / 4)) := by
    intro t ht hyt
    have h1 := hV t ht hyt
    have h2 : 1 ≤ z t 1 ^ γ := Real.one_le_rpow (hy t (ht20.trans ht)).le (by linarith)
    have h3 : r * (ν / 4) ≤ r * z t 1 ^ γ * (Ph γ r (z t 1) - sg r (z t)) := by
      calc r * (ν / 4) ≤ r * z t 1 ^ γ * (ν / 4) := by
            have : r * 1 ≤ r * z t 1 ^ γ := mul_le_mul_of_nonneg_left h2 hr.le
            nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hstay : ∀ t, t2 ≤ t → z t 1 ≤ 1 + ε2 / 2 := by
    intro t ht
    refine image_le_of_deriv_right_lt_deriv_boundary (a := t2) (b := t) (f := fun t => z t 1)
      (f' := fun t => -(r * z t 1 ^ γ * (Ph γ r (z t 1) - sg r (z t))))
      (B := fun _ => 1 + ε2 / 2) (B' := fun _ => 0)
      ((cont_i hz 1).mono fun u hu => ht20.trans hu.1) ?_ hyt2.le
      (fun _ => hasDerivAt_const _ _) ?_ ⟨ht, le_rfl⟩
    · intro u hu
      have h1 := comp_deriv (hz.1 u (ht20.trans hu.1)) 1
      rw [field_y (hz.2 u (ht20.trans hu.1))] at h1
      exact h1.mono (Ici_subset_Ici.2 (ht20.trans hu.1))
    · intro u hu he
      have := hdec u hu.1 he.le
      have h2 : 0 < r * (ν / 4) := by positivity
      linarith
  set τ := ε2 / (r * (ν / 4)) with hτ
  have hτ0 : 0 < τ := by positivity
  have := le_of_deriv (f := fun t => -z t 1 - r * (ν / 4) * t)
    (f' := fun t => - -(r * z t 1 ^ γ * (Ph γ r (z t 1) - sg r (z t))) - r * (ν / 4))
    (show t2 ≤ t2 + τ by linarith)
    (((cont_i hz 1).mono fun t (ht : t ∈ Icc t2 (t2 + τ)) => ht20.trans ht.1).neg.sub
      (by fun_prop))
    (fun t ht => ((sol_y hz (ht20.trans_lt ht.1)).neg).sub
      (by simpa using (hasDerivAt_id t).const_mul (r * (ν / 4))))
    (fun t ht => by linarith [hdec t ht.1.le (hstay t ht.1.le)])
  have h1 : r * (ν / 4) * τ = ε2 := by rw [hτ]; field_simp
  linarith [hy (t2 + τ) (by linarith)]

/-- Every excursion above the section returns to it, on the left of the equilibrium. -/
private theorem right_exc (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (hz : IsForwardSolution (r ^ 2) γ z) {η : ℝ} (hη : 0 < η) (h : ∀ t ∈ Ioc 0 η, 1 < z t 1) :
    ∃ T b, 0 < T ∧ b < 0 ∧ z T = pt r b ∧ ∀ t ∈ Ioo 0 T, 1 < z t 1 := by
  obtain ⟨t1, ht1, hyt1⟩ := right_hits hγ hr hb (sol_shift hz hη.le)
    (by simpa using h η ⟨hη, le_rfl⟩)
  obtain ⟨T, hT, -, hT0, hTp⟩ := first_hit (f := fun t => z t 1 - 1)
    ((cont_i hz 1).sub continuousOn_const) hη (fun t ht => by linarith [h t ht])
    (add_pos hη ht1) (by linarith)
  have hT1 : z T 1 = 1 := by linarith
  refine ⟨T, sg r (z T), hη.trans hT, ?_, eq_pt hr hT1, fun t ht => by linarith [hTp t ht]⟩
  have hz' := sol_shift hz hη.le
  have hy' : ∀ t ∈ Icc 0 (T - η), 1 ≤ z (η + t) 1 := by
    intro t ht
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1, add_sub_cancel, hT1]
    · linarith [hTp (η + t) ⟨by linarith [ht.1], by linarith⟩]
  have hQ := right_Q hγ hr hb hz' (by linarith) hy'
  have hA := sg_anti hr hz' le_rfl (show 0 ≤ T - η by linarith) fun t ht =>
    hy' t (Ioo_subset_Icc_self ht)
  simp only [add_zero, add_sub_cancel, hT1, G_one, mul_zero, zero_sub] at hQ hA
  obtain ⟨hC, hQ⟩ := hQ
  by_contra hn
  have h1 := Hc_anti hC (not_lt.1 hn) hA
  have h2 := mul_pos (Real.exp_pos (-CC γ r (sg r (z η)) * sg r (z η)))
    (G_pos_right (γ := γ) (h η ⟨hη, le_rfl⟩))
  linarith

/-- An excursion below the section either never returns, or returns on the right. -/
private theorem left_exc (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (hz : IsForwardSolution (r ^ 2) γ z) {η : ℝ} (hη : 0 < η) (h : ∀ t ∈ Ioc 0 η, z t 1 < 1) :
    (∀ t, 0 < t → z t 1 < 1) ∨
      ∃ T c, 0 < T ∧ 0 < c ∧ z T = pt r c ∧ ∀ t ∈ Ioo 0 T, z t 1 < 1 := by
  by_cases hcon : ∀ t, 0 < t → z t 1 < 1
  · exact Or.inl hcon
  right
  push Not at hcon
  obtain ⟨t1, ht1, hyt1⟩ := hcon
  obtain ⟨T, hT, -, hT0, hTp⟩ := first_hit (f := fun t => 1 - z t 1)
    (continuousOn_const.sub (cont_i hz 1)) hη (fun t ht => by linarith [h t ht])
    ht1 (by linarith)
  have hT1 : z T 1 = 1 := by linarith
  have hTp' : ∀ t ∈ Ioo 0 T, z t 1 < 1 := fun t ht => by linarith [hTp t ht]
  refine ⟨T, sg r (z T), hη.trans hT, ?_, eq_pt hr hT1, hTp'⟩
  have hsub : Icc η T ⊆ Ici 0 := fun t ht => hη.le.trans ht.1
  have hE := le_of_deriv (f := fun t => G γ (z t 1) + sg r (z t) ^ 2 / 2)
    (f' := fun t => r * (1 - z t 1) * Ph γ r (z t 1)) hT.le
    (((cont_G hz).mono hsub).add ((((cont_sg r hz).mono hsub).pow 2).div_const 2))
    (fun t ht => by
      have h1 := sol_sg hr hz (hη.trans ht.1)
      refine ((sol_G hz (hη.trans ht.1)).add ((h1.pow 2).div_const 2)).congr_deriv ?_
      norm_num; ring)
    (fun t ht => by
      have h1 := hTp' t ⟨hη.trans ht.1, ht.2⟩
      have h2 := Ph_pos_left hγ hr hb (hz.2 t (hη.trans ht.1).le).2 h1
      exact mul_nonneg (mul_nonneg hr.le (by linarith)) h2.le)
  have hs := sg_mono hr hz hη.le hT.le fun t ht => (hTp' t ⟨hη.trans ht.1, ht.2⟩).le
  have hG := G_pos_left (γ := γ) (hz.2 η hη.le).2 (h η ⟨hη, le_rfl⟩)
  simp only [hT1, G_one, zero_add] at hE
  by_contra hn
  nlinarith [not_lt.1 hn]

end Sol

end

/-! ### Stability of excursions -/

private theorem abs_coord_le (p q : Plane) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  have := PiLp.norm_apply_le (p - q) i
  rw [dist_eq_norm]
  simpa using this

private theorem field_y_cont (γ : ℝ) {α0 : ℝ} {p0 : Plane} (hp : Positive p0) :
    ContinuousAt (fun q : ℝ × Plane => selkovField q.1 γ q.2 1) (α0, p0) := by
  simp only [field_one]
  have c : ∀ i : Fin 2, ContinuousAt (fun q : ℝ × Plane => q.2 i) (α0, p0) := fun i =>
    ((coord_cont i).comp continuous_snd).continuousAt
  exact (continuousAt_fst.mul (c 1)).mul (((c 0).mul
    ((c 1).rpow_const (Or.inl hp.2.ne'))).sub continuousAt_const)

private theorem sign_nbhd {γ α0 e : ℝ} {p0 : Plane} (hp : Positive p0) (hα : 0 < α0) (h1 : p0 1 = 1)
    (h0 : 0 < e * (p0 0 - 1)) : ∃ ρ, 0 < ρ ∧ ∀ (α : ℝ) (p : Plane), |α - α0| < ρ →
      dist p p0 < ρ → 0 < e * selkovField α γ p 1 := by
  have hc := (field_y_cont γ (α0 := α0) hp).const_mul e
  have hv : 0 < e * selkovField α0 γ p0 1 := by
    rw [field_one, h1, Real.one_rpow, mul_one, mul_one]
    have := mul_pos hα h0
    linarith
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (Ioi_mem_nhds hv))
  refine ⟨ρ, hρ, fun α p h2 h3 => ?_⟩
  exact h (y := (α, p)) (by rw [Prod.dist_eq]; exact max_lt h2 h3)

/-- A nearby solution stays on the same side of the section. -/
private theorem near_start {γ α0 T0 e : ℝ} {z0 : ℝ → Plane} (he : |e| = 1) (hα : 0 < α0)
    (hz0 : IsForwardSolution α0 γ z0) (h1 : z0 0 1 = 1) (h0 : 0 < e * (z0 0 0 - 1))
    (hy : ∀ t ∈ Ioc 0 T0, 0 < e * (z0 t 1 - 1)) :
    ∃ ρ, 0 < ρ ∧ ∀ (α : ℝ) (z : ℝ → Plane), |α - α0| < ρ → IsForwardSolution α γ z →
      z 0 1 = 1 → (∀ t ∈ Icc 0 T0, dist (z t) (z0 t) < ρ) →
      ∀ t ∈ Ioc 0 T0, 0 < e * (z t 1 - 1) := by
  obtain ⟨ρ1, hρ1, H1⟩ := sign_nbhd (γ := γ) (hz0.2 0 self_mem_Ici) hα h1 h0
  obtain ⟨η, hη, H2⟩ := Metric.continuousWithinAt_iff.1 (cont_z hz0 0 self_mem_Ici) (ρ1 / 2)
    (by linarith)
  have hm : ∃ m, 0 < m ∧ ∀ t ∈ Icc (η / 2) T0, m ≤ e * (z0 t 1 - 1) := by
    rcases le_or_gt (η / 2) T0 with h | h
    · obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h)
        ((((cont_i hz0 1).sub continuousOn_const).const_smul e).mono
          fun t (ht : t ∈ Icc (η / 2) T0) => (show (0 : ℝ) ≤ t by linarith [ht.1]))
      exact ⟨e * (z0 u 1 - 1), hy u ⟨by linarith [hu.1], hu.2⟩, fun t ht => hmin ht⟩
    · exact ⟨1, one_pos, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 h)⟩
  obtain ⟨m, hm0, hm⟩ := hm
  refine ⟨min (ρ1 / 2) m, lt_min (by linarith) hm0, fun α z hα' hz hz1 hd t ht => ?_⟩
  rcases le_or_gt (η / 2) t with h | h
  · have h2 := (hd t ⟨ht.1.le, ht.2⟩).trans_le (min_le_right _ _)
    have h3 := (abs_coord_le (z t) (z0 t) 1).trans_lt h2
    have h4 := hm t ⟨h, ht.2⟩
    have h5 : |e * (z t 1 - z0 t 1)| < m := by rw [abs_mul, he, one_mul]; exact h3
    have h6 := (abs_lt.1 h5).1
    have h7 : e * (z t 1 - 1) = e * (z0 t 1 - 1) + e * (z t 1 - z0 t 1) := by ring
    linarith
  · have := lt_of_deriv (f := fun u => e * (z u 1 - 1)) ht.1
      ((((cont_i hz 1).sub continuousOn_const).const_smul e).mono
        fun u (hu : u ∈ Icc 0 t) => hu.1)
      (fun u hu => (((comp_deriv (hz.1 u hu.1.le) 1).hasDerivAt
        (Ici_mem_nhds hu.1)).sub_const 1).const_mul e)
      (fun u hu => by
        refine H1 α (z u) (hα'.trans_le ((min_le_left _ _).trans (by linarith))) ?_
        have h2 := (hd u ⟨hu.1.le, hu.2.le.trans ht.2⟩).trans_le (min_le_left _ _)
        have h3 := H2 (x := u) hu.1.le (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; linarith [hu.2])
        linarith [dist_triangle (z u) (z0 u) (z0 0)])
    simp only [hz1, sub_self, mul_zero] at this
    exact this

/-- The first return time to the section is stable. -/
private theorem near_ret {γ α0 T e ε : ℝ} {z0 : ℝ → Plane} (he : |e| = 1) (hα : 0 < α0)
    (hz0 : IsForwardSolution α0 γ z0) (h1 : z0 0 1 = 1) (h0 : 0 < e * (z0 0 0 - 1))
    (hT : 0 < T) (hy : ∀ t ∈ Ioo 0 T, 0 < e * (z0 t 1 - 1)) (hT1 : z0 T 1 = 1)
    (hT0 : e * (z0 T 0 - 1) < 0) (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ∀ (α : ℝ) (z : ℝ → Plane), |α - α0| < ρ → IsForwardSolution α γ z →
      z 0 1 = 1 → (∀ t ∈ Icc 0 (T + 1), dist (z t) (z0 t) < ρ) →
      ∃ T', |T' - T| < ε ∧ 0 < T' ∧ T' ≤ T + 1 ∧ z T' 1 = 1 ∧
        (∀ t ∈ Ioo 0 T', 0 < e * (z t 1 - 1)) ∧ dist (z T') (z0 T) < ε := by
  have hshift := sol_shift hz0 hT.le
  obtain ⟨η1, hη1, H1⟩ := pos_start (f := fun t => -(e * (z0 (T + t) 1 - 1)))
    ((((comp_deriv (hshift.1 0 self_mem_Ici) 1).sub_const 1).const_mul e).neg)
    (by simp [hT1]) (by
      simp only [add_zero, field_one, hT1, Real.one_rpow, mul_one]
      nlinarith)
  obtain ⟨η2, hη2, H2⟩ := Metric.continuousWithinAt_iff.1 (cont_z hz0 T hT.le) (ε / 2)
    (by linarith)
  set η := min (min (η1 / 2) (η2 / 2)) (min (min (ε / 2) (T / 2)) (1 / 2)) with hη
  have hη0 : 0 < η := by positivity
  have l1 : η ≤ η1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : η ≤ η2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : η ≤ ε / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have l4 : η ≤ T / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have l5 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hκ := H1 η ⟨hη0, by linarith⟩
  set κ := -(e * (z0 (T + η) 1 - 1)) with hκd
  obtain ⟨ρ1, hρ1, H3⟩ := near_start (T0 := T - η) he hα hz0 h1 h0
    (fun t ht => hy t ⟨ht.1, by linarith [ht.2]⟩)
  refine ⟨min ρ1 (min κ (ε / 2)), lt_min hρ1 (lt_min hκ (by linarith)),
    fun α z hα' hz hz1 hd => ?_⟩
  have m1 : min ρ1 (min κ (ε / 2)) ≤ ρ1 := min_le_left _ _
  have m2 : min ρ1 (min κ (ε / 2)) ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min ρ1 (min κ (ε / 2)) ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hst := H3 α z (hα'.trans_le m1) hz hz1
    (fun t ht => (hd t ⟨ht.1, by linarith [ht.2]⟩).trans_le m1)
  have hend : e * (z (T + η) 1 - 1) ≤ 0 := by
    have h2 := (hd (T + η) ⟨by linarith, by linarith⟩).trans_le m2
    have h3 := (abs_coord_le (z (T + η)) (z0 (T + η)) 1).trans_lt h2
    have h5 : |e * (z (T + η) 1 - z0 (T + η) 1)| < κ := by rw [abs_mul, he, one_mul]; exact h3
    have h6 := (abs_lt.1 h5).2
    have h7 : e * (z (T + η) 1 - 1) = e * (z0 (T + η) 1 - 1) +
      e * (z (T + η) 1 - z0 (T + η) 1) := by ring
    linarith
  obtain ⟨T', hT'1, hT'2, hT'3, hT'4⟩ := first_hit (f := fun t => e * (z t 1 - 1))
    (((cont_i hz 1).sub continuousOn_const).const_smul e) (show 0 < T - η by linarith) hst
    (show 0 < T + η by linarith) hend
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have habs : |T' - T| ≤ η := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨T', by linarith, by linarith, by linarith, ?_, hT'4, ?_⟩
  · rcases mul_eq_zero.1 hT'3 with h | h
    · exact absurd h he0
    · linarith
  · have h2 := (hd T' ⟨by linarith, by linarith⟩).trans_le m3
    have h3 := H2 (x := T') (show (0 : ℝ) ≤ T' by linarith) (by rw [Real.dist_eq]; linarith)
    linarith [dist_triangle (z T') (z0 T') (z0 T)]

private theorem sq_near (r0 : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ, 0 < δ ∧ ∀ r, |r - r0| < δ → |r ^ 2 - r0 ^ 2| < ρ :=
  Metric.continuousAt_iff.1 ((continuous_pow 2).continuousAt (x := r0)) ρ hρ

private theorem pt_near {r0 : ℝ} (hr : 0 < r0) (a0 : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ, 0 < δ ∧ ∀ r a, |r - r0| < δ → |a - a0| < δ → dist (pt r a) (pt r0 a0) < ρ := by
  have hc : ContinuousAt (fun q : ℝ × ℝ => pt q.1 q.2) (r0, a0) := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).continuousAt.comp ?_
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact continuousAt_const.add (continuousAt_snd.div continuousAt_fst hr.ne')
    · exact continuousAt_const
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ρ hρ
  exact ⟨δ, hδ, fun r a h1 h2 => h (x := (r, a)) (by rw [Prod.dist_eq]; exact max_lt h1 h2)⟩

private theorem sg_near {r0 : ℝ} (hr : 0 < r0) (p0 : Plane) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ, 0 < δ ∧ ∀ (r : ℝ) (p : Plane), |r - r0| < δ → dist p p0 < δ →
      |sg r p - sg r0 p0| < ρ := by
  have hc : ContinuousAt (fun q : ℝ × Plane => sg q.1 q.2) (r0, p0) := by
    have c : ∀ i : Fin 2, ContinuousAt (fun q : ℝ × Plane => q.2 i) (r0, p0) := fun i =>
      ((coord_cont i).comp continuous_snd).continuousAt
    exact (continuousAt_fst.mul ((c 0).sub continuousAt_const)).add
      (((c 1).sub continuousAt_const).div continuousAt_fst hr.ne')
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ρ hρ
  exact ⟨δ, hδ, fun r p h1 h2 => h (x := (r, p)) (by rw [Prod.dist_eq]; exact max_lt h1 h2)⟩

/-- Stability of excursions with respect to the initial point and the parameter. -/
private theorem hit_near {γ r0 T e ε : ℝ} {z0 : ℝ → Plane} (he : |e| = 1) (hr : 0 < r0)
    (hz0 : IsForwardSolution (r0 ^ 2) γ z0) (h1 : z0 0 1 = 1) (h0 : 0 < e * (z0 0 0 - 1))
    (hT : 0 < T) (hy : ∀ t ∈ Ioo 0 T, 0 < e * (z0 t 1 - 1)) (hT1 : z0 T 1 = 1)
    (hT0 : e * (z0 T 0 - 1) < 0) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (r : ℝ) (z : ℝ → Plane), |r - r0| < δ → IsForwardSolution (r ^ 2) γ z →
      dist (z 0) (z0 0) < δ → z 0 1 = 1 →
      ∃ T', |T' - T| < ε ∧ 0 < T' ∧ z T' 1 = 1 ∧ (∀ t ∈ Ioo 0 T', 0 < e * (z t 1 - 1)) ∧
        dist (z T') (z0 T) < ε ∧ ∀ t ∈ Icc 0 T', dist (z t) (z0 t) < ε := by
  obtain ⟨ρ, hρ, H⟩ := near_ret he (by positivity) hz0 h1 h0 hT hy hT1 hT0 hε
  obtain ⟨δ1, hδ1, D1⟩ := cont_dep (T := T + 1) hz0 (lt_min hρ hε)
  obtain ⟨δ2, hδ2, D2⟩ := sq_near r0 (lt_min hρ hδ1)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r z hr' hz hd hz1 => ?_⟩
  have h2 := D2 r (hr'.trans_le (min_le_right _ _))
  have h3 := D1 (r ^ 2) z (h2.trans_le (min_le_right _ _)) hz (hd.trans_le (min_le_left _ _))
  obtain ⟨T', a1, a2, a3, a4, a5, a6⟩ := H (r ^ 2) z (h2.trans_le (min_le_left _ _)) hz hz1
    fun t ht => (h3 t ht).trans_le (min_le_left _ _)
  exact ⟨T', a1, a2, a4, a5, a6, fun t ht =>
    (h3 t ⟨ht.1, ht.2.trans a3⟩).trans_le (min_le_right _ _)⟩

private theorem stay_near {γ r0 T e ε : ℝ} {z0 : ℝ → Plane} (he : |e| = 1) (hr : 0 < r0)
    (hz0 : IsForwardSolution (r0 ^ 2) γ z0) (h1 : z0 0 1 = 1) (h0 : 0 < e * (z0 0 0 - 1))
    (hy : ∀ t ∈ Ioc 0 T, 0 < e * (z0 t 1 - 1)) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (r : ℝ) (z : ℝ → Plane), |r - r0| < δ → IsForwardSolution (r ^ 2) γ z →
      dist (z 0) (z0 0) < δ → z 0 1 = 1 →
      (∀ t ∈ Ioc 0 T, 0 < e * (z t 1 - 1)) ∧ ∀ t ∈ Icc 0 T, dist (z t) (z0 t) < ε := by
  obtain ⟨ρ, hρ, H⟩ := near_start he (by positivity) hz0 h1 h0 hy
  obtain ⟨δ1, hδ1, D1⟩ := cont_dep (T := T) hz0 (lt_min hρ hε)
  obtain ⟨δ2, hδ2, D2⟩ := sq_near r0 (lt_min hρ hδ1)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r z hr' hz hd hz1 => ?_⟩
  have h2 := D2 r (hr'.trans_le (min_le_right _ _))
  have h3 := D1 (r ^ 2) z (h2.trans_le (min_le_right _ _)) hz (hd.trans_le (min_le_left _ _))
  exact ⟨H (r ^ 2) z (h2.trans_le (min_le_left _ _)) hz hz1
    fun t ht => (h3 t ht).trans_le (min_le_left _ _), fun t ht =>
    (h3 t ht).trans_le (min_le_right _ _)⟩

/-- One full turn around the equilibrium, starting and ending on the right section. -/
private structure Ret (γ r a : ℝ) (z : ℝ → Plane) (T1 b T c : ℝ) : Prop where
  sol : IsForwardSolution (r ^ 2) γ z
  ha : 0 < a
  hb : b < 0
  hc : 0 < c
  hT1 : 0 < T1
  hT : T1 < T
  z0 : z 0 = pt r a
  z1 : z T1 = pt r b
  z2 : z T = pt r c
  up : ∀ t ∈ Ioo 0 T1, 1 < z t 1
  dn : ∀ t ∈ Ioo T1 T, z t 1 < 1

/-- A turn which passes below the section and never returns. -/
private structure Esc (γ r a : ℝ) (z : ℝ → Plane) (T1 b : ℝ) : Prop where
  sol : IsForwardSolution (r ^ 2) γ z
  ha : 0 < a
  hb : b < 0
  hT1 : 0 < T1
  z0 : z 0 = pt r a
  z1 : z T1 = pt r b
  up : ∀ t ∈ Ioo 0 T1, 1 < z t 1
  dn : ∀ t, T1 < t → z t 1 < 1

private theorem pt_x_pos {r a : ℝ} (hr : 0 < r) (ha : 0 < a) : 0 < pt r a 0 - 1 := by
  rw [pt_zero']; have := div_pos ha hr; linarith

private theorem pt_x_neg {r a : ℝ} (hr : 0 < r) (ha : a < 0) : pt r a 0 - 1 < 0 := by
  rw [pt_zero']; have := div_neg_of_neg_of_pos ha hr; linarith

/-- The first half of a turn is stable. -/
private theorem right_near {γ r0 a0 b0 T1 ε : ℝ} {z0 : ℝ → Plane} (hr : 0 < r0)
    (hz0 : IsForwardSolution (r0 ^ 2) γ z0) (ha : 0 < a0) (hb : b0 < 0) (hT1 : 0 < T1)
    (h0 : z0 0 = pt r0 a0) (h1 : z0 T1 = pt r0 b0) (up : ∀ t ∈ Ioo 0 T1, 1 < z0 t 1)
    (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (r a : ℝ) (z : ℝ → Plane), |r - r0| < δ → |a - a0| < δ →
      IsForwardSolution (r ^ 2) γ z → z 0 = pt r a →
      0 < r ∧ 0 < a ∧ ∃ T' b, |T' - T1| < ε ∧ 0 < T' ∧ b < 0 ∧ z T' = pt r b ∧
        (∀ t ∈ Ioo 0 T', 1 < z t 1) ∧
        dist (z T') (z0 T1) < ε ∧ ∀ t ∈ Icc 0 T', dist (z t) (z0 t) < ε := by
  obtain ⟨δ3, hδ3, D3⟩ := sg_near hr (z0 T1) (neg_pos.2 hb)
  obtain ⟨δ1, hδ1, D1⟩ := hit_near (e := 1) (ε := min ε δ3) (by simp) hr hz0
    (by rw [h0, pt_one']) (by rw [one_mul, h0]; exact pt_x_pos hr ha) hT1
    (fun t ht => by linarith [up t ht]) (by rw [h1, pt_one'])
    (by rw [one_mul, h1]; exact pt_x_neg hr hb) (lt_min hε hδ3)
  obtain ⟨δ2, hδ2, D2⟩ := pt_near hr a0 hδ1
  refine ⟨min (min δ1 δ2) (min δ3 (min r0 a0)), by positivity, fun r a z hr' ha' hz hz0' => ?_⟩
  simp only [lt_min_iff] at hr' ha'
  have hrp : 0 < r := by linarith [(abs_lt.1 hr'.2.2.1).1]
  have hap : 0 < a := by linarith [(abs_lt.1 ha'.2.2.2).1]
  obtain ⟨T', c1, c2, c3, c4, c5, c6⟩ := D1 r z hr'.1.1 hz
    (by rw [hz0', h0]; exact D2 r a hr'.1.2 ha'.1.2) (by rw [hz0', pt_one'])
  refine ⟨hrp, hap, T', sg r (z T'), c1.trans_le (min_le_left _ _), c2, ?_, eq_pt hrp c3,
    fun t ht => by linarith [c4 t ht], c5.trans_le (min_le_left _ _),
    fun t ht => (c6 t ht).trans_le (min_le_left _ _)⟩
  have h4 := D3 r (z T') hr'.2.1 (c5.trans_le (min_le_right _ _))
  rw [h1, sg_pt hr] at h4
  linarith [(abs_lt.1 h4).2]

/-- A full turn is stable. -/
private theorem ret_near {γ r0 a0 b0 T1 T c0 ε : ℝ} {z0 : ℝ → Plane} (hr : 0 < r0)
    (h : Ret γ r0 a0 z0 T1 b0 T c0) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (r a : ℝ) (z : ℝ → Plane), |r - r0| < δ → |a - a0| < δ →
      IsForwardSolution (r ^ 2) γ z → z 0 = pt r a →
      ∃ T1' b T' c, Ret γ r a z T1' b T' c ∧ |T' - T| < ε ∧ |c - c0| < ε ∧
        ∀ t ∈ Icc 0 T', ∃ t', 0 ≤ t' ∧ dist (z t) (z0 t') < ε := by
  have hs := sol_shift h.sol h.hT1.le
  obtain ⟨δ3, hδ3, D3⟩ := sg_near hr (z0 T) (lt_min hε h.hc)
  obtain ⟨δ1, hδ1, D1⟩ := hit_near (e := -1) (T := T - T1) (ε := min (ε / 2) δ3) (by simp) hr hs
    (by simp only [add_zero, h.z1, pt_one'])
    (by simp only [add_zero, h.z1]; linarith [pt_x_neg hr h.hb]) (sub_pos.2 h.hT)
    (fun t ht => by linarith [h.dn (T1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩])
    (by simp only [add_sub_cancel, h.z2, pt_one'])
    (by simp only [add_sub_cancel, h.z2]; linarith [pt_x_pos hr h.hc])
    (lt_min (by linarith) hδ3)
  obtain ⟨δ2, hδ2, D2⟩ := right_near hr h.sol h.ha h.hb h.hT1 h.z0 h.z1 h.up
    (lt_min (half_pos hε) hδ1)
  refine ⟨min δ1 (min δ2 δ3), by positivity, fun r a z hr' ha' hz hz0' => ?_⟩
  simp only [lt_min_iff] at hr' ha'
  obtain ⟨hrp, hap, T1', b, a1, a2, a3, a4, a5, a6, a7⟩ := D2 r a z hr'.2.1 ha'.2.1 hz hz0'
  simp only [lt_min_iff] at a1 a6 a7
  obtain ⟨S, c1, c2, c3, c4, c5, c6⟩ := D1 r (fun t => z (T1' + t)) hr'.1 (sol_shift hz a2.le)
    (by simpa using a6.2) (by simp only [add_zero, a4, pt_one'])
  simp only [lt_min_iff, add_sub_cancel] at c1 c5 c6
  have h4 := D3 r (z (T1' + S)) hr'.2.2 c5.2
  rw [h.z2, sg_pt hr, lt_min_iff] at h4
  refine ⟨T1', b, T1' + S, sg r (z (T1' + S)), ⟨hz, hap, a3, ?_, a2, by linarith, hz0', a4,
    eq_pt hrp c3, a5, fun t ht => ?_⟩, ?_, h4.1, fun t ht => ?_⟩
  · linarith [(abs_lt.1 h4.2).1]
  · have := c4 (t - T1') ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [add_sub_cancel] at this
    linarith
  · have h5 : T1' + S - T = (T1' - T1) + (S - (T - T1)) := by ring
    rw [h5]
    exact (abs_add_le _ _).trans_lt (by linarith [a1.1, c1.1])
  · rcases le_total t T1' with h5 | h5
    · exact ⟨t, ht.1, by linarith [(a7 t ⟨ht.1, h5⟩).1]⟩
    · refine ⟨T1 + (t - T1'), by linarith [h.hT1], ?_⟩
      have := (c6 (t - T1') ⟨by linarith, by linarith [ht.2]⟩).1
      simp only [add_sub_cancel] at this
      linarith

/-- Passing below the section for a long time is stable. -/
private theorem esc_near {γ r0 a0 b0 T1 T ε : ℝ} {z0 : ℝ → Plane} (hr : 0 < r0)
    (h : Esc γ r0 a0 z0 T1 b0) (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ δ, 0 < δ ∧ ∀ (r a : ℝ) (z : ℝ → Plane), |r - r0| < δ → |a - a0| < δ →
      IsForwardSolution (r ^ 2) γ z → z 0 = pt r a →
      0 < r ∧ 0 < a ∧ ∃ T1' b, 0 < T1' ∧ b < 0 ∧ z T1' = pt r b ∧ (∀ t ∈ Ioo 0 T1', 1 < z t 1) ∧
        (∀ t ∈ Ioc 0 T, z (T1' + t) 1 < 1) ∧ dist (z (T1' + T)) (z0 (T1 + T)) < ε := by
  have hs := sol_shift h.sol h.hT1.le
  obtain ⟨δ1, hδ1, D1⟩ := stay_near (e := -1) (T := T) (ε := ε) (by simp) hr hs
    (by simp only [add_zero, h.z1, pt_one'])
    (by simp only [add_zero, h.z1]; linarith [pt_x_neg hr h.hb])
    (fun t ht => by linarith [h.dn (T1 + t) (by linarith [ht.1])]) hε
  obtain ⟨δ2, hδ2, D2⟩ := right_near hr h.sol h.ha h.hb h.hT1 h.z0 h.z1 h.up hδ1
  refine ⟨min δ1 δ2, by positivity, fun r a z hr' ha' hz hz0' => ?_⟩
  simp only [lt_min_iff] at hr' ha'
  obtain ⟨hrp, hap, T1', b, a1, a2, a3, a4, a5, a6, a7⟩ := D2 r a z hr'.2 ha'.2 hz hz0'
  obtain ⟨c1, c2⟩ := D1 r (fun t => z (T1' + t)) hr'.1 (sol_shift hz a2.le)
    (by simpa using a6) (by simp only [add_zero, a4, pt_one'])
  exact ⟨hrp, hap, T1', b, a2, a3, a4, a5, fun t ht => by linarith [c1 t ht],
    c2 T ⟨hT, le_rfl⟩⟩

/-! ### Trajectories as arcs -/

section

open MathlibExt.Analysis.ODE

/-- Reparametrization of a trajectory by an increasing coordinate. -/
private theorem half_of_time {φ s w ψ V : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hs : ContinuousOn s (Icc p q)) (hw : ContinuousOn w (Icc p q))
    (hψ : ContinuousOn ψ (Icc p q)) (hφ : ∀ t ∈ Icc p q, φ (w t) = ψ t)
    (hds : ∀ t ∈ Ioo p q, HasDerivAt s (V t) t) (hV : ∀ t ∈ Ioo p q, 0 < V t)
    (hdw : ∀ t ∈ Ioo p q, HasDerivAt w (V t * (ψ t - s t)) t)
    (hdψ : ∀ t ∈ Ioo p q, ∃ d, HasDerivAt ψ (d * (ψ t - s t)) t)
    (h0 : w p = 0) (hpos : ∀ t ∈ Ioo p q, 0 < w t) :
    ∃ Z, Half φ (s p) (s q) Z ∧ (∀ t ∈ Icc p q, Z (s t) = w t) ∧
      ∀ u ∈ Icc (s p) (s q), ∃ t ∈ Icc p q, s t = u := by
  have hm := strictMono_of_deriv hs hds hV
  have him := image_Icc_of_strictMono hpq.le hs hm
  set T := Function.invFunOn s (Icc p q) with hTdef
  have hT : ∀ t ∈ Icc p q, T (s t) = t := fun t ht => hm.injOn.leftInvOn_invFunOn ht
  have hTc := inv_continuousOn hpq.le hs hm
  have hsurj : ∀ u ∈ Icc (s p) (s q), ∃ t ∈ Icc p q, s t = u := by
    intro u hu
    rw [← him] at hu
    obtain ⟨t, ht, e⟩ := hu
    exact ⟨t, ht, e⟩
  have hTm : MapsTo T (Icc (s p) (s q)) (Icc p q) := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := hsurj u hu
    rw [hT t ht]; exact ht
  have hsurj' : ∀ u ∈ Ioo (s p) (s q), ∃ t ∈ Ioo p q, s t = u := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := hsurj u (Ioo_subset_Icc_self hu)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact lt_irrefl _ hu.1
    · rintro rfl; exact lt_irrefl _ hu.2
  have hcomp : ∀ (F : ℝ → ℝ) (F' : ℝ) (t : ℝ), t ∈ Ioo p q → HasDerivAt F F' t →
      HasDerivAt (F ∘ T) (F' / V t) (s t) := by
    intro F F' t ht hF
    have h1 := Ioo_subset_Icc_self ht
    have := (hasDerivWithinAt_reparametrize h1 hs hm (hds t ht).hasDerivWithinAt
      hF.hasDerivWithinAt (hV t ht).ne').2
    rw [him] at this
    exact this.hasDerivAt (Icc_mem_nhds (hm ⟨le_rfl, hpq.le⟩ h1 ht.1) (hm h1 ⟨hpq.le, le_rfl⟩ ht.2))
  have hφT : ∀ u ∈ Icc (s p) (s q), φ ((w ∘ T) u) = (ψ ∘ T) u := fun u hu =>
    hφ (T u) (hTm hu)
  refine ⟨w ∘ T, ⟨hm ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq, hw.comp hTc hTm,
    (hψ.comp hTc hTm).congr hφT, ?_, ?_, ?_, ?_⟩, fun t ht => by simp [hT t ht], hsurj⟩
  · simp [hT p ⟨le_rfl, hpq.le⟩, h0]
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := hsurj' u hu
    simpa [hT t (Ioo_subset_Icc_self ht)] using hpos t ht
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := hsurj' u hu
    have h1 := Ioo_subset_Icc_self ht
    refine (hcomp w _ t ht (hdw t ht)).congr_deriv ?_
    simp only [Function.comp, hT t h1, hφ t h1]
    exact mul_div_cancel_left₀ _ (hV t ht).ne'
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := hsurj' u hu
    have h1 := Ioo_subset_Icc_self ht
    obtain ⟨d, hd⟩ := hdψ t ht
    refine ⟨d / V t, ((hcomp ψ _ t ht hd).congr_of_eventuallyEq ?_).congr_deriv ?_⟩
    · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      exact hφT v (Ioo_subset_Icc_self hv)
    · simp only [Function.comp, hT t h1, hφ t h1]
      ring

section Sol

variable {γ r : ℝ} {z : ℝ → Plane}

private theorem sol_Ph (hz : IsForwardSolution (r ^ 2) γ z) {t : ℝ} (ht : 0 < t) :
    ∃ d, HasDerivAt (fun t => Ph γ r (z t 1)) (d * (Ph γ r (z t 1) - sg r (z t))) t := by
  have h1 := (Ph_deriv γ r (hz.2 t ht.le).2).comp t (sol_y hz ht)
  refine ⟨(1 / r + r * ((1 - γ) * z t 1 ^ (-γ))) * -(r * z t 1 ^ γ), h1.congr_deriv ?_⟩
  ring

/-- The arc traced below the section. -/
private theorem lh_of_time (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {T b : ℝ} (hT : 0 < T)
    (h0 : z 0 = pt r b) (hy : ∀ t ∈ Ioo 0 T, z t 1 < 1) :
    ∃ L, LH γ r b (sg r (z T)) L ∧ ∀ t ∈ Icc 0 T, L (sg r (z t)) = G γ (z t 1) := by
  have hsub : Icc 0 T ⊆ Ici 0 := fun t ht => ht.1
  have hy1 : ∀ t ∈ Icc 0 T, z t 1 ≤ 1 := by
    intro t ht
    have hcl := (isClosed_Iic (a := (1 : ℝ)))
    have h1 : Icc 0 T = closure (Ioo 0 T) := (closure_Ioo hT.ne).symm
    have h2 : MapsTo (fun t => z t 1) (closure (Ioo 0 T)) (closure (Iic 1)) :=
      MapsTo.closure_of_continuousOn (fun t ht => (hy t ht).le)
        (by rw [← h1]; exact (cont_i hz 1).mono hsub)
    rw [h1] at ht
    simpa using h2 ht
  obtain ⟨L, h1, h2, h3⟩ := half_of_time (φ := phL γ r) (s := fun t => sg r (z t))
    (w := fun t => G γ (z t 1)) (ψ := fun t => Ph γ r (z t 1)) (V := fun t => r * (1 - z t 1)) hT
    ((cont_sg r hz).mono hsub) ((cont_G hz).mono hsub) ((cont_Ph r hz).mono hsub)
    (fun t ht => phL_G (hz.2 t ht.1).2 (hy1 t ht)) (fun t ht => sol_sg hr hz ht.1)
    (fun t ht => mul_pos hr (by linarith [hy t ht])) (fun t ht => sol_G hz ht.1)
    (fun t ht => sol_Ph hz ht.1) (by simp [h0, pt_one', G_one])
    (fun t ht => G_pos_left (hz.2 t ht.1.le).2 (hy t ht))
  simp only [h0, sg_pt hr] at h1 h3
  refine ⟨L, ⟨h1, fun u hu => ?_⟩, h2⟩
  obtain ⟨t, ht, rfl⟩ := h3 u hu
  exact ⟨z t 1, (hz.2 t ht.1).2, hy1 t ht, h2 t ht⟩

private theorem la_of_time (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {T b c : ℝ}
    (hT : 0 < T)
    (h0 : z 0 = pt r b) (hc : z T = pt r c) (hy : ∀ t ∈ Ioo 0 T, z t 1 < 1) :
    ∃ L, LA γ r b c L ∧ ∀ t ∈ Icc 0 T, L (sg r (z t)) = G γ (z t 1) := by
  obtain ⟨L, h1, h2⟩ := lh_of_time hr hz hT h0 hy
  have h3 := h2 T ⟨hT.le, le_rfl⟩
  rw [hc, sg_pt hr] at h1
  rw [hc, sg_pt hr, pt_one', G_one] at h3
  exact ⟨L, ⟨h1, h3⟩, h2⟩

/-- The arc traced above the section. -/
private theorem ra_of_time (hr : 0 < r) (hz : IsForwardSolution (r ^ 2) γ z) {T a b : ℝ}
    (hT : 0 < T)
    (h0 : z 0 = pt r a) (hb : z T = pt r b) (hy : ∀ t ∈ Ioo 0 T, 1 < z t 1) :
    ∃ R, RA γ r b a R ∧ ∀ t ∈ Icc 0 T, R (sg r (z t)) = G γ (z t 1) := by
  have hsub : MapsTo (fun t => T - t) (Icc 0 T) (Ici 0) := fun t ht => sub_nonneg.2 ht.2
  have hy1 : ∀ t ∈ Icc 0 T, 1 ≤ z (T - t) 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, sub_zero, hb, pt_one']
    · rcases ht.2.eq_or_lt with h' | h'
      · rw [h', sub_self, h0, pt_one']
      · exact (hy (T - t) ⟨by linarith, by linarith⟩).le
  have hc : ContinuousOn (fun t => T - t) (Icc 0 T) := by fun_prop
  have hd : ∀ t, HasDerivAt (fun t => T - t) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub T
  have hp : ∀ t ∈ Ioo 0 T, 0 < T - t := fun t ht => by linarith [ht.2]
  obtain ⟨R, h1, h2, h3⟩ := half_of_time (φ := phR γ r) (s := fun t => sg r (z (T - t)))
    (w := fun t => G γ (z (T - t) 1)) (ψ := fun t => Ph γ r (z (T - t) 1))
    (V := fun t => r * (z (T - t) 1 - 1)) hT
    ((cont_sg r hz).comp hc hsub) ((cont_G hz).comp hc hsub) ((cont_Ph r hz).comp hc hsub)
    (fun t ht => phR_G (hy1 t ht))
    (fun t ht => ((sol_sg hr hz (hp t ht)).comp t (hd t)).congr_deriv (by ring))
    (fun t ht => mul_pos hr (by linarith [hy (T - t) ⟨hp t ht, by linarith [ht.1]⟩]))
    (fun t ht => ((sol_G hz (hp t ht)).comp t (hd t)).congr_deriv (by ring))
    (fun t ht => by
      obtain ⟨d, h⟩ := sol_Ph hz (hp t ht)
      exact ⟨-d, (h.comp t (hd t)).congr_deriv (by ring)⟩) (by simp [hb, pt_one', G_one])
    (fun t ht => G_pos_right (hy (T - t) ⟨hp t ht, by linarith [ht.1]⟩))
  simp only [sub_zero, sub_self, h0, hb, sg_pt hr] at h1 h3
  have h4 : ∀ t ∈ Icc 0 T, R (sg r (z t)) = G γ (z t 1) := by
    intro t ht
    have := h2 (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using this
  refine ⟨R, ⟨⟨h1, ?_⟩, fun u hu => ?_⟩, h4⟩
  · have := h4 0 ⟨le_rfl, hT.le⟩
    rwa [h0, sg_pt hr, pt_one', G_one] at this
  · obtain ⟨t, ht, rfl⟩ := h3 u hu
    exact ⟨z (T - t) 1, hy1 t ht, h2 t ht⟩

/-- A trajectory which stays below the section escapes monotonically. -/
private theorem escape (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (hz : IsForwardSolution (r ^ 2) γ z) {t0 : ℝ} (ht0 : 0 ≤ t0) (hy : ∀ t, t0 < t → z t 1 < 1) :
    Tendsto (fun t => sg r (z t)) atTop atTop ∧ EscapesMonotonically z ∧
      ¬ Bornology.IsBounded (z '' Ici (0 : ℝ)) := by
  -- the product decreases
  have hV : ∀ t2, t0 < t2 → 0 ≤ Ph γ r (z t2 1) - sg r (z t2) := by
    intro t2 ht2
    by_contra hn
    have ht20 : 0 < t2 := ht0.trans_lt ht2
    have hneg := not_le.1 hn
    set v := sg r (z t2) - Ph γ r (z t2 1) with hv
    have hv0 : 0 < v := by linarith
    have hP : ∀ t, t2 ≤ t → HasDerivAt (fun t => sg r (z t) - Ph γ r (z t 1))
        ((r ^ 2 * (γ - 1) - z t 1 ^ γ) * (sg r (z t) - Ph γ r (z t 1)) + r * (1 - z t 1)) t := by
      intro t ht
      have h0 := ht20.trans_le ht
      have hp := (hz.2 t h0.le).2
      refine ((sol_sg hr hz h0).sub ((Ph_deriv γ r hp).comp t (sol_y hz h0))).congr_deriv ?_
      have huw := rpow_neg_mul (γ := γ) hp
      have : (1 / r + r * ((1 - γ) * z t 1 ^ (-γ))) *
          -(r * z t 1 ^ γ * (Ph γ r (z t 1) - sg r (z t))) =
          (z t 1 ^ γ - r ^ 2 * (γ - 1) * (z t 1 ^ (-γ) * z t 1 ^ γ)) *
            (sg r (z t) - Ph γ r (z t 1)) := by field_simp; ring
      rw [this, huw]; ring
    have hc : ∀ t, ContinuousOn (fun t => sg r (z t) - Ph γ r (z t 1)) (Icc t2 t) := fun t u hu =>
      (hP u hu.1).continuousAt.continuousWithinAt
    have hsl : ∀ t, t2 ≤ t → 0 ≤ r ^ 2 * (γ - 1) - z t 1 ^ γ ∧ 0 ≤ r * (1 - z t 1) := by
      intro t ht
      have h1 := hy t (ht2.trans_le ht)
      have h2 := (hz.2 t (ht20.trans_le ht).le).2
      have h3 : z t 1 ^ γ ≤ 1 := Real.rpow_le_one h2.le h1.le (by linarith)
      exact ⟨by linarith, mul_nonneg hr.le (by linarith)⟩
    have hpos : ∀ t, t2 ≤ t → 0 < sg r (z t) - Ph γ r (z t 1) := by
      intro t ht
      refine barrier (C := 0) (hc t) (fun u hu => hP u hu.1.le) hv0 (fun u hu hD => ?_) t
        ⟨ht, le_rfl⟩
      have := hsl u hu.1.le
      have := mul_nonneg this.1 hD.le
      linarith [(hsl u hu.1.le).2]
    have hgrow : ∀ t, t2 ≤ t → v ≤ sg r (z t) - Ph γ r (z t 1) := by
      intro t ht
      refine le_of_deriv (f := fun t => sg r (z t) - Ph γ r (z t 1)) ht (hc t)
        (fun u hu => hP u hu.1.le) (fun u hu => ?_)
      have := mul_nonneg (hsl u hu.1.le).1 (hpos u hu.1.le).le
      linarith [(hsl u hu.1.le).2]
    have hyd : ∀ t, t2 ≤ t → r * z t 1 ^ γ * v ≤
        -(r * z t 1 ^ γ * (Ph γ r (z t 1) - sg r (z t))) := by
      intro t ht
      have h1 := mul_pos hr (Real.rpow_pos_of_pos (hz.2 t (ht20.trans_le ht).le).2 γ)
      have := mul_le_mul_of_nonneg_left (hgrow t ht) h1.le
      linarith
    have hyc : ∀ t, ContinuousOn (fun t => z t 1) (Icc t2 t) := fun t =>
      (cont_i hz 1).mono fun u hu => ht20.le.trans hu.1
    have hymono : ∀ t, t2 ≤ t → z t2 1 ≤ z t 1 := by
      intro t ht
      refine le_of_deriv (f := fun t => z t 1) ht (hyc t)
        (fun u hu => sol_y hz (ht20.trans hu.1)) (fun u hu => ?_)
      have h1 := Real.rpow_pos_of_pos (hz.2 u (ht20.trans hu.1).le).2 γ
      have := hyd u hu.1.le
      have : 0 ≤ r * z u 1 ^ γ * v := by positivity
      linarith
    set c := r * z t2 1 ^ γ * v with hcd
    have hy2 := (hz.2 t2 ht20.le).2
    have hc0 : 0 < c := by
      have := Real.rpow_pos_of_pos hy2 γ
      positivity
    have := le_of_deriv (f := fun t => z t 1 - c * t) (show t2 ≤ t2 + 1 / c by
        have := div_pos one_pos hc0; linarith)
      ((hyc _).sub (by fun_prop))
      (fun u hu => (sol_y hz (ht20.trans hu.1)).sub
        (by simpa using (hasDerivAt_id u).const_mul c)) (fun u hu => by
        have h1 := hyd u hu.1.le
        have h2 : z t2 1 ^ γ ≤ z u 1 ^ γ :=
          Real.rpow_le_rpow hy2.le (hymono u hu.1.le) (by linarith)
        have h3 : c ≤ r * z u 1 ^ γ * v := by
          rw [hcd]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hr.le) hv0.le
        linarith)
    have h1 : c * (1 / c) = 1 := by field_simp
    have h2 := hy (t2 + 1 / c) (by have := div_pos one_pos hc0; linarith)
    rw [mul_add, h1] at this
    linarith
  have hx1 : ∀ t, t0 < t → z t 0 ≤ z t 1 ^ (1 - γ) := by
    intro t ht
    have h1 := hV t ht
    have e : Ph γ r (z t 1) - sg r (z t) = r * (z t 1 ^ (1 - γ) - z t 0) := by
      rw [Ph, sg]; ring
    rw [e] at h1
    have := (mul_nonneg_iff_of_pos_left hr).1 h1
    linarith
  have hanti : AntitoneOn (fun t => z t 1) (Ici t0) := by
    intro u hu w hw huw
    have := le_of_deriv (f := fun t => -z t 1) huw
      ((cont_i hz 1).mono fun s (hs : s ∈ Icc u w) => (ht0.trans hu).trans hs.1).neg
      (fun s hs => (sol_y hz (((ht0.trans hu)).trans_lt hs.1)).neg) (fun s hs => by
        have h1 := hV s (lt_of_le_of_lt hu hs.1)
        have h2 := Real.rpow_pos_of_pos (hz.2 s ((ht0.trans hu).trans hs.1.le)).2 γ
        have : 0 ≤ r * z s 1 ^ γ * (Ph γ r (z s 1) - sg r (z s)) := by positivity
        linarith)
    simp only at this ⊢
    linarith
  have hmono : MonotoneOn (fun t => z t 0) (Ici t0) := by
    intro u hu w hw huw
    refine le_of_deriv (f := fun t => z t 0) huw
      ((cont_i hz 0).mono fun s (hs : s ∈ Icc u w) => (ht0.trans hu).trans hs.1)
      (fun s hs => (sol_x hz (((ht0.trans hu)).trans_lt hs.1))) (fun s hs => ?_)
    have hst : t0 < s := lt_of_le_of_lt hu hs.1
    have hp := (hz.2 s (ht0.trans hst.le)).2
    have h1 := mul_le_mul_of_nonneg_right (hx1 s hst) (Real.rpow_pos_of_pos hp γ).le
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one] at h1
    linarith [hy s hst]
  -- the parametrizing coordinate grows linearly
  set t1 := t0 + 1 with ht1
  have hy1 := hy t1 (by linarith)
  set c := r * (1 - z t1 1) with hc
  have hc0 : 0 < c := mul_pos hr (by linarith)
  have hsg : ∀ t, t1 ≤ t → sg r (z t1) + c * (t - t1) ≤ sg r (z t) := by
    intro t ht
    have := le_of_deriv (f := fun t => sg r (z t) - c * t) ht
      (((cont_sg r hz).mono fun s (hs : s ∈ Icc t1 t) => by
        have := hs.1; simp only [mem_Ici]; linarith).sub (by fun_prop))
      (fun s hs => (sol_sg hr hz (by linarith [hs.1])).sub
        (by simpa using (hasDerivAt_id s).const_mul c)) (fun s hs => by
        have := hanti (show t1 ∈ Ici t0 by simp [ht1]) (show s ∈ Ici t0 by
          have := hs.1; simp only [mem_Ici]; linarith) hs.1.le
        simp only at this
        have := mul_le_mul_of_nonneg_left (show 1 - z t1 1 ≤ 1 - z s 1 by linarith) hr.le
        linarith)
    linarith
  have hst : Tendsto (fun t => sg r (z t)) atTop atTop := by
    have h1 : Tendsto (fun t => sg r (z t1) + c * (t - t1)) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        ((tendsto_atTop_add_const_right _ (-t1) tendsto_id).const_mul_atTop hc0)
    exact tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop t1] with t ht
                                     using hsg t ht) h1
  have hxt : Tendsto (fun t => z t 0) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ 1
      (hst.const_mul_atTop (inv_pos.2 hr)))
    filter_upwards [eventually_gt_atTop t0] with t ht
    have h1 := hy t ht
    have h2 : (z t 1 - 1) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    have h3 : sg r (z t) ≤ r * (z t 0 - 1) := by rw [sg]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hr).le
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h4
    linarith
  refine ⟨hst, ⟨⟨t0, ht0, hmono, hanti⟩, hxt, ?_⟩, fun hbd => ?_⟩
  · have h1 : Tendsto (fun t => z t 0 ^ (-(1 / (γ - 1)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (div_pos one_pos (by linarith))).comp hxt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht using (hz.2 t ht).2.le
    · filter_upwards [eventually_gt_atTop t0] with t ht
      have hp := hz.2 t (ht0.trans ht.le)
      have h2 := Real.rpow_le_rpow_of_nonpos hp.1 (hx1 t ht)
        (show -(1 / (γ - 1)) ≤ 0 by have := div_pos one_pos (sub_pos.2 hγ); linarith)
      rw [← Real.rpow_mul hp.2.le] at h2
      have : (1 - γ) * -(1 / (γ - 1)) = 1 := by
        have : γ - 1 ≠ 0 := by linarith
        field_simp; ring
      rwa [this, Real.rpow_one] at h2
  · obtain ⟨M, hM⟩ := hbd.exists_norm_le
    obtain ⟨t, ht, ht'⟩ := ((hxt.eventually_gt_atTop M).and (eventually_ge_atTop 0)).exists
    have h1 := hM (z t) ⟨t, ht', rfl⟩
    have h2 := PiLp.norm_apply_le (z t) 0
    have h3 := le_abs_self (z t 0)
    rw [Real.norm_eq_abs] at h2
    linarith

end Sol

end

/-! ### The return relation -/

/-- The return relation on the section to the right of the equilibrium. -/
private def RP (γ r a c : ℝ) : Prop := ∃ (z : ℝ → Plane) (T1 b T : ℝ), Ret γ r a z T1 b T c

private theorem pt_pos {r a : ℝ} (hr : 0 < r) (ha : 0 < a) : Positive (pt r a) := by
  constructor
  · rw [pt_zero']; have := div_pos ha hr; linarith
  · rw [pt_one']; exact one_pos

private theorem exists_sol_pt {γ r a : ℝ} (hγ : 1 < γ) (hr : 0 < r) (ha : 0 < a) :
    ∃ z : ℝ → Plane, IsForwardSolution (r ^ 2) γ z ∧ z 0 = pt r a := by
  obtain ⟨z, h1, h2⟩ := sol_exists (α := r ^ 2) (by positivity) hγ (pt_pos hr ha)
  exact ⟨z, h2, h1⟩

/-- Every solution starting on the right section makes a full turn or escapes. -/
private theorem turn {γ r a : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1))
    (hz : IsForwardSolution (r ^ 2) γ z) (h0 : z 0 = pt r a) (ha : 0 < a) :
    (∃ T1 b T c, Ret γ r a z T1 b T c) ∨ ∃ T1 b, Esc γ r a z T1 b := by
  obtain ⟨η, hη, h1⟩ := start_right hr hz ha h0
  obtain ⟨T1, b, hT1, hb0, hz1, up⟩ := right_exc hγ hr hb hz hη h1
  have hs := sol_shift hz hT1.le
  obtain ⟨η', hη', h2⟩ := start_left hr hs hb0 (by simpa using hz1)
  rcases left_exc hγ hr hb hs hη' h2 with h3 | ⟨T, c, hT, hc, h4, h5⟩
  · right
    refine ⟨T1, b, hz, ha, hb0, hT1, h0, hz1, up, fun t ht => ?_⟩
    have := h3 (t - T1) (by linarith)
    rwa [add_sub_cancel] at this
  · left
    refine ⟨T1, b, T1 + T, c, hz, ha, hb0, hc, hT1, by linarith, h0, hz1, h4, up, fun t ht => ?_⟩
    have := h5 (t - T1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [add_sub_cancel] at this

private theorem first_eq {z z' : ℝ → Plane} {T1 T1' : ℝ} (hzz : ∀ t, 0 ≤ t → z' t = z t)
    (h1 : 0 < T1)
    (h1' : 0 < T1') (e : z T1 1 = 1) (e' : z' T1' 1 = 1) (up : ∀ t ∈ Ioo 0 T1, 1 < z t 1)
    (up' : ∀ t ∈ Ioo 0 T1', 1 < z' t 1) : T1 = T1' := by
  rcases lt_trichotomy T1 T1' with h | h | h
  · have := up' T1 ⟨h1, h⟩
    rw [hzz T1 h1.le, e] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := up T1' ⟨h1', h⟩
    rw [← hzz T1' h1'.le, e'] at this; exact absurd this (lt_irrefl _)

private theorem Ret.det {γ r a : ℝ} {z z' : ℝ → Plane} {T1 b T c T1' b' T' c' : ℝ} (hr : 0 < r)
    (h : Ret γ r a z T1 b T c) (h' : Ret γ r a z' T1' b' T' c') : T = T' ∧ c = c' := by
  have hzz := sol_unique h.sol h'.sol (by rw [h.z0, h'.z0])
  have e1 := first_eq hzz h.hT1 h'.hT1 (by rw [h.z1, pt_one']) (by rw [h'.z1, pt_one']) h.up h'.up
  subst e1
  have e2 : T = T' := by
    rcases lt_trichotomy T T' with h1 | h1 | h1
    · have := h'.dn T ⟨h.hT, h1⟩
      rw [hzz T (h.hT1.trans h.hT).le, h.z2, pt_one'] at this
      exact absurd this (lt_irrefl _)
    · exact h1
    · have := h.dn T' ⟨h'.hT, h1⟩
      rw [← hzz T' (h'.hT1.trans h'.hT).le, h'.z2, pt_one'] at this
      exact absurd this (lt_irrefl _)
  subst e2
  refine ⟨rfl, ?_⟩
  have := hzz T (h.hT1.trans h.hT).le
  rw [h.z2, h'.z2] at this
  rw [← sg_pt hr c, ← sg_pt hr c', this]

private theorem Ret.not_esc {γ r a : ℝ} {z z' : ℝ → Plane} {T1 b T c T1' b' : ℝ}
    (h : Ret γ r a z T1 b T c) (h' : Esc γ r a z' T1' b') : False := by
  have hzz := sol_unique h.sol h'.sol (by rw [h.z0, h'.z0])
  have e1 := first_eq hzz h.hT1 h'.hT1 (by rw [h.z1, pt_one']) (by rw [h'.z1, pt_one']) h.up h'.up
  subst e1
  have := h'.dn T h.hT
  rw [hzz T (h.hT1.trans h.hT).le, h.z2, pt_one'] at this
  exact lt_irrefl _ this

private theorem RP.uniq {γ r a c c' : ℝ} (hr : 0 < r) (h : RP γ r a c) (h' : RP γ r a c') :
    c = c' := by
  obtain ⟨z, T1, b, T, h⟩ := h
  obtain ⟨z', T1', b', T', h'⟩ := h'
  exact (h.det hr h').2

private theorem RP.pos {γ r a c : ℝ} (h : RP γ r a c) : 0 < a ∧ 0 < c := by
  obtain ⟨z, T1, b, T, h⟩ := h
  exact ⟨h.ha, h.hc⟩

private theorem rp_or_esc {γ r a : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (ha : 0 < a) :
    (∃ c, RP γ r a c) ∨ ∃ z T1 b, Esc γ r a z T1 b := by
  obtain ⟨z, hz, h0⟩ := exists_sol_pt hγ hr ha
  rcases turn hγ hr hb hz h0 ha with ⟨T1, b, T, c, h⟩ | ⟨T1, b, h⟩
  · exact Or.inl ⟨c, z, T1, b, T, h⟩
  · exact Or.inr ⟨z, T1, b, h⟩

/-- Continuity of the return map in the point and the parameter. -/
private theorem RP.cont {γ r0 a0 c0 ε : ℝ} (hγ : 1 < γ) (hr : 0 < r0) (h : RP γ r0 a0 c0)
    (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ r a, |r - r0| < δ → |a - a0| < δ → ∃ c, RP γ r a c ∧ |c - c0| < ε := by
  obtain ⟨z0, T1, b0, T, h⟩ := h
  obtain ⟨δ, hδ, H⟩ := ret_near hr h hε
  have ha := h.ha
  refine ⟨min δ (min r0 a0), by positivity, fun r a hr' ha' => ?_⟩
  simp only [lt_min_iff] at hr' ha'
  have hrp : 0 < r := by linarith [(abs_lt.1 hr'.2.1).1]
  have hap : 0 < a := by linarith [(abs_lt.1 ha'.2.2).1]
  obtain ⟨z, hz, hz0⟩ := exists_sol_pt hγ hrp hap
  obtain ⟨T1', b, T', c, h1, -, h2, -⟩ := H r a z hr'.1 ha'.1 hz hz0
  exact ⟨c, ⟨z, T1', b, T', h1⟩, h2⟩

/-- A return close to an escaping turn passes below the section up to a prescribed time. -/
private theorem Esc.follow {γ r0 a0 T1 b0 T ε : ℝ} {z0 : ℝ → Plane} (hr : 0 < r0)
    (h : Esc γ r0 a0 z0 T1 b0) (hε : 0 < ε) (hT : 0 < T) :
    ∃ δ, 0 < δ ∧ ∀ (r a : ℝ) (z : ℝ → Plane) (T1' b T' c : ℝ), |r - r0| < δ → |a - a0| < δ →
      Ret γ r a z T1' b T' c → 0 < r ∧ T1' + T < T' ∧ dist (z (T1' + T)) (z0 (T1 + T)) < ε := by
  obtain ⟨δ, hδ, H⟩ := esc_near hr h hε hT.le
  refine ⟨δ, hδ, fun r a z T1' b T' c hr' ha' h' => ?_⟩
  obtain ⟨hrp, -, T1'', b'', c1, -, c3, c4, c5, c6⟩ := H r a z hr' ha' h'.sol h'.z0
  have e := first_eq (fun _ _ => rfl) h'.hT1 c1 (by rw [h'.z1, pt_one']) (by rw [c3, pt_one'])
    h'.up c4
  subst e
  refine ⟨hrp, ?_, c6⟩
  by_contra hn
  have := c5 (T' - T1') ⟨by linarith [h'.hT], by linarith [not_lt.1 hn]⟩
  rw [add_sub_cancel, h'.z2, pt_one'] at this
  exact lt_irrefl _ this

private theorem esc_below {γ r a T1 b : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1)) (h : Esc γ r a z T1 b) :
    Tendsto (fun t => sg r (z (T1 + t))) atTop atTop :=
  (escape hγ hr hb h.sol h.hT1.le h.dn).1.comp (tendsto_atTop_add_const_left _ T1 tendsto_id)

/-- Returns close to an escaping turn are large. -/
private theorem Esc.large {γ r0 a0 T1 b0 : ℝ} {z0 : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r0)
    (hb : 1 ≤ r0 ^ 2 * (γ - 1)) (h : Esc γ r0 a0 z0 T1 b0) (K : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ r a, |r - r0| < δ → |a - a0| < δ → ∀ c, RP γ r a c → K < c := by
  obtain ⟨T, hT, hT0⟩ := (((esc_below hγ hr hb h).eventually_gt_atTop (K + 1)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨δ1, hδ1, D1⟩ := sg_near hr (z0 (T1 + T)) one_pos
  obtain ⟨δ2, hδ2, D2⟩ := h.follow hr hδ1 hT0
  refine ⟨min δ1 δ2, by positivity, fun r a hr' ha' c hc => ?_⟩
  simp only [lt_min_iff] at hr' ha'
  obtain ⟨z, T1', b, T', h'⟩ := hc
  obtain ⟨hrp, h1, h2⟩ := D2 r a z T1' b T' c hr'.2 ha'.2 h'
  have h3 := D1 r _ hr'.1 h2
  have h4 := sg_mono hrp h'.sol (show 0 ≤ T1' + T by linarith [h'.hT1]) h1.le
    fun t ht => (h'.dn t ⟨by linarith [ht.1], ht.2⟩).le
  rw [h'.z2, sg_pt hrp] at h4
  linarith [(abs_lt.1 h3).1]

private theorem Ret.arcs {γ r a T1 b T c : ℝ} {z : ℝ → Plane} (hr : 0 < r)
    (h : Ret γ r a z T1 b T c) :
    ∃ R L, RA γ r b a R ∧ LA γ r b c L ∧
      ∀ t ∈ Icc T1 T, L (sg r (z t)) = G γ (z t 1) := by
  obtain ⟨R, hR, -⟩ := ra_of_time hr h.sol h.hT1 h.z0 h.z1 h.up
  obtain ⟨L, hL, hL'⟩ := la_of_time hr (sol_shift h.sol h.hT1.le) (sub_pos.2 h.hT)
    (by simpa using h.z1) (by simpa using h.z2)
    (fun t ht => h.dn _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨R, L, hR, hL, fun t ht => ?_⟩
  have := hL' (t - T1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using this

private theorem Esc.arcs {γ r a T1 b : ℝ} {z : ℝ → Plane} (hr : 0 < r) (h : Esc γ r a z T1 b) :
    ∃ R, RA γ r b a R ∧ ∀ T, 0 < T → ∃ L, LH γ r b (sg r (z (T1 + T))) L ∧
      ∀ t ∈ Icc 0 T, L (sg r (z (T1 + t))) = G γ (z (T1 + t) 1) := by
  obtain ⟨R, hR, -⟩ := ra_of_time hr h.sol h.hT1 h.z0 h.z1 h.up
  refine ⟨R, hR, fun T hT => ?_⟩
  exact lh_of_time hr (sol_shift h.sol h.hT1.le) hT (by simpa using h.z1)
    (fun t ht => h.dn _ (by linarith [ht.1]))

/-! ### Order properties of the return relation -/

private theorem LA.lt_of_nest {γ r1 r2 b1 c1 b2 c2 : ℝ} {L1 L2 : ℝ → ℝ} (hγ : 1 < γ) (hr : 0 < r1)
    (hb : 1 ≤ r1 ^ 2 * (γ - 1)) (h12 : r1 ≤ r2) (h1 : LH γ r1 b1 c1 L1) (h2 : LA γ r2 b2 c2 L2)
    (hbb : b2 < b1) (hc : b1 < c2) : c1 < c2 := by
  by_contra hn
  have h0 : L1 b1 < L2 b1 := by rw [h1.1.zb]; exact h2.1.1.pos b1 ⟨hbb, hc⟩
  have := (LH.nest hγ hr hb h12 h1 h2.1 (not_lt.1 hn) le_rfl hbb.le le_rfl h0 c2
    ⟨hc.le, le_rfl⟩).1
  rw [h2.2] at this
  obtain ⟨y, hy0, hy, e⟩ := h1.2 c2 ⟨hc.le, not_lt.1 hn⟩
  linarith [G_nonneg_left (γ := γ) hy0 hy]

/-- The return map is increasing in the point and the parameter. -/
private theorem RP.nest {γ r1 r2 a1 a2 c2 : ℝ} (hγ : 1 < γ) (hr : 0 < r1)
    (hb : 1 ≤ r1 ^ 2 * (γ - 1))
    (h12 : r1 ≤ r2) (ha1 : 0 < a1) (ha : a1 < a2) (h : RP γ r2 a2 c2) :
    ∃ c1, c1 < c2 ∧ RP γ r1 a1 c1 := by
  obtain ⟨z2, S2, b2, T2, h2⟩ := h
  obtain ⟨R2, L2, hR2, hL2, -⟩ := h2.arcs (hr.trans_le h12)
  rcases rp_or_esc hγ hr hb ha1 with ⟨c1, z1, S1, b1, T1, h1⟩ | ⟨z1, S1, b1, h1⟩
  · obtain ⟨R1, L1, hR1, hL1, -⟩ := h1.arcs hr
    have hbb := (RA.nest hγ hr hb h12 hR1 hR2 ha (h2.hb.trans ha1)).1
    exact ⟨c1, LA.lt_of_nest hγ hr hb h12 hL1.1 hL2 hbb (h1.hb.trans h2.hc), z1, S1, b1, T1, h1⟩
  · exfalso
    obtain ⟨R1, hR1, hL⟩ := h1.arcs hr
    have hbb := (RA.nest hγ hr hb h12 hR1 hR2 ha (h2.hb.trans ha1)).1
    obtain ⟨T, hT, hT0⟩ := (((esc_below hγ hr hb h1).eventually_gt_atTop c2).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨L1, hL1, -⟩ := hL T hT0
    exact absurd (LA.lt_of_nest hγ hr hb h12 hL1 hL2 hbb (h1.hb.trans h2.hc)) (not_lt.2 hT.le)

private theorem RP.sc {γ r a1 c1 a2 c2 : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 < r ^ 2 * (γ - 1))
    (h1 : RP γ r a1 c1) (h2 : RP γ r a2 c2) (h : c1 ≤ a1) (ha : a1 < a2) : c2 < a2 := by
  obtain ⟨z1, S1, b1, T1, h1⟩ := h1
  obtain ⟨z2, S2, b2, T2, h2⟩ := h2
  obtain ⟨R1, L1, hR1, hL1, -⟩ := h1.arcs hr
  obtain ⟨R2, L2, hR2, hL2, -⟩ := h2.arcs hr
  exact single_crossing hγ hr hb hR1 hL1 hR2 hL2 h1.hb h2.hb h1.ha h2.hc h ha

private theorem RP.low {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 < r ^ 2 * (γ - 1)) :
    ∃ δ, 0 < δ ∧ ∀ a c, a < δ → RP γ r a c → a < c := by
  obtain ⟨δ, hδ, H⟩ := exists_small hγ hr hb
  refine ⟨δ, hδ, fun a c ha h => ?_⟩
  obtain ⟨z, S, b, T, h⟩ := h
  obtain ⟨R, L, hR, hL, -⟩ := h.arcs hr
  have h1 := hL.grow hγ hr hb.le h.hb h.hc
  rcases le_or_gt b (-δ) with h2 | h2
  · linarith
  · linarith [hR.small h.hb h.ha H h2]

private theorem RP.high {γ : ℝ} (hγ : 1 < γ) :
    ∃ R, 1 ≤ R ∧ ∀ r, R ≤ r → ∀ a c, RP γ r a c → a < c := by
  obtain ⟨R, hR1, H⟩ := exists_large hγ
  refine ⟨R, hR1, fun r hr a c h => ?_⟩
  obtain ⟨hb, H⟩ := H r hr
  have hrp : 0 < r := by linarith
  obtain ⟨z, S, b, T, h⟩ := h
  obtain ⟨R', L, hR', hL, -⟩ := h.arcs hrp
  have h1 := hL.grow hγ hrp hb.le h.hb h.hc
  have h2 := hL.trap_start hγ hrp hb.le h.hc
  have hk : 0 < r * (γ - 1) := mul_pos hrp (by linarith)
  have h3 : -(2 / (r * (γ - 1))) < b := by
    have : 1 / (r * (γ - 1)) ≤ 2 / (r * (γ - 1)) := by gcongr; norm_num
    linarith
  linarith [hR'.small h.hb h.ha H h3]

private theorem RP.base {γ r a : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : r ^ 2 * (γ - 1) = 1)
    (ha : 0 < a) :
    ∃ c, c < a ∧ RP γ r a c := by
  have hC : 0 < γ / r := by positivity
  rcases rp_or_esc hγ hr hb.ge ha with ⟨c, h'⟩ | ⟨z, S, b, h⟩
  · obtain ⟨z, S, b, T, h⟩ := id h'
    obtain ⟨R, L, hR, hL, -⟩ := h.arcs hr
    refine ⟨c, ?_, h'⟩
    by_contra hn
    linarith [hR.crit hγ hr hb, hL.1.crit hγ hr hb, Hc_anti hC ha.le (not_lt.1 hn)]
  · exfalso
    obtain ⟨R, hR, hL⟩ := h.arcs hr
    have h1 := (Hc_tendsto hC).comp (esc_below hγ hr hb.ge h)
    have h2 : Hc (γ / r) b ≤ 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      obtain ⟨L, hL, -⟩ := hL T hT
      exact (hL.crit hγ hr hb).le
    have h3 := hR.crit hγ hr hb
    have h4 : 0 < Hc (γ / r) a := by unfold Hc; positivity
    linarith

/-! ### Escaping turns -/

/-- The exponential gap eventually exceeds the trapping line. -/
private theorem trap_gap {k D : ℝ} (hk : 0 < k) (hD : 0 < D) :
    ∀ᶠ s in atTop, s / k + 1 / k ^ 2 < D * Real.exp (k * s) := by
  filter_upwards [(Hc_tendsto hk).eventually (Iio_mem_nhds hD)] with s hs
  have h1 : Real.exp (-k * s) * (s / k + 1 / k ^ 2) < D := hs
  have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (k * s))
  have h3 : Real.exp (-k * s) * Real.exp (k * s) = 1 := by rw [← Real.exp_add]; simp
  calc s / k + 1 / k ^ 2 = Real.exp (-k * s) * (s / k + 1 / k ^ 2) * Real.exp (k * s) := by
        rw [mul_right_comm, h3, one_mul]
    _ < _ := h2

/-- Escaping turns persist for slightly larger points under small changes of the parameter. -/
private theorem Esc.robust {γ r0 a0 a' T1 b0 : ℝ} {z0 : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r0)
    (hb : 1 ≤ r0 ^ 2 * (γ - 1)) (h : Esc γ r0 a0 z0 T1 b0) (ha : a0 < a') :
    ∃ δ, 0 < δ ∧ ∀ r, |r - r0| < δ → 1 ≤ r ^ 2 * (γ - 1) → ∀ c, ¬ RP γ r a' c := by
  have ha' : 0 < a' := h.ha.trans ha
  rcases rp_or_esc hγ hr hb ha' with ⟨c, h'⟩ | ⟨z, S, b, h'⟩
  · obtain ⟨c1, -, z1, S1, b1, S1', h1⟩ := RP.nest hγ hr hb le_rfl h.ha ha h'
    exact (h1.not_esc h).elim
  obtain ⟨R0, hR0, hL0⟩ := h.arcs hr
  obtain ⟨R, hR, hL⟩ := h'.arcs hr
  have hbb := (RA.nest hγ hr hb le_rfl hR0 hR ha (h'.hb.trans h.ha)).1
  set k := r0 * (γ - 1) with hk
  have hk0 : 0 < k := mul_pos hr (by linarith)
  have lim0 := esc_below hγ hr hb h
  have lim := esc_below hγ hr hb h'
  -- the time at which the outer trajectory passes the starting level of the inner one
  obtain ⟨Ta, hTa, hTa0⟩ := ((lim.eventually_gt_atTop b0).and (eventually_gt_atTop 0)).exists
  have hsc : ContinuousOn (fun t => sg r0 (z (S + t))) (Icc 0 Ta) :=
    (cont_sg r0 (sol_shift h'.sol h'.hT1.le)).mono fun t ht => ht.1
  obtain ⟨tb, htb, etb⟩ := intermediate_value_Icc hTa0.le hsc
    (show b0 ∈ Icc _ _ from ⟨by simp only [add_zero, h'.z1, sg_pt hr]; exact hbb.le, hTa.le⟩)
  have etb : sg r0 (z (S + tb)) = b0 := etb
  have htb0 : 0 < tb := by
    refine lt_of_le_of_ne htb.1 fun e => ?_
    rw [← e, add_zero, h'.z1, sg_pt hr] at etb
    exact hbb.ne etb
  set D := G γ (z (S + tb) 1) with hD
  have hD0 : 0 < D := G_pos_left (h'.sol.2 _ (show (0 : ℝ) ≤ S + tb by linarith [h'.hT1])).2
    (h'.dn _ (by linarith))
  have hbig := lim.eventually (trap_gap hk0 (show 0 < D * Real.exp (-k * b0) by positivity))
  obtain ⟨T, hT, hT0, hTb⟩ := (hbig.and ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop tb).and (lim.eventually_ge_atTop (b0 + 1))))).exists
  obtain ⟨hTb, hT1⟩ := hTb
  set s := sg r0 (z (S + T)) with hs
  obtain ⟨T0', hT0', hT0''⟩ := ((lim0.eventually_ge_atTop s).and (eventually_gt_atTop 0)).exists
  obtain ⟨L0, hL0, -⟩ := hL0 T0' hT0''
  obtain ⟨L, hL, hLt⟩ := hL T hT0
  have e1 : L b0 = D := by
    have := hLt tb ⟨htb.1, hTb⟩
    rwa [etb] at this
  have hgap := (LH.nest hγ hr hb le_rfl hL0 hL hT0' le_rfl hbb.le le_rfl
    (by rw [hL0.1.zb, e1]; exact hD0) s ⟨by linarith, le_rfl⟩).2
  rw [hL0.1.zb, e1, sub_zero] at hgap
  have e2 : L s = G γ (z (S + T) 1) := hLt T ⟨hT0.le, le_rfl⟩
  have e3 : 0 ≤ L0 s := by
    obtain ⟨y, hy0, hy, e⟩ := hL0.2 s ⟨by linarith, hT0'⟩
    rw [e]; exact G_nonneg_left hy0 hy
  have e4 : D * Real.exp (r0 * (γ - 1) * (s - b0)) = D * Real.exp (-k * b0) * Real.exp (k * s) := by
    rw [mul_assoc D, ← Real.exp_add]; congr 2; rw [hk]; ring
  have habove : s / k + 1 / k ^ 2 < G γ (z (S + T) 1) := by
    rw [← e2]; rw [e4] at hgap; linarith
  -- the trapping condition is open
  have hpT := h'.sol.2 (S + T) (show (0 : ℝ) ≤ S + T by linarith [h'.hT1])
  have hct : ContinuousAt (fun q : ℝ × Plane => G γ (q.2 1) -
      (sg q.1 q.2 / (q.1 * (γ - 1)) + 1 / (q.1 * (γ - 1)) ^ 2)) (r0, z (S + T)) := by
    have c : ∀ i : Fin 2, ContinuousAt (fun q : ℝ × Plane => q.2 i) (r0, z (S + T)) := fun i =>
      ((coord_cont i).comp continuous_snd).continuousAt
    have c1 : ContinuousAt (fun q : ℝ × Plane => sg q.1 q.2) (r0, z (S + T)) :=
      (continuousAt_fst.mul ((c 0).sub continuousAt_const)).add
        (((c 1).sub continuousAt_const).div continuousAt_fst hr.ne')
    have c2 : ContinuousAt (fun q : ℝ × Plane => q.1 * (γ - 1)) (r0, z (S + T)) :=
      continuousAt_fst.mul continuousAt_const
    have c3 : ContinuousAt (fun q : ℝ × Plane => G γ (q.2 1)) (r0, z (S + T)) :=
      ContinuousAt.comp (f := fun q : ℝ × Plane => q.2 1) (g := G γ)
        (G_deriv γ hpT.2).continuousAt (c 1)
    exact c3.sub ((c1.div c2 hk0.ne').add
      (continuousAt_const.div (c2.pow 2) (by positivity)))
  have hval : 0 < G γ (z (S + T) 1) - (sg r0 (z (S + T)) / (r0 * (γ - 1)) +
      1 / (r0 * (γ - 1)) ^ 2) := by linarith
  obtain ⟨δ1, hδ1, D1⟩ := Metric.eventually_nhds_iff.1 (hct.eventually (Ioi_mem_nhds hval))
  obtain ⟨δ2, hδ2, D2⟩ := h'.follow hr hδ1 hT0
  refine ⟨min δ1 δ2, by positivity, fun r hr' hbr c hc => ?_⟩
  simp only [lt_min_iff] at hr'
  obtain ⟨w, T1', b', T', hw⟩ := hc
  obtain ⟨hrp, h1, h2⟩ := D2 r a' w T1' b' T' c hr'.2 (by simpa using hδ2) hw
  have h3 := D1 (y := (r, w (T1' + T))) (by rw [Prod.dist_eq]; exact max_lt hr'.1 h2)
  have h3 : 0 < G γ (w (T1' + T) 1) - (sg r (w (T1' + T)) / (r * (γ - 1)) +
      1 / (r * (γ - 1)) ^ 2) := h3
  obtain ⟨-, L', -, hL', hLt'⟩ := hw.arcs hrp
  have h4 := hLt' (T1' + T) ⟨by linarith, h1.le⟩
  have h5 := sg_mono hrp hw.sol hw.hT1.le (show T1' ≤ T1' + T by linarith)
    fun t ht => (hw.dn t ⟨ht.1, ht.2.trans h1⟩).le
  have h6 := sg_mono hrp hw.sol (show 0 ≤ T1' + T by linarith [hw.hT1]) h1.le
    fun t ht => (hw.dn t ⟨by linarith [ht.1], ht.2⟩).le
  rw [hw.z1, sg_pt hrp] at h5
  rw [hw.z2, sg_pt hrp] at h6
  exact hL'.trap hγ hrp hbr hw.hc ⟨h5, h6⟩ (by rw [h4]; linarith)

private theorem Ph_param_gap {γ r1 r2 y : ℝ} (hγ : 1 < γ) (h : r1 ≤ r2) (h0 : 0 < y)
    (hy : y ≤ 1) : (1 - y) * (1 / r1 - 1 / r2) ≤ Ph γ r2 y - Ph γ r1 y := by
  have h1 : 1 ≤ y ^ (1 - γ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 hy (by linarith)
  have h3 : r1 * (y ^ (1 - γ) - 1) ≤ r2 * (y ^ (1 - γ) - 1) :=
    mul_le_mul_of_nonneg_right h (by linarith)
  have h4 : (1 - y) * (1 / r1 - 1 / r2) = (y - 1) / r2 - (y - 1) / r1 := by ring
  unfold Ph; rw [h4]; linarith

/-- If all turns are expanding at one parameter, escaping turns exist at larger ones. -/
private theorem exists_esc {γ r1 r : ℝ} (hγ : 1 < γ) (hr : 0 < r1) (hb : 1 ≤ r1 ^ 2 * (γ - 1))
    (h1r : r1 < r) (H : ∀ a, 0 < a → ∃ c, a < c ∧ RP γ r1 a c) :
    ∃ a, 0 < a ∧ ∀ c, ¬ RP γ r a c := by
  by_contra hcon
  push Not at hcon
  have hrp : 0 < r := hr.trans h1r
  have hbr : 1 ≤ r ^ 2 * (γ - 1) := by
    have : r1 ^ 2 ≤ r ^ 2 := by nlinarith
    nlinarith
  obtain ⟨c0, hc0, zr, Sr, β, Tr, h0⟩ := H 1 one_pos
  obtain ⟨R0, L0, hR0, hL0, -⟩ := h0.arcs hr
  have hβ := h0.hb
  -- the reference arc is bounded below on a middle interval
  have hmid : Icc (β / 2) 0 ⊆ Icc β c0 := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : β / 2 ≤ 0))
    (hL0.1.1.cont.mono hmid)
  set m := L0 u with hm
  have hm0 : 0 < m := hL0.1.1.pos u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨ε, hε, hG⟩ := Metric.continuousAt_iff.1 (G_deriv γ one_pos).continuousAt m hm0
  set d := ε * (1 / r1 - 1 / r) with hd
  have hd0 : 0 < d := mul_pos hε (sub_pos.2 (one_div_lt_one_div_of_lt hr h1r))
  set k := r * (γ - 1) with hk
  have hk0 : 0 < k := mul_pos hrp (by linarith)
  set D := d * (-β / 2) with hD
  have hD0 : 0 < D := mul_pos hd0 (by linarith)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (trap_gap hk0 hD0)
  set a := max A 2 with ha
  have ha2 : 2 ≤ a := le_max_right _ _
  obtain ⟨c1, hc1, z1, S1, b1, T1, h1⟩ := H a (by linarith)
  obtain ⟨c2, z2, S2, b2, T2, h2⟩ := hcon (a + 1) (by linarith)
  obtain ⟨R1, L1, hR1, hL1, -⟩ := h1.arcs hr
  obtain ⟨R2, L2, hR2, hL2, -⟩ := h2.arcs hrp
  have n1 := (RA.nest hγ hr hb le_rfl hR0 hR1 (by linarith) (h1.hb.trans one_pos)).1
  have n2 := (RA.nest hγ hr hb h1r.le hR1 hR2 (by linarith) (h2.hb.trans h1.ha)).1
  have hcc := LA.lt_of_nest hγ hr hb h1r.le hL1.1 hL2 n2 (h1.hb.trans h2.hc)
  have c00 := h0.hc
  have c10 := h1.hc
  have g1 : ∀ s ∈ Icc β 0, L0 s < L1 s := fun s hs =>
    (LH.nest hγ hr hb le_rfl hL0.1 hL1.1 c00.le c10.le n1.le le_rfl
      (by rw [hL0.1.1.zb]; exact hL1.1.1.pos β ⟨n1, hβ.trans c10⟩) s hs).1
  have g2 : ∀ s ∈ Icc b1 c1, L1 s < L2 s := fun s hs =>
    (LH.nest hγ hr hb h1r.le hL1.1 hL2.1 le_rfl hcc.le n2.le le_rfl
      (by
        rw [hL1.1.1.zb]; exact hL2.1.1.pos b1 ⟨n2, h1.hb.trans h2.hc⟩) s hs).1
  have key := le_of_deriv (f := fun s => L2 s - L1 s - d * s)
    (f' := fun s => (phL γ r (L2 s) - s) - (phL γ r1 (L1 s) - s) - d)
    (show β / 2 ≤ 0 by linarith)
    (((hL2.1.1.cont.mono (Icc_subset_Icc (by linarith) (by linarith))).sub
      (hL1.1.1.cont.mono (Icc_subset_Icc (by linarith) (by linarith)))).sub (by fun_prop))
    (fun s hs => ((hL2.1.1.der s ⟨by linarith [hs.1], by linarith [hs.2]⟩).sub
      (hL1.1.1.der s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).sub
        (by simpa using (hasDerivAt_id s).const_mul d))
    (fun s hs => by
      obtain ⟨y1, hy10, hy1, e1⟩ := hL1.1.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨y2, hy20, hy2, e2⟩ := hL2.1.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have o1 := g1 s ⟨by linarith [hs.1], hs.2.le⟩
      have o2 := g2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have o3 : m ≤ L0 s := hmin (Ioo_subset_Icc_self hs)
      have hyε : ε ≤ 1 - y1 := by
        by_contra hn
        have := hG (x := y1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        rw [G_one, Real.dist_eq, abs_lt] at this
        linarith
      rw [e1, e2] at o2 ⊢
      rw [phL_G hy10 hy1, phL_G hy20 hy2]
      have hle : y2 ≤ y1 := by
        by_contra hn
        linarith [G_lt_left (γ := γ) hy10 hy2 (not_le.1 hn)]
      have o4 := Ph_left hγ hrp hbr hy20 hle hy1
      have o5 := Ph_param_gap hγ h1r.le hy10 hy1
      have o6 : d ≤ (1 - y1) * (1 / r1 - 1 / r) := mul_le_mul_of_nonneg_right hyε
        (sub_pos.2 (one_div_lt_one_div_of_lt hr h1r)).le
      have o7 := mul_pos hk0 (sub_pos.2 o2)
      linarith)
  have hD' : D ≤ L2 0 - L1 0 := by
    have := g2 (β / 2) ⟨by linarith, by linarith⟩
    rw [hD]; linarith
  have hgap := (LH.nest hγ hr hb h1r.le hL1.1 hL2.1 le_rfl hcc.le n2.le h1.hb.le
    (g2 0 ⟨h1.hb.le, c10.le⟩) c1 ⟨c10.le, le_rfl⟩).2
  rw [hL1.2, sub_zero, sub_zero] at hgap
  have hAc := hA c1 ((le_max_left _ _).trans hc1.le)
  refine hL2.trap hγ hrp hbr h2.hc (s0 := c1) ⟨by linarith, hcc.le⟩ ?_
  have := mul_le_mul_of_nonneg_right hD' (Real.exp_pos (k * c1)).le
  linarith

/-! ### The threshold -/

/-- The ordering argument that produces the threshold parameter from a return relation. -/
private theorem threshold {P : ℝ → ℝ → ℝ → Prop} {r0 : ℝ}
    (hpos : ∀ r a c, P r a c → 0 < a ∧ 0 < c)
    (huniq : ∀ r a c c', r0 ≤ r → P r a c → P r a c' → c = c')
    (hnest : ∀ r1 r2 a1 a2 c2, r0 ≤ r1 → r1 ≤ r2 → 0 < a1 → a1 < a2 → P r2 a2 c2 →
      ∃ c1, c1 < c2 ∧ P r1 a1 c1)
    (hsc : ∀ r a1 c1 a2 c2, r0 < r → P r a1 c1 → P r a2 c2 → c1 ≤ a1 → a1 < a2 → c2 < a2)
    (hcont : ∀ r a c ε, r0 ≤ r → P r a c → 0 < ε → ∃ δ, 0 < δ ∧ ∀ r' a', |r' - r| < δ →
      |a' - a| < δ → ∃ c', P r' a' c' ∧ |c' - c| < ε)
    (hnr : ∀ r a K, r0 ≤ r → 0 < a → (∀ c, ¬ P r a c) → ∃ δ, 0 < δ ∧ ∀ r' a', |r' - r| < δ →
      |a' - a| < δ → ∀ c, P r' a' c → K < c)
    (hlow : ∀ r, r0 < r → ∃ δ, 0 < δ ∧ ∀ a c, a < δ → P r a c → a < c)
    (hbase : ∀ a, 0 < a → ∃ c, c < a ∧ P r0 a c)
    (hhigh : ∃ R, ∀ r, R ≤ r → ∀ a c, P r a c → a < c)
    (hrob : ∀ r a a', r0 ≤ r → 0 < a → (∀ c, ¬ P r a c) → a < a' → ∃ δ, 0 < δ ∧ ∀ r',
      |r' - r| < δ → r0 ≤ r' → ∀ c, ¬ P r' a' c)
    (hstr : ∀ r1 r, r0 ≤ r1 → r1 < r → (∀ a, 0 < a → ∃ c, a < c ∧ P r1 a c) →
      ∃ a, 0 < a ∧ ∀ c, ¬ P r a c) :
    ∃ r1, r0 < r1 ∧ (∀ a, 0 < a → ∃ c, a < c ∧ P r1 a c) ∧
      (∀ r, r0 < r → r < r1 → (∀ a, 0 < a → ∃ c, P r a c) ∧ ∃ x, 0 < x ∧ P r x x ∧
        (∀ a c, P r a c → a < x → a < c) ∧ ∀ a c, P r a c → x < a → c < a) ∧
      ∀ r, r1 < r → (∀ a c, P r a c → a < c) ∧ ∃ a, 0 < a ∧ ∀ c, ¬ P r a c := by
  set S : Set ℝ := {r | r0 < r ∧ ∃ a c, P r a c ∧ c ≤ a} with hS
  have hne : S.Nonempty := by
    obtain ⟨c, hc, h⟩ := hbase 1 one_pos
    obtain ⟨δ, hδ, H⟩ := hcont r0 1 c (1 - c) le_rfl h (by linarith)
    obtain ⟨c', h1, h2⟩ := H (r0 + δ / 2) 1 (by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) (by simpa using hδ)
    exact ⟨r0 + δ / 2, by linarith, 1, c', h1, by linarith [(abs_lt.1 h2).2]⟩
  obtain ⟨R, hR⟩ := hhigh
  have hbdd : BddAbove S := by
    refine ⟨R, fun r hr => ?_⟩
    obtain ⟨-, a, c, h, hca⟩ := hr
    by_contra hn
    linarith [hR r (not_le.1 hn).le a c h]
  have down : ∀ r r', r ∈ S → r0 < r' → r' ≤ r → r' ∈ S := by
    intro r r' hr hr0 hrr
    obtain ⟨-, a, c, h, hca⟩ := hr
    have ha := (hpos _ _ _ h).1
    refine ⟨hr0, a, ?_⟩
    have hsmall : ∀ δ, 0 < δ → ∃ a1, 0 < a1 ∧ a1 < a ∧ |a1 - a| < δ := by
      intro δ hδ
      refine ⟨max (a / 2) (a - δ / 2), lt_max_of_lt_left (by linarith),
        max_lt (by linarith) (by linarith), ?_⟩
      rw [abs_lt]
      exact ⟨by linarith [le_max_right (a / 2) (a - δ / 2)],
        by linarith [max_lt (show a / 2 < a by linarith) (show a - δ / 2 < a by linarith)]⟩
    by_cases hex : ∃ c', P r' a c'
    · obtain ⟨c', h'⟩ := hex
      refine ⟨c', h', ?_⟩
      by_contra hn
      obtain ⟨δ, hδ, H⟩ := hcont r' a c' (c' - c) hr0.le h' (by linarith)
      obtain ⟨a1, p1, p2, p3⟩ := hsmall δ hδ
      obtain ⟨c1, q1, q2⟩ := H r' a1 (by simpa using hδ) p3
      obtain ⟨c2, s1, s2⟩ := hnest r' r a1 a c hr0.le hrr p1 p2 h
      have := huniq _ _ _ _ hr0.le q1 s2
      linarith [(abs_lt.1 q2).1]
    · push Not at hex
      obtain ⟨δ, hδ, H⟩ := hnr r' a c hr0.le ha hex
      obtain ⟨a1, p1, p2, p3⟩ := hsmall δ hδ
      obtain ⟨c2, s1, s2⟩ := hnest r' r a1 a c hr0.le hrr p1 p2 h
      linarith [H r' a1 (by simpa using hδ) p3 c2 s2]
  have total : ∀ r ∈ S, ∀ a, 0 < a → ∃ c, P r a c := by
    intro r hr a ha
    obtain ⟨hr0, a0, c0, h0, hca⟩ := hr
    by_contra hcon
    push Not at hcon
    set N : Set ℝ := {a | 0 < a ∧ ∀ c, ¬ P r a c} with hN
    have hNne : N.Nonempty := ⟨a, ha, hcon⟩
    have hNl : ∀ x ∈ N, a0 ≤ x := by
      intro x hx
      by_contra hn
      obtain ⟨c1, -, h1⟩ := hnest r r x a0 c0 hr0.le le_rfl hx.1 (not_le.1 hn) h0
      exact hx.2 c1 h1
    have hNb : BddBelow N := ⟨a0, hNl⟩
    set A := sInf N with hA
    have hA0 : a0 ≤ A := le_csInf hNne hNl
    have ha0 := (hpos _ _ _ h0).1
    have hAN : ∀ c, ¬ P r A c := by
      intro c hc
      obtain ⟨δ, hδ, H⟩ := hcont r A c 1 hr0.le hc one_pos
      obtain ⟨x, hx, hxA⟩ := exists_lt_of_csInf_lt hNne (show sInf N < A + δ by linarith)
      have hxl := csInf_le hNb hx
      obtain ⟨c', h1, -⟩ := H r x (by simpa using hδ) (by
        rw [abs_lt]; constructor <;> linarith)
      exact hx.2 c' h1
    have hlt : a0 < A := by
      refine lt_of_le_of_ne hA0 fun e => ?_
      rw [← e] at hAN; exact hAN c0 h0
    obtain ⟨δ, hδ, H⟩ := hnr r A (A + 1) hr0.le (ha0.trans hlt) hAN
    set a1 := max ((a0 + A) / 2) (A - δ / 2) with ha1
    have l1 : a0 < a1 := lt_max_of_lt_left (by linarith)
    have l2 : a1 < A := max_lt (by linarith) (by linarith)
    have l3 : A - δ / 2 ≤ a1 := le_max_right _ _
    have hnot : a1 ∉ N := fun h => absurd (csInf_le hNb h) (not_le.2 l2)
    have : ∃ c, P r a1 c := by
      by_contra hn
      push Not at hn
      exact hnot ⟨ha0.trans l1, hn⟩
    obtain ⟨c1, h1⟩ := this
    have := H r a1 (by simpa using hδ) (by rw [abs_lt]; constructor <;> linarith) c1 h1
    linarith [hsc r a0 c0 a1 c1 hr0 h0 h1 hca l1]
  set r1 := sSup S with hr1
  have hr01 : r0 < r1 := by
    obtain ⟨r, hr⟩ := hne
    exact hr.1.trans_le (le_csSup hbdd hr)
  have hnS : ∀ r, r1 ≤ r → ∀ a c, P r a c → a < c := by
    intro r hr a c h
    by_contra hn
    have hrS : r ∈ S := ⟨hr01.trans_le hr, a, c, h, not_lt.1 hn⟩
    have hre : r = r1 := le_antisymm (le_csSup hbdd hrS) hr
    subst hre
    obtain ⟨δ, hδ, H⟩ := hcont _ a c 1 hr01.le h one_pos
    obtain ⟨c', h1, -⟩ := H r1 (a + δ / 2) (by simpa using hδ) (by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have h2 := hsc _ a c _ c' hr01 h h1 (not_lt.1 hn) (by linarith)
    obtain ⟨δ', hδ', H'⟩ := hcont _ _ c' (a + δ / 2 - c') hr01.le h1 (by linarith)
    obtain ⟨c'', h3, h4⟩ := H' (r1 + δ' / 2) (a + δ / 2) (by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) (by simpa using hδ')
    have : r1 + δ' / 2 ∈ S := ⟨by linarith, _, c'', h3, by linarith [(abs_lt.1 h4).2]⟩
    linarith [le_csSup hbdd this]
  refine ⟨r1, hr01, fun a ha => ?_, fun r hr0 hr => ?_, fun r hr => ⟨hnS r hr.le, ?_⟩⟩
  · by_cases hex : ∃ c, P r1 a c
    · obtain ⟨c, h⟩ := hex
      exact ⟨c, hnS r1 le_rfl a c h, h⟩
    · push Not at hex
      obtain ⟨δ, hδ, H⟩ := hrob r1 a (a + 1) hr01.le ha hex (by linarith)
      obtain ⟨r, hr, hrl⟩ := exists_lt_of_lt_csSup hne (show r1 - δ < sSup S by linarith)
      have hru := le_csSup hbdd hr
      obtain ⟨c, h⟩ := total r hr (a + 1) (by linarith)
      exact (H r (by rw [abs_lt]; constructor <;> linarith) hr.1.le c h).elim
  · obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hne hr
    have hrS := down s r hs hr0 hrs.le
    have htot := total r hrS
    refine ⟨htot, ?_⟩
    obtain ⟨-, a0, c0, h0, hca⟩ := hrS
    have ha0 := (hpos _ _ _ h0).1
    obtain ⟨δ, hδ, hl⟩ := hlow r hr0
    choose! f hf using htot
    set al := min (δ / 2) a0 with hal
    have hal0 : 0 < al := lt_min (by linarith) ha0
    have hfc : ContinuousOn (fun a => f a - a) (Icc al a0) := by
      refine ContinuousOn.sub (fun a ha => ContinuousAt.continuousWithinAt ?_) continuousOn_id
      have hap : 0 < a := hal0.trans_le ha.1
      refine Metric.continuousAt_iff.2 fun ε hε => ?_
      obtain ⟨d, hd, H⟩ := hcont r a (f a) ε hr0.le (hf a hap) hε
      refine ⟨min d a, lt_min hd hap, fun {x} hx => ?_⟩
      rw [Real.dist_eq, lt_min_iff] at hx
      obtain ⟨c', h1, h2⟩ := H r x (by simpa using hd) hx.1
      have hxp : 0 < x := by linarith [(abs_lt.1 hx.2).1]
      rw [Real.dist_eq, huniq _ _ _ _ hr0.le (hf x hxp) h1]
      exact h2
    have e0 : f a0 = c0 := huniq _ _ _ _ hr0.le (hf a0 ha0) h0
    have e1 : al < f al := hl al _ (by linarith [min_le_left (δ / 2) a0]) (hf al hal0)
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (min_le_right _ _) hfc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [e0]; linarith, by linarith⟩)
    have hxp : 0 < x := hal0.trans_le hx.1
    have hx1 : f x = x := by simp only at hx0; linarith
    have hPx : P r x x := by
      have := hf x hxp
      rwa [hx1] at this
    refine ⟨x, hxp, hPx, fun a c h hax => ?_, fun a c h hax => hsc r x x a c hr0 hPx h le_rfl hax⟩
    by_contra hn
    exact lt_irrefl _ (hsc r a c x x hr0 h hPx (not_lt.1 hn) hax)
  · exact hstr r1 r hr01.le hr fun a ha => by
      by_cases hex : ∃ c, P r1 a c
      · obtain ⟨c, h⟩ := hex
        exact ⟨c, hnS r1 le_rfl a c h, h⟩
      · push Not at hex
        obtain ⟨δ, hδ, H⟩ := hrob r1 a (a + 1) hr01.le ha hex (by linarith)
        obtain ⟨r', hr', hrl⟩ := exists_lt_of_lt_csSup hne (show r1 - δ < sSup S by linarith)
        have hru := le_csSup hbdd hr'
        obtain ⟨c, h⟩ := total r' hr' (a + 1) (by linarith)
        exact (H r' (by rw [abs_lt]; constructor <;> linarith) hr'.1.le c h).elim

/-! ### Iterated turns -/

private theorem mono_limit {f : ℕ → ℝ} (h : Monotone f) :
    Tendsto f atTop atTop ∨ ∃ l, Tendsto f atTop (𝓝 l) := by
  by_cases hb : BddAbove (range f)
  · exact Or.inr ⟨_, tendsto_atTop_ciSup h hb⟩
  · refine Or.inl (tendsto_atTop_atTop.2 fun K => ?_)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.1 hb K
    exact ⟨n, fun m hm => hn.le.trans (h hm)⟩

/-- Every visit of the right section is followed by a full turn. -/
private def Rets (γ r : ℝ) (z : ℝ → Plane) : Prop :=
  ∀ t a, 0 ≤ t → 0 < a → z t = pt r a → ∃ T1 b T c, Ret γ r a (fun s => z (t + s)) T1 b T c

private theorem returns {γ r t0 a0 : ℝ} {z : ℝ → Plane} (H : Rets γ r z) (h0 : 0 ≤ t0) (ha : 0 < a0)
    (hz : z t0 = pt r a0) : ∃ t a : ℕ → ℝ, t 0 = t0 ∧ a 0 = a0 ∧
      (∀ n, 0 ≤ t n ∧ 0 < a n ∧ z (t n) = pt r (a n)) ∧
      ∀ n, ∃ T1 b, Ret γ r (a n) (fun s => z (t n + s)) T1 b (t (n + 1) - t n) (a (n + 1)) := by
  have step : ∀ p : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 < p.2 ∧ z p.1 = pt r p.2},
      ∃ q : {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 < p.2 ∧ z p.1 = pt r p.2}, ∃ T1 b,
        Ret γ r p.1.2 (fun s => z (p.1.1 + s)) T1 b (q.1.1 - p.1.1) q.1.2 := by
    rintro ⟨⟨t, a⟩, h1, h2, h3⟩
    obtain ⟨T1, b, T, c, h⟩ := H t a h1 h2 h3
    exact ⟨⟨(t + T, c), add_nonneg h1 (h.hT1.trans h.hT).le, h.hc, h.z2⟩, T1, b,
      by simpa using h⟩
  choose f hf using step
  refine ⟨fun n => (f^[n] ⟨(t0, a0), h0, ha, hz⟩).1.1, fun n => (f^[n] ⟨(t0, a0), h0, ha, hz⟩).1.2,
    rfl, rfl, fun n => (f^[n] ⟨(t0, a0), h0, ha, hz⟩).2, fun n => ?_⟩
  have := hf (f^[n] ⟨(t0, a0), h0, ha, hz⟩)
  simp only [Function.iterate_succ_apply']
  exact this

private theorem times_tendsto {γ r m : ℝ} {z : ℝ → Plane} {α : ℝ} (hr : 0 < r)
    (hz : IsForwardSolution α γ z)
    (hm : 0 < m) {t a : ℕ → ℝ} (h : ∀ n, 0 ≤ t n ∧ 0 < a n ∧ z (t n) = pt r (a n))
    (hR : ∀ n, ∃ T1 b, Ret γ r (a n) (fun s => z (t n + s)) T1 b (t (n + 1) - t n) (a (n + 1)))
    (hma : ∀ n, m ≤ a n) : Tendsto t atTop atTop := by
  choose T1 b hR using hR
  have hmono : Monotone t := monotone_nat_of_le_succ fun n => by
    linarith [(hR n).hT1, (hR n).hT]
  rcases mono_limit hmono with h1 | ⟨l, hl⟩
  · exact h1
  exfalso
  have hl0 : 0 ≤ l := ge_of_tendsto' hl fun n => (h n).1
  have hc : ContinuousWithinAt (fun t => z t 0) (Ici 0) l := cont_i hz 0 l hl0
  have e1 : Tendsto (fun n => z (t n) 0) atTop (𝓝 (z l 0)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => (h n).1⟩)
  have hu : Tendsto (fun n => t n + T1 n) atTop (𝓝 l) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl (hl.comp (tendsto_add_atTop_nat 1))
      (fun n => by simpa using (hR n).hT1.le) (fun n => by
        have := (hR n).hT
        change t n + T1 n ≤ t (n + 1)
        linarith)
  have e2 : Tendsto (fun n => z (t n + T1 n) 0) atTop (𝓝 (z l 0)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun n =>
      add_nonneg (h n).1 (hR n).hT1.le⟩)
  have g1 : 1 + m / r ≤ z l 0 := ge_of_tendsto' e1 fun n => by
    rw [(h n).2.2, pt_zero']
    have := div_le_div_of_nonneg_right (hma n) hr.le
    linarith
  have g2 : z l 0 ≤ 1 := le_of_tendsto' e2 fun n => by
    have h1 := (hR n).z1
    have h2 := div_neg_of_neg_of_pos (hR n).hb hr
    change z (t n + T1 n) = _ at h1
    rw [h1, pt_zero']; linarith
  linarith [div_pos hm hr]

private theorem vals_tendsto {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) (hb : 1 ≤ r ^ 2 * (γ - 1))
    (hexp : ∀ a c, RP γ r a c → a < c) {a : ℕ → ℝ} (h : ∀ n, RP γ r (a n) (a (n + 1))) :
    Tendsto a atTop atTop := by
  have hmono : Monotone a := monotone_nat_of_le_succ fun n => (hexp _ _ (h n)).le
  rcases mono_limit hmono with h1 | ⟨l, hl⟩
  · exact h1
  exfalso
  have hal : ∀ n, a n ≤ l := fun n => hmono.ge_of_tendsto hl n
  have hl0 : 0 < l := (h 0).pos.1.trans_le (hal 0)
  rcases rp_or_esc hγ hr hb hl0 with ⟨c, hc⟩ | ⟨w, T1, b, hw⟩
  · have hlc := hexp _ _ hc
    obtain ⟨δ, hδ, H⟩ := RP.cont hγ hr hc (sub_pos.2 hlc)
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hl δ hδ).exists
    obtain ⟨c', h1, h2⟩ := H r (a n) (by simpa using hδ) hn
    have h3 := h1.uniq hr (h n)
    linarith [(abs_lt.1 h2).1, hal (n + 1)]
  · obtain ⟨δ, hδ, H⟩ := hw.large hγ hr hb l
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hl δ hδ).exists
    linarith [H r (a n) (by simpa using hδ) hn _ (h n), hal (n + 1)]

private theorem near_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (h : 0 < f 0) :
    ∃ η, 0 < η ∧ ∀ t ∈ Ioc 0 η, 0 < f t := by
  obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1 (hf 0 (mem_Ici.2 le_rfl)) (f 0) h
  refine ⟨δ / 2, by linarith, fun t ht => ?_⟩
  have := H (mem_Ici.2 ht.1.le) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])
  rw [Real.dist_eq] at this
  linarith [(abs_lt.1 this).1]

/-- Every solution off the equilibrium stays below the section from some time on, or visits the
right section. -/
private theorem arrive {γ r : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1))
    (hz : IsForwardSolution (r ^ 2) γ z) (h0 : z 0 ≠ pt r 0) :
    (∃ t0, 0 ≤ t0 ∧ ∀ t, t0 < t → z t 1 < 1) ∨ ∃ t0 a, 0 ≤ t0 ∧ 0 < a ∧ z t0 = pt r a := by
  have left : ∀ w : ℝ → Plane, IsForwardSolution (r ^ 2) γ w → ∀ η, 0 < η →
      (∀ t ∈ Ioc 0 η, w t 1 < 1) → (∃ t0, 0 ≤ t0 ∧ ∀ t, t0 < t → w t 1 < 1) ∨
        ∃ t0 a, 0 ≤ t0 ∧ 0 < a ∧ w t0 = pt r a := by
    intro w hw η hη h
    rcases left_exc hγ hr hb hw hη h with h1 | ⟨T, c, hT, hc, h1, -⟩
    · exact Or.inl ⟨0, le_rfl, h1⟩
    · exact Or.inr ⟨T, c, hT.le, hc, h1⟩
  have right : ∀ η, 0 < η → (∀ t ∈ Ioc 0 η, 1 < z t 1) → (∃ t0, 0 ≤ t0 ∧ ∀ t, t0 < t → z t 1 < 1) ∨
        ∃ t0 a, 0 ≤ t0 ∧ 0 < a ∧ z t0 = pt r a := by
    intro η hη h
    obtain ⟨T, b, hT, hb0, h1, -⟩ := right_exc hγ hr hb hz hη h
    have hs := sol_shift hz hT.le
    obtain ⟨η', hη', h2⟩ := start_left hr hs hb0 (by simpa using h1)
    rcases left _ hs η' hη' h2 with ⟨t0, h3, h4⟩ | ⟨t0, a, h3, h4, h5⟩
    · refine Or.inl ⟨T + t0, by linarith, fun t ht => ?_⟩
      have := h4 (t - T) (by linarith)
      rwa [add_sub_cancel] at this
    · exact Or.inr ⟨T + t0, a, by linarith, h4, h5⟩
  rcases lt_trichotomy (z 0 1) 1 with h | h | h
  · obtain ⟨η, hη, h1⟩ := near_zero (f := fun t => 1 - z t 1)
      (continuousOn_const.sub (cont_i hz 1)) (sub_pos.2 h)
    exact left z hz η hη fun t ht => sub_pos.1 (h1 t ht)
  · have e := eq_pt hr h
    rcases lt_trichotomy (sg r (z 0)) 0 with h1 | h1 | h1
    · obtain ⟨η, hη, h2⟩ := start_left hr hz h1 e
      exact left z hz η hη h2
    · rw [h1] at e; exact absurd e h0
    · exact Or.inr ⟨0, _, le_rfl, h1, e⟩
  · obtain ⟨η, hη, h1⟩ := near_zero (f := fun t => z t 1 - 1)
      ((cont_i hz 1).sub continuousOn_const) (sub_pos.2 h)
    exact right η hη fun t ht => sub_pos.1 (h1 t ht)

private theorem rets_of_not {γ r : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1)) (hz : IsForwardSolution (r ^ 2) γ z)
    (h : ¬ ∃ t0, 0 ≤ t0 ∧ ∀ t, t0 < t → z t 1 < 1) : Rets γ r z := by
  intro t a ht ha e
  rcases turn hγ hr hb (sol_shift hz ht) (by simpa using e) ha with h1 | ⟨T1, b, h1⟩
  · exact h1
  · refine (h ⟨t + T1, by linarith [h1.hT1], fun s hs => ?_⟩).elim
    have := h1.dn (s - t) (by linarith)
    rwa [add_sub_cancel] at this

/-- If all turns are expanding, a solution visiting the right section at a positive coordinate
and returning thereafter visits it arbitrarily late and far out. -/
private theorem visits {γ r t0 a0 : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1)) (hz : IsForwardSolution (r ^ 2) γ z)
    (hexp : ∀ a c, RP γ r a c → a < c) (H : Rets γ r z) (h0 : 0 ≤ t0) (ha : 0 < a0)
    (e : z t0 = pt r a0) (T K : ℝ) : ∃ t a, 0 ≤ t ∧ T ≤ t ∧ 0 < a ∧ K < a ∧ z t = pt r a := by
  obtain ⟨t, a, -, ea, h1, h2⟩ := returns H h0 ha e
  have hrp : ∀ n, RP γ r (a n) (a (n + 1)) := fun n => by
    obtain ⟨T1, b, h⟩ := h2 n
    exact ⟨_, _, _, _, h⟩
  have hmono : Monotone a := monotone_nat_of_le_succ fun n => (hexp _ _ (hrp n)).le
  have l1 := times_tendsto hr hz ha h1 h2 fun n => ea ▸ hmono (Nat.zero_le n)
  have l2 := vals_tendsto hγ hr hb hexp hrp
  obtain ⟨n, h3, h4⟩ := ((l1.eventually_ge_atTop T).and (l2.eventually_gt_atTop K)).exists
  exact ⟨t n, a n, (h1 n).1, h3, (h1 n).2.1, h4, (h1 n).2.2⟩

/-- If all turns are expanding and some point does not return, every forward solution not
starting at the equilibrium `(1, 1)` eventually stays below `y = 1`. -/
private theorem all_escape {γ r a' : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1)) (hz : IsForwardSolution (r ^ 2) γ z)
    (hexp : ∀ a c, RP γ r a c → a < c)
    (hnest : ∀ a1 a2 c2, 0 < a1 → a1 < a2 → RP γ r a2 c2 → ∃ c1, c1 < c2 ∧ RP γ r a1 c1)
    (ha' : 0 < a') (hn : ∀ c, ¬ RP γ r a' c)
    (h0 : z 0 ≠ pt r 0) : ∃ t0, 0 ≤ t0 ∧ ∀ t, t0 < t → z t 1 < 1 := by
  by_contra hcon
  have H := rets_of_not hγ hr hb hz hcon
  rcases arrive hγ hr hb hz h0 with h | ⟨t0, a0, h1, h2, h3⟩
  · exact hcon h
  · obtain ⟨t, a, ht, -, ha, haa, e⟩ := visits hγ hr hb hz hexp H h1 h2 h3 0 a'
    obtain ⟨T1, b, T, c, h⟩ := H t a ht ha e
    obtain ⟨c1, -, h4⟩ := hnest a' a c ha' haa ⟨_, _, _, _, h⟩
    exact hn _ h4

/-! ### Unbounded oscillations -/

private theorem icc_cont {f : ℝ → ℝ} {p q : ℝ} (hf : ContinuousOn f (Ici 0)) (hp : 0 ≤ p) :
    ContinuousOn f (Icc p q) := hf.mono fun _ ht => mem_Ici.2 (hp.trans ht.1)

private theorem sol_y' {α γ : ℝ} {z : ℝ → Plane} (hz : IsForwardSolution α γ z) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (fun t => z t 1) (α * (z t 0 * z t 1 ^ γ - z t 1)) t := by
  have := (comp_deriv (hz.1 t ht.le) 1).hasDerivAt (Ici_mem_nhds ht)
  rw [field_one] at this
  refine this.congr_deriv ?_
  have h0 := (hz.2 t ht.le).2
  rw [Real.rpow_sub_one h0.ne']; field_simp

/-- A turn which starts far out reaches a high level. -/
private theorem top_large {γ r a b T1 : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r)
    (hz : IsForwardSolution (r ^ 2) γ z) (hT1 : 0 < T1) (h0 : z 0 = pt r a) (hb : b < 0)
    (h1 : z T1 = pt r b) (up : ∀ t ∈ Ioo 0 T1, 1 < z t 1) (ha : r < a) :
    ∃ t, 0 < t ∧ z t 0 = 2 ∧ 1 ≤ z t 1 ∧ a / r - 1 ≤ 2 / r ^ 2 * z t 1 ^ (γ + 1) := by
  have har : 1 < a / r := (one_lt_div hr).2 ha
  have hc : ContinuousOn (fun t => z t 0 - 2) (Ici 0) := (cont_i hz 0).sub continuousOn_const
  obtain ⟨η, hη, h2⟩ := near_zero hc (by simp only [h0, pt_zero']; linarith)
  obtain ⟨T, hT, hTT, hT0, h3⟩ := first_hit hc hη h2 hT1 (by
    simp only [h1, pt_zero']; linarith [div_neg_of_neg_of_pos hb hr])
  have hTp : 0 < T := hη.trans hT
  have hy : 1 ≤ z T 1 := by
    rcases hTT.lt_or_eq with h | h
    · exact (up T ⟨hTp, h⟩).le
    · rw [h, h1, pt_one']
  refine ⟨T, hTp, by simpa [sub_eq_zero] using hT0, hy, ?_⟩
  have hypos : ∀ t ∈ Icc 0 T, 0 < z t 1 := fun t ht => (hz.2 t ht.1).2
  have key := le_of_deriv (f := fun t => 2 / r ^ 2 * z t 1 ^ (γ + 1) + z t 0)
    (f' := fun t => 2 / r ^ 2 * (r ^ 2 * (z t 0 * z t 1 ^ γ - z t 1) * (γ + 1) *
      z t 1 ^ (γ + 1 - 1)) + (1 - z t 0 * z t 1 ^ γ)) hTp.le
    ((continuousOn_const.mul ((icc_cont (cont_i hz 1) le_rfl).rpow_const
      fun t ht => Or.inl (hypos t ht).ne')).add (icc_cont (cont_i hz 0) le_rfl))
    (fun t ht => ((((sol_y' hz ht.1).rpow_const (Or.inl (hz.2 t ht.1.le).2.ne')).const_mul _).add
      (sol_x hz ht.1)))
    (fun t ht => by
      have hx : 2 < z t 0 := by linarith [h3 t ht]
      have hy1 : 1 < z t 1 := up t ⟨ht.1, ht.2.trans_le hTT⟩
      have hA : z t 1 ≤ z t 1 ^ γ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hy1.le hγ.le
      rw [add_sub_cancel_right]
      set A := z t 1 ^ γ
      set y := z t 1
      set x := z t 0
      have e : 2 / r ^ 2 * (r ^ 2 * (x * A - y) * (γ + 1) * A) =
          2 * ((x * A - y) * ((γ + 1) * A)) := by
        field_simp
      rw [e]
      have g1 : (x - 1) * A ≤ x * A - y := by linarith
      have g2 : 0 ≤ x * A - y := le_trans (by nlinarith) g1
      have g3 : 1 ≤ (γ + 1) * A := by nlinarith
      have g4 : (x * A - y) * 1 ≤ (x * A - y) * ((γ + 1) * A) := mul_le_mul_of_nonneg_left g3 g2
      nlinarith)
  have e0 : z T 0 = 2 := by simpa [sub_eq_zero] using hT0
  simp only [h0, pt_zero', pt_one', Real.one_rpow, e0] at key
  have : 0 < 2 / r ^ 2 := by positivity
  linarith

/-- From a high level at moderate substrate, the substrate becomes small. -/
private theorem x_small {γ α ε : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hα : 0 < α)
    (hz : IsForwardSolution α γ z) (hε : 0 < ε) (h0 : z 0 0 = 2)
    (hY : Real.exp α * (1 + 4 / ε) ≤ z 0 1) : ∃ t, 0 ≤ t ∧ z t 0 < ε := by
  by_contra hcon
  push Not at hcon
  have hq : ∀ t ∈ Icc (0 : ℝ) 1, 1 + 4 / ε ≤ z t 1 := by
    intro t ht
    have := le_of_deriv (f := fun t => z t 1 * Real.exp (α * t))
      (f' := fun t => α * (z t 0 * z t 1 ^ γ - z t 1) * Real.exp (α * t) +
        z t 1 * (Real.exp (α * t) * (α * 1))) ht.1
      ((icc_cont (cont_i hz 1) le_rfl).mul (by fun_prop))
      (fun s hs => (sol_y' hz hs.1).mul (((hasDerivAt_id s).const_mul α).exp))
      (fun s hs => by
        have hp := hz.2 s hs.1.le
        have h1 : 0 < z s 1 ^ γ := Real.rpow_pos_of_pos hp.2 _
        have : α * (z s 0 * z s 1 ^ γ - z s 1) * Real.exp (α * s) +
          z s 1 * (Real.exp (α * s) * (α * 1)) = α * (z s 0 * z s 1 ^ γ) * Real.exp (α * s) := by
            ring
        rw [this]
        have := mul_pos hp.1 h1
        positivity)
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    have h2 : Real.exp (α * t) ≤ Real.exp α := Real.exp_le_exp.2 (by nlinarith [ht.2])
    have h3 := (hz.2 t ht.1).2
    have h4 : z t 1 * Real.exp (α * t) ≤ z t 1 * Real.exp α := by gcongr
    have h5 : Real.exp α * (1 + 4 / ε) ≤ Real.exp α * z t 1 := by linarith
    exact le_of_mul_le_mul_left h5 (Real.exp_pos α)
  have key := le_of_deriv (f := fun t => -z t 0 - 3 * t)
    (f' := fun t => -(1 - z t 0 * z t 1 ^ γ) - 3 * 1) zero_le_one
    ((icc_cont (cont_i hz 0) le_rfl).neg.sub (by fun_prop))
    (fun s hs => (sol_x hz hs.1).neg.sub ((hasDerivAt_id s).const_mul 3))
    (fun s hs => by
      have hx := hcon s hs.1.le
      have hy := hq s (Ioo_subset_Icc_self hs)
      have h4 : 0 < 4 / ε := by positivity
      have hy1 : 1 ≤ z s 1 := by linarith
      have hA : z s 1 ≤ z s 1 ^ γ := by
        simpa using Real.rpow_le_rpow_of_exponent_le hy1 hγ.le
      have h5 : ε * (4 / ε) = 4 := by field_simp
      have h6 : ε * (4 / ε) ≤ z s 0 * z s 1 ^ γ :=
        mul_le_mul hx (by linarith) h4.le (hε.le.trans hx)
      linarith)
  simp only [h0] at key
  linarith [(hz.2 1 zero_le_one).1]

/-- While the product stays above a level the substrate stays bounded. -/
private theorem x_bdd {γ α ε T : ℝ} {z : ℝ → Plane} (hγ : 1 < γ)
    (hz : IsForwardSolution α γ z) (hε : 0 < ε) (hT : 0 ≤ T) (h : ∀ t, T ≤ t → ε ≤ z t 1) :
    ∃ M, ∀ t, T ≤ t → z t 0 ≤ M := by
  set q := ε ^ γ with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hε _
  refine ⟨1 / q + |z T 0 - 1 / q|, fun t ht => ?_⟩
  have key := le_of_deriv (f := fun t => -((z t 0 - 1 / q) * Real.exp (q * t)))
    (f' := fun t => -((1 - z t 0 * z t 1 ^ γ) * Real.exp (q * t) +
      (z t 0 - 1 / q) * (Real.exp (q * t) * (q * 1)))) ht
    (((icc_cont (cont_i hz 0) hT).sub continuousOn_const).mul
      (by fun_prop)).neg
    (fun s hs => (((sol_x hz (hT.trans_lt hs.1)).sub_const _).mul
      (((hasDerivAt_id s).const_mul q).exp)).neg)
    (fun s hs => by
      have hp := hz.2 s (hT.trans hs.1.le)
      have h1 : q ≤ z s 1 ^ γ := Real.rpow_le_rpow hε.le (h s hs.1.le) (by linarith)
      have e : -((1 - z s 0 * z s 1 ^ γ) * Real.exp (q * s) +
        (z s 0 - 1 / q) * (Real.exp (q * s) * (q * 1))) =
          z s 0 * (z s 1 ^ γ - q) * Real.exp (q * s) := by field_simp; ring
      rw [e]
      have := hp.1
      have := sub_nonneg.2 h1
      positivity)
  have h1 : (z t 0 - 1 / q) * Real.exp (q * t) ≤ |z T 0 - 1 / q| * Real.exp (q * T) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self (z T 0 - 1 / q)) (Real.exp_pos (q * T)).le
    linarith
  have h2 : |z T 0 - 1 / q| * Real.exp (q * T) ≤ |z T 0 - 1 / q| * Real.exp (q * t) := by gcongr
  have := le_of_mul_le_mul_right (h1.trans h2) (Real.exp_pos (q * t))
  linarith

/-- If all turns are expanding, a forward solution visiting the right section at a positive
coordinate and returning thereafter oscillates without bound. -/
private theorem oscillates {γ r t0 a0 : ℝ} {z : ℝ → Plane} (hγ : 1 < γ) (hr : 0 < r)
    (hb : 1 ≤ r ^ 2 * (γ - 1)) (hz : IsForwardSolution (r ^ 2) γ z)
    (hexp : ∀ a c, RP γ r a c → a < c) (H : Rets γ r z) (h0 : 0 ≤ t0) (ha : 0 < a0)
    (e : z t0 = pt r a0) : Oscillates z := by
  have V := visits hγ hr hb hz hexp H h0 ha e
  -- high levels at late times
  have top : ∀ T M : ℝ, ∃ t, 0 ≤ t ∧ T ≤ t ∧ z t 0 = 2 ∧ M < z t 1 := by
    intro T M
    set M' := max M 1
    obtain ⟨t, a, ht, hTt, hap, hK, ez⟩ := V T (r * (2 + 2 / r ^ 2 * M' ^ (γ + 1)))
    obtain ⟨T1, b, T2, c, h⟩ := H t a ht hap ez
    have hM' : 0 < M' := lt_max_of_lt_right one_pos
    have hMp : 0 < 2 / r ^ 2 * M' ^ (γ + 1) := by positivity
    obtain ⟨s, hs, h1, h2, h3⟩ := top_large hγ hr h.sol h.hT1 h.z0 h.hb h.z1 h.up (by nlinarith)
    refine ⟨t + s, by linarith, by linarith, h1, (le_max_left M 1).trans_lt ?_⟩
    by_contra hn
    have h4 : z (t + s) 1 ^ (γ + 1) ≤ M' ^ (γ + 1) :=
      Real.rpow_le_rpow (by linarith) (not_lt.1 hn) (by linarith)
    have h5 : 2 / r ^ 2 * z (t + s) 1 ^ (γ + 1) ≤ 2 / r ^ 2 * M' ^ (γ + 1) := by gcongr
    have h6 : 2 + 2 / r ^ 2 * M' ^ (γ + 1) < a / r := (lt_div_iff₀' hr).2 hK
    linarith
  refine ⟨fun i ε hε T => ?_, fun i R T => ?_⟩
  · fin_cases i
    · obtain ⟨t, ht, hTt, h1, h2⟩ := top T (Real.exp (r ^ 2) * (1 + 4 / ε))
      obtain ⟨s, hs, h3⟩ := x_small hγ (by positivity) (sol_shift hz ht) hε (by simpa using h1)
        (by simpa using h2.le)
      exact ⟨t + s, by linarith, by linarith, h3⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨M, hM⟩ := x_bdd (T := max T 0) hγ hz hε (le_max_right _ _) fun t ht =>
        hcon t ((le_max_right _ _).trans ht) ((le_max_left _ _).trans ht)
      obtain ⟨t, a, ht, hTt, -, hK, ez⟩ := V (max T 0) (r * M)
      have h1 := hM t hTt
      rw [ez, pt_zero'] at h1
      linarith [(lt_div_iff₀' hr).2 hK]
  · fin_cases i
    · obtain ⟨t, a, ht, hTt, -, hK, ez⟩ := V T (r * R)
      refine ⟨t, ht, hTt, ?_⟩
      change R < z t 0
      rw [ez, pt_zero']
      linarith [(lt_div_iff₀' hr).2 hK]
    · obtain ⟨t, ht, hTt, -, h2⟩ := top T R
      exact ⟨t, ht, hTt, h2⟩

/-! ### The attracting closed orbit -/

private theorem exists_step {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t atTop atTop) (h0 : t 0 ≤ s) :
    ∃ n, t n ≤ s ∧ s < t (n + 1) := by
  classical
  have hex : ∃ n, s < t n := (ht.eventually_gt_atTop s).exists
  have h1 := Nat.find_spec hex
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h] at h1; linarith
  refine ⟨n, not_lt.1 (Nat.find_min hex (by omega)), hn ▸ h1⟩

/-- The data of a parameter at which the return map has an attracting fixed point. -/
private structure Att (γ r x : ℝ) : Prop where
  hγ : 1 < γ
  hr : 0 < r
  hb : 1 ≤ r ^ 2 * (γ - 1)
  tot : ∀ a, 0 < a → ∃ c, RP γ r a c
  hx : 0 < x
  fix : RP γ r x x
  lo : ∀ a c, RP γ r a c → a < x → a < c
  hi : ∀ a c, RP γ r a c → x < a → c < a

private theorem Att.lo' {γ r x a c : ℝ} (A : Att γ r x) (h : RP γ r a c) (ha : a < x) : c < x := by
  obtain ⟨c1, h1, h2⟩ := RP.nest A.hγ A.hr A.hb le_rfl h.pos.1 ha A.fix
  rwa [h.uniq A.hr h2]

private theorem Att.hi' {γ r x a c : ℝ} (A : Att γ r x) (h : RP γ r a c) (ha : x < a) : x < c := by
  obtain ⟨c1, h1, h2⟩ := RP.nest A.hγ A.hr A.hb le_rfl A.hx ha h
  rwa [A.fix.uniq A.hr h2]

private theorem Att.contr {γ r x a c : ℝ} (A : Att γ r x) (h : RP γ r a c) : |c - x| ≤ |a - x| := by
  rcases lt_trichotomy a x with h1 | h1 | h1
  · rw [abs_of_neg (by linarith [A.lo' h h1]), abs_of_neg (by linarith)]
    linarith [A.lo _ _ h h1]
  · subst h1; rw [h.uniq A.hr A.fix]
  · rw [abs_of_pos (by linarith [A.hi' h h1]), abs_of_pos (by linarith)]
    linarith [A.hi _ _ h h1]

private theorem Att.rets {γ r x : ℝ} (A : Att γ r x) {w : ℝ → Plane}
    (hw : IsForwardSolution (r ^ 2) γ w) : Rets γ r w := by
  intro t a ht ha e
  rcases turn A.hγ A.hr A.hb (sol_shift hw ht) (by simpa using e) ha with h1 | ⟨T1, b, h1⟩
  · exact h1
  · obtain ⟨c, z, T1', b', T', h2⟩ := A.tot a ha
    exact (h2.not_esc h1).elim

/-- Solutions starting on the section near the fixed point stay near the closed orbit. -/
private theorem Att.stay {γ r x T1 b T ε : ℝ} (A : Att γ r x) {z : ℝ → Plane}
    (h : Ret γ r x z T1 b T x) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ (a : ℝ) (w : ℝ → Plane), |a - x| < δ → IsForwardSolution (r ^ 2) γ w →
      w 0 = pt r a → ∀ s, 0 ≤ s → Metric.infDist (w s) (z '' Ici 0) < ε := by
  obtain ⟨δ, hδ, H⟩ := ret_near A.hr h hε
  refine ⟨min δ x, lt_min hδ A.hx, fun a0 w ha hw h0 s hs => ?_⟩
  rw [lt_min_iff] at ha
  have ha0 : 0 < a0 := by linarith [(abs_lt.1 ha.2).1]
  obtain ⟨t, a, et, ea, h1, h2⟩ := returns (A.rets hw) le_rfl ha0 h0
  have hd : ∀ n, |a n - x| ≤ |a0 - x| := by
    intro n
    induction n with
    | zero => rw [ea]
    | succ n ih =>
      obtain ⟨T1', b', h3⟩ := h2 n
      exact (A.contr ⟨_, _, _, _, h3⟩).trans ih
  have ht := times_tendsto (m := x - |a0 - x|) A.hr hw (by linarith) h1 h2 fun n => by
    linarith [hd n, neg_abs_le (a n - x)]
  obtain ⟨n, h3, h4⟩ := exists_step (s := s) ht (by rwa [et])
  obtain ⟨T1', b', h5⟩ := h2 n
  obtain ⟨T2, b2, T', c, h6, -, -, h7⟩ := H r (a n) _ (by simpa using hδ)
    ((hd n).trans_lt ha.1) h5.sol h5.z0
  have e := (h6.det A.hr h5).1
  obtain ⟨t', ht', h8⟩ := h7 (s - t n) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel] at h8
  exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem z ht')).trans_lt h8

/-- The return times drive every visiting solution to the fixed point. -/
private theorem Att.attract {γ r x τ a0 δ : ℝ} (A : Att γ r x) {w : ℝ → Plane}
    (hw : IsForwardSolution (r ^ 2) γ w) (hτ : 0 ≤ τ) (ha0 : 0 < a0) (e : w τ = pt r a0)
    (hδ : 0 < δ) : ∃ t a, 0 ≤ t ∧ |a - x| < δ ∧ w t = pt r a := by
  obtain ⟨t, a, et, ea, h1, h2⟩ := returns (A.rets hw) hτ ha0 e
  have hrp : ∀ n, RP γ r (a n) (a (n + 1)) := fun n => by
    obtain ⟨T1, b, h⟩ := h2 n
    exact ⟨_, _, _, _, h⟩
  have hlim : ∃ l, 0 < l ∧ Tendsto a atTop (𝓝 l) := by
    rcases le_total a0 x with hc | hc
    · have hle : ∀ n, a n ≤ x := by
        intro n
        induction n with
        | zero => rwa [ea]
        | succ n ih =>
          rcases ih.lt_or_eq with h | h
          · exact (A.lo' (hrp n) h).le
          · have := hrp n; rw [h] at this; exact (this.uniq A.hr A.fix).le
      have hm : Monotone a := monotone_nat_of_le_succ fun n => by
        rcases (hle n).lt_or_eq with h | h
        · exact (A.lo _ _ (hrp n) h).le
        · have := hrp n; rw [h] at this; rw [h]; exact (this.uniq A.hr A.fix).ge
      rcases mono_limit hm with h | ⟨l, hl⟩
      · obtain ⟨n, hn⟩ := (h.eventually_gt_atTop x).exists
        linarith [hle n]
      · exact ⟨l, by linarith [hm.ge_of_tendsto hl 0, (h1 0).2.1], hl⟩
    · have hle : ∀ n, x ≤ a n := by
        intro n
        induction n with
        | zero => rwa [ea]
        | succ n ih =>
          rcases ih.lt_or_eq with h | h
          · exact (A.hi' (hrp n) h).le
          · have := hrp n; rw [← h] at this; exact (this.uniq A.hr A.fix).ge
      have hm : Antitone a := antitone_nat_of_succ_le fun n => by
        rcases (hle n).lt_or_eq with h | h
        · exact (A.hi _ _ (hrp n) h).le
        · have := hrp n; rw [← h] at this; rw [← h]; exact (this.uniq A.hr A.fix).le
      have hl := tendsto_atTop_ciInf hm ⟨x, by rintro _ ⟨n, rfl⟩; exact hle n⟩
      exact ⟨_, A.hx.trans_le (ge_of_tendsto' hl hle), hl⟩
  obtain ⟨l, hl0, hl⟩ := hlim
  obtain ⟨c, hc⟩ := A.tot l hl0
  have hcl : Tendsto (fun n => a (n + 1)) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨d, hd, H⟩ := RP.cont A.hγ A.hr hc hε
    filter_upwards [Metric.tendsto_nhds.1 hl d hd] with n hn
    obtain ⟨c', h3, h4⟩ := H r (a n) (by simpa using hd) hn
    rw [(hrp n).uniq A.hr h3]; exact h4
  have ecl : c = l := tendsto_nhds_unique hcl (hl.comp (tendsto_add_atTop_nat 1))
  rw [ecl] at hc
  have elx : l = x := by
    rcases lt_trichotomy l x with h | h | h
    · exact absurd (A.lo _ _ hc h) (lt_irrefl _)
    · exact h
    · exact absurd (A.hi _ _ hc h) (lt_irrefl _)
  rw [elx] at hl
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hl δ hδ).exists
  exact ⟨t n, a n, (h1 n).1, hn, (h1 n).2.2⟩

private theorem Att.tends {γ r x T1 b T τ a0 : ℝ} (A : Att γ r x) {z w : ℝ → Plane}
    (h : Ret γ r x z T1 b T x) (hw : IsForwardSolution (r ^ 2) γ w) (hτ : 0 ≤ τ) (ha0 : 0 < a0)
    (e : w τ = pt r a0) : Tendsto (fun t => Metric.infDist (w t) (z '' Ici 0)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := A.stay h hε
  obtain ⟨t, a, ht, h1, h2⟩ := A.attract hw hτ ha0 e hδ
  filter_upwards [eventually_ge_atTop t] with s hs
  have := H a _ h1 (sol_shift hw ht) (by simpa using h2) (s - t) (by linarith)
  rw [add_sub_cancel] at this
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]

/-- Forward periodicity of the closed orbit. -/
private theorem Ret.per {γ r x T1 b T : ℝ} {z : ℝ → Plane} (h : Ret γ r x z T1 b T x) (n : ℕ) :
    ∀ t, 0 ≤ t → z (n * T + t) = z t := by
  have hT : 0 < T := h.hT1.trans h.hT
  have h1 : ∀ t, 0 ≤ t → z (T + t) = z t :=
    sol_unique h.sol (sol_shift h.sol hT.le) (by simp [h.z2, h.z0])
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    rw [← ih t ht, ← h1 (n * T + t) (by positivity)]
    congr 1; push_cast; ring

private theorem Ret.orbit {γ r x T1 b T : ℝ} {z : ℝ → Plane} (h : Ret γ r x z T1 b T x) :
    z '' Ici 0 = z '' Icc 0 T := by
  have hT : 0 < T := h.hT1.trans h.hT
  refine subset_antisymm ?_ (image_mono fun t ht => ht.1)
  rintro _ ⟨t, ht, rfl⟩
  have ht : 0 ≤ t := ht
  have h1 := Nat.floor_le (div_nonneg ht hT.le)
  have h2 := Nat.lt_floor_add_one (t / T)
  rw [le_div_iff₀ hT] at h1
  rw [div_lt_iff₀ hT] at h2
  refine ⟨t - ⌊t / T⌋₊ * T, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← h.per ⌊t / T⌋₊ _ (by linarith), add_sub_cancel]

private theorem Ret.compact {γ r x T1 b T : ℝ} {z : ℝ → Plane} (h : Ret γ r x z T1 b T x) :
    IsCompact (z '' Ici 0) := by
  rw [h.orbit]
  exact isCompact_Icc.image_of_continuousOn ((cont_z h.sol).mono fun t ht => ht.1)

/-- A solution starting near the closed orbit visits the section near the fixed point. -/
private theorem Att.hit {γ r x T1 b T ε : ℝ} (A : Att γ r x) {z : ℝ → Plane}
    (h : Ret γ r x z T1 b T x) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ w : ℝ → Plane, IsForwardSolution (r ^ 2) γ w →
      Metric.infDist (w 0) (z '' Ici 0) < δ → ∃ τ a, 0 ≤ τ ∧ |a - x| < ε ∧ w τ = pt r a ∧
        ∀ t ∈ Icc 0 τ, Metric.infDist (w t) (z '' Ici 0) < ε := by
  have hT : 0 < T := h.hT1.trans h.hT
  have loc : ∀ p : z '' Ici 0, ∃ ρ, 0 < ρ ∧ ∀ w : ℝ → Plane, IsForwardSolution (r ^ 2) γ w →
      dist (w 0) p < ρ → ∃ τ a, 0 ≤ τ ∧ |a - x| < ε ∧ w τ = pt r a ∧
        ∀ t ∈ Icc 0 τ, Metric.infDist (w t) (z '' Ici 0) < ε := by
    rintro ⟨p, hp⟩
    rw [h.orbit] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    have hz' := sol_shift h.sol hs.1
    set τ0 := 2 * T - s with hτ0
    have hτ : 0 < τ0 := by linarith [hs.2]
    have e2 : ∀ u, 0 ≤ T + u → z (s + (τ0 + u)) = z (T + u) := fun u hu => by
      rw [← h.per 1 (T + u) hu]; congr 1; rw [hτ0]; push_cast; ring
    obtain ⟨ρ1, hρ1, S⟩ := sg_near A.hr (pt r x) hε
    have hcz : ContinuousAt z T := (cont_z h.sol).continuousAt (Ici_mem_nhds hT)
    obtain ⟨η1, hη1, C⟩ := Metric.continuousAt_iff.1 hcz (ρ1 / 2) (by linarith)
    obtain ⟨η, hη0, hη⟩ := exists_between (show 0 < min η1 (min τ0 (min (T - T1) (min T1 1))) by
      have := h.hT1; have := sub_pos.2 h.hT; positivity)
    simp only [lt_min_iff] at hη
    obtain ⟨n1, n2, n3, n4, n5⟩ := hη
    have y1 : z (s + (τ0 + -η)) 1 < 1 := by
      rw [e2 _ (by linarith)]; exact h.dn _ ⟨by linarith, by linarith⟩
    have y2 : 1 < z (s + (τ0 + η)) 1 := by
      have : z (T + η) = z η := by simpa using h.per 1 η hη0.le
      rw [e2 _ (by linarith), this]; exact h.up _ ⟨hη0, n4⟩
    obtain ⟨ε', hε0, hε'⟩ := exists_between (show 0 < min ε (min (ρ1 / 2)
      (min (1 - z (s + (τ0 + -η)) 1) (z (s + (τ0 + η)) 1 - 1))) by
        have := sub_pos.2 y1; have := sub_pos.2 y2; positivity)
    simp only [lt_min_iff] at hε'
    obtain ⟨m1, m2, m3, m4⟩ := hε'
    obtain ⟨ρ, hρ, D⟩ := cont_dep (T := τ0 + 1) hz' hε0
    refine ⟨ρ, hρ, fun w hw hd => ?_⟩
    have D' := D (r ^ 2) w (by simpa using hρ) hw (by simpa using hd)
    have i1 := D' (τ0 + -η) ⟨by linarith, by linarith⟩
    have i2 := D' (τ0 + η) ⟨by linarith, by linarith⟩
    have j1 := (abs_lt.1 ((abs_coord_le _ _ 1).trans_lt i1)).2
    have j2 := (abs_lt.1 ((abs_coord_le _ _ 1).trans_lt i2)).1
    obtain ⟨τ, hτm, hτ1⟩ := intermediate_value_Icc (show τ0 + -η ≤ τ0 + η by linarith)
      ((cont_i hw 1).mono fun t ht => (show (0 : ℝ) ≤ τ0 + -η by linarith).trans ht.1)
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    have k1 : w τ = pt r (sg r (w τ)) := eq_pt A.hr hτ1
    have k0 : 0 ≤ τ := by linarith [hτm.1]
    refine ⟨τ, _, k0, ?_, k1, fun t ht => ?_⟩
    · have := S r (w τ) (by simpa using hρ1) (by
        have d1 := D' τ ⟨k0, by linarith [hτm.2]⟩
        have d2 : dist (z (s + τ)) (z T) < ρ1 / 2 := by
          have : z (s + τ) = z (T + (τ - τ0)) := by
            rw [← e2 _ (by linarith [hτm.1])]; congr 1; ring
          rw [this]
          refine C ?_
          rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
          constructor <;> linarith [hτm.1, hτm.2]
        rw [← h.z2]
        linarith [dist_triangle (w τ) (z (s + τ)) (z T)])
      rwa [sg_pt A.hr] at this
    · exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem z
        (add_nonneg hs.1 ht.1))).trans_lt ((D' t ⟨ht.1, by linarith [ht.2, hτm.2]⟩).trans m1)
  choose ρ hρ H using loc
  obtain ⟨δ, hδ, L⟩ := lebesgue_number_lemma_of_metric (c := fun p : z '' Ici 0 =>
    Metric.ball (p : Plane) (ρ p)) h.compact (fun _ => Metric.isOpen_ball)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ _)⟩
  refine ⟨δ, hδ, fun w hw hd => ?_⟩
  obtain ⟨p, hp, hpd⟩ := (Metric.infDist_lt_iff ⟨z 0, mem_image_of_mem z (mem_Ici.2 le_rfl)⟩).1 hd
  obtain ⟨i, hi⟩ := L p hp
  exact H i w hw (hi hpd)

/-- The closed orbit is orbitally asymptotically stable. -/
private theorem Att.stable {γ r x T1 b T : ℝ} (A : Att γ r x) {z : ℝ → Plane}
    (h : Ret γ r x z T1 b T x) : IsOrbitallyAsymptoticallyStable (r ^ 2) γ (z '' Ici 0) := by
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain ⟨δ1, hδ1, F⟩ := A.stay h hε
    obtain ⟨δ, hδ, E⟩ := A.hit h (lt_min hδ1 hε)
    refine ⟨δ, hδ, fun w hw hd t ht => ?_⟩
    obtain ⟨τ, a, hτ, h1, h2, h3⟩ := E w hw hd
    rcases le_total t τ with h4 | h4
    · exact (h3 t ⟨ht, h4⟩).trans_le (min_le_right _ _)
    · have := F a _ (h1.trans_le (min_le_left _ _)) (sol_shift hw hτ) (by simpa using h2) (t - τ)
        (by linarith)
      rwa [add_sub_cancel] at this
  · obtain ⟨δ, hδ, E⟩ := A.hit h A.hx
    refine ⟨δ, hδ, fun w hw hd => ?_⟩
    obtain ⟨τ, a, hτ, h1, h2, -⟩ := E w hw hd
    exact A.tends h hw hτ (by linarith [(abs_lt.1 h1).1]) h2

/-- The periodic extension of a closed forward orbit. -/
private theorem Ret.extend {γ r x T1 b T : ℝ} {z : ℝ → Plane} (h : Ret γ r x z T1 b T x) :
    ∃ w : ℝ → Plane, IsPeriodicSolution (r ^ 2) γ w ∧ (∀ t, 0 ≤ t → w t = z t) ∧
      range w = z '' Ici 0 := by
  have hT : 0 < T := h.hT1.trans h.hT
  have big : ∀ t : ℝ, ∃ n : ℕ, 0 < n * T + t := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / T)
    exact ⟨n, by rw [div_lt_iff₀ hT] at hn; linarith⟩
  choose N hN using big
  have key : ∀ (n : ℕ) (t : ℝ), 0 ≤ n * T + t → z (N t * T + t) = z (n * T + t) := by
    intro n t hn
    rcases le_total n (N t) with h1 | h1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
      rw [← h.per k _ hn, hk]; congr 1; push_cast; ring
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
      rw [← h.per k _ (hN t).le, hk]; congr 1; push_cast; ring
  refine ⟨fun t => z (N t * T + t), ⟨fun t => ?_, fun t => h.sol.2 _ (hN t).le,
    ⟨T, hT, fun t => ?_⟩, 0, T1 / 2, ?_⟩, fun t ht => ?_, ?_⟩
  · have h1 := (h.sol.1 _ (hN t).le).hasDerivAt (Ici_mem_nhds (hN t))
    refine (h1.comp_const_add (N t * T) t).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun s : ℝ => N t * T + s) t := by fun_prop
    filter_upwards [hc.eventually (Ioi_mem_nhds (hN t))] with s hs
    exact key (N t) s (le_of_lt hs)
  · have h1 := hN (t + T)
    have e : (N (t + T) : ℝ) * T + (t + T) = ((N (t + T) + 1 : ℕ) : ℝ) * T + t := by
      push_cast; ring
    change z (N (t + T) * T + (t + T)) = z (N t * T + t)
    rw [e, ← key _ t (by rw [← e]; exact h1.le)]
  · have h1 := key 0 0 (by simp)
    have h2 := key 0 (T1 / 2) (by
      rw [Nat.cast_zero, zero_mul, zero_add]; linarith [h.hT1])
    simp only [CharP.cast_eq_zero, zero_mul, zero_add] at h1 h2
    intro e
    simp only [h2] at e
    rw [h1, h.z0] at e
    have h3 := h.up (T1 / 2) ⟨by linarith [h.hT1], by linarith [h.hT1]⟩
    rw [← e, pt_one'] at h3
    exact lt_irrefl _ h3
  · simpa using key 0 t (by simpa using ht)
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_image_of_mem z (hN t).le
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, by simpa using key 0 t (by simpa using ht)⟩

private theorem periodic_forward {α γ : ℝ} {w : ℝ → Plane} (hw : IsPeriodicSolution α γ w) :
    IsForwardSolution α γ w :=
  ⟨fun t _ => (hw.1 t).hasDerivWithinAt, fun t _ => hw.2.1 t⟩

private theorem const_sol (α γ r : ℝ) : IsForwardSolution α γ fun _ => pt r 0 := by
  have e : selkovField α γ (pt r 0) = 0 := by
    ext i
    fin_cases i
    · change selkovField α γ (pt r 0) 0 = 0
      rw [field_zero]; simp [pt_zero', pt_one']
    · change selkovField α γ (pt r 0) 1 = 0
      rw [field_one]; simp [pt_zero', pt_one']
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩
  · change HasDerivWithinAt _ (selkovField α γ (pt r 0)) _ _
    rw [e]; exact hasDerivWithinAt_const _ _ _
  · constructor
    · change 0 < pt r 0 0
      simp [pt_zero']
    · change 0 < pt r 0 1
      simp [pt_one']

/-- Uniqueness of the periodic orbit. -/
private theorem Att.unique {γ r x T1 b T : ℝ} (A : Att γ r x) {z w : ℝ → Plane}
    (h : Ret γ r x z T1 b T x) (hw : IsPeriodicSolution (r ^ 2) γ w) :
    range w = z '' Ici 0 := by
  have hT : 0 < T := h.hT1.trans h.hT
  have hf := periodic_forward hw
  obtain ⟨S, hS, hper⟩ := hw.2.2.1
  have hback : ∀ t : ℝ, ∃ s, 0 ≤ s ∧ w t = w s := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / S)
    exact ⟨t + n * S, by rw [div_lt_iff₀ hS] at hn; linarith, ((hper.nat_mul n) t).symm⟩
  have h0 : w 0 ≠ pt r 0 := by
    intro e
    have h1 := sol_unique (const_sol (r ^ 2) γ r) hf e
    obtain ⟨s, t, hst⟩ := hw.2.2.2
    obtain ⟨s', hs', e1⟩ := hback s
    obtain ⟨t', ht', e2⟩ := hback t
    exact hst (by rw [e1, e2, h1 s' hs', h1 t' ht'])
  have hseq : Tendsto (fun n : ℕ => (n : ℝ) * S) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hS
  rcases arrive A.hγ A.hr A.hb hf h0 with ⟨t0, ht0, h1⟩ | ⟨τ, a, hτ, ha, h1⟩
  · exfalso
    have h2 := (escape A.hγ A.hr A.hb hf ht0 h1).2.1.2.1.comp hseq
    have e : ((fun t => w t 0) ∘ fun n : ℕ => (n : ℝ) * S) = fun _ => w 0 0 := by
      funext n
      change w (n * S) 0 = w 0 0
      rw [hper.nat_mul_eq]
    rw [e] at h2
    exact not_tendsto_const_atTop _ _ h2
  · have lim := A.tends h hf hτ ha h1
    have hne : (z '' Ici 0).Nonempty := ⟨z 0, mem_image_of_mem z (mem_Ici.2 le_rfl)⟩
    have hmem : w 0 ∈ z '' Ici 0 := by
      rw [h.compact.isClosed.mem_iff_infDist_zero hne]
      have h2 := lim.comp hseq
      have e : ((fun t => Metric.infDist (w t) (z '' Ici 0)) ∘ fun n : ℕ => (n : ℝ) * S) =
          fun _ => Metric.infDist (w 0) (z '' Ici 0) := by
        funext n
        change Metric.infDist (w (n * S)) _ = _
        rw [hper.nat_mul_eq]
      rw [e] at h2
      exact tendsto_nhds_unique tendsto_const_nhds h2
    obtain ⟨s, hs, es⟩ := hmem
    have h3 := sol_unique (sol_shift h.sol hs) hf (by simpa using es.symm)
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨t', ht', e⟩ := hback t
      rw [e, h3 t' ht']
      exact mem_image_of_mem z (add_nonneg hs ht')
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (s / T)
      rw [div_lt_iff₀ hT] at hn
      have ht : 0 ≤ t := ht
      refine ⟨n * T + t - s, ?_⟩
      rw [h3 _ (by linarith), add_sub_cancel, h.per n t ht]

/-! ### The main theorem -/

private theorem pt_zero_eq (r : ℝ) : pt r 0 = WithLp.toLp 2 ![(1 : ℝ), 1] := by
  simp [pt]

private theorem osc_ne {α γ : ℝ} {z : ℝ → Plane} (hz : IsForwardSolution α γ z)
    (h : Oscillates z) : z 0 ≠ WithLp.toLp 2 ![(1 : ℝ), 1] := by
  intro e
  rw [← pt_zero_eq 1] at e
  have h1 := sol_unique (const_sol α γ 1) hz e
  obtain ⟨t, ht, -, h2⟩ := h.2 0 2 0
  rw [h1 t ht, pt_zero'] at h2
  norm_num at h2

private theorem osc_not_esc {z : ℝ → Plane} (h : Oscillates z) :
    ¬ EscapesMonotonically z := by
  intro h1
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.2.1.eventually_gt_atTop 1)
  obtain ⟨t, -, ht, h2⟩ := h.1 0 1 one_pos T
  linarith [hT t ht]

/-- The threshold parameter for the return map. -/
private theorem exists_threshold {γ r0 : ℝ} (hγ : 1 < γ) (hr0 : 0 < r0)
    (h0 : r0 ^ 2 * (γ - 1) = 1) :
    ∃ r1, r0 < r1 ∧ (∀ a, 0 < a → ∃ c, a < c ∧ RP γ r1 a c) ∧
      (∀ r, r0 < r → r < r1 → ∃ x, Att γ r x) ∧
      ∀ r, r1 < r → (∀ a c, RP γ r a c → a < c) ∧ ∃ a, 0 < a ∧ ∀ c, ¬ RP γ r a c := by
  have hγ' : 0 < γ - 1 := by linarith
  have pos : ∀ r, r0 ≤ r → 0 < r := fun r h => hr0.trans_le h
  have hb : ∀ r, r0 ≤ r → 1 ≤ r ^ 2 * (γ - 1) := fun r h => by
    have : r0 ^ 2 * (γ - 1) ≤ r ^ 2 * (γ - 1) := by gcongr
    linarith
  have hb' : ∀ r, r0 < r → 1 < r ^ 2 * (γ - 1) := fun r h => by
    have : r0 ^ 2 * (γ - 1) < r ^ 2 * (γ - 1) := by gcongr
    linarith
  obtain ⟨r1, h1, h2, h3, h4⟩ := threshold (P := RP γ) (r0 := r0)
    (fun r a c h => h.pos)
    (fun r a c c' hr h h' => h.uniq (pos r hr) h')
    (fun s1 s2 a1 a2 c2 h1 h12 ha1 ha h => RP.nest hγ (pos _ h1) (hb _ h1) h12 ha1 ha h)
    (fun r a1 c1 a2 c2 hr h1 h2 h ha => RP.sc hγ (pos _ hr.le) (hb' _ hr) h1 h2 h ha)
    (fun r a c ε hr h hε => RP.cont hγ (pos _ hr) h hε)
    (fun r a K hr ha hn => by
      rcases rp_or_esc hγ (pos _ hr) (hb _ hr) ha with ⟨c, h⟩ | ⟨z, T1, b, h⟩
      · exact (hn c h).elim
      · exact h.large hγ (pos _ hr) (hb _ hr) K)
    (fun r hr => RP.low hγ (pos _ hr.le) (hb' _ hr))
    (fun a ha => RP.base hγ hr0 h0 ha)
    (by obtain ⟨R, -, h⟩ := RP.high hγ; exact ⟨R, h⟩)
    (fun r a a' hr ha hn haa => by
      rcases rp_or_esc hγ (pos _ hr) (hb _ hr) ha with ⟨c, h⟩ | ⟨z, T1, b, h⟩
      · exact (hn c h).elim
      · obtain ⟨δ, hδ, H⟩ := h.robust hγ (pos _ hr) (hb _ hr) haa
        exact ⟨δ, hδ, fun r' h1 h2 => H r' h1 (hb _ h2)⟩)
    (fun s1 r h1 h2 H => exists_esc hγ (pos _ h1) (hb _ h1) h2 H)
  refine ⟨r1, h1, h2, fun r hr hr' => ?_, h4⟩
  obtain ⟨h5, x, hx, h6, h7, h8⟩ := h3 r hr hr'
  exact ⟨x, hγ, pos _ hr.le, hb _ hr.le, h5, hx, h6, h7, h8⟩

/-- For every real cooperativity `γ > 1`, positive initial data for the basic Selkov
system admit positive global forward solutions. There is a unique `α₁ > α₀ = 1 / (γ - 1)`
with unbounded coordinate oscillations at `α₁`, a unique orbitally asymptotically stable
nonconstant periodic orbit for `α₀ < α < α₁`, and unbounded eventual monotone escape to
`x = +∞`, `y = 0` for every positive solution other than `(1, 1)` when `α > α₁`.
The periodic-orbit diameter tends to infinity as `α` approaches `α₁` from below.

Uniqueness of periodic solutions means equality of their images. Oscillations use
arbitrarily late threshold crossings rather than real-valued infinite limits.
The global forward-existence clause records the page's solution-domain background.
The imported Poincaré–Bendixson theorem is a prerequisite; no global smoothness of the
real-power vector field outside the positive quadrant is assumed here.

Sources: P. Brechmann and A. D. Rendall, "Unbounded solutions of models for glycolysis",
Journal of Mathematical Biology (2021), Eqs. (9)–(10), Proposition 1 and Theorem 2,
https://doi.org/10.1007/s00285-021-01560-y;
E. E. Selkov, "Self-oscillations in glycolysis. I. A simple kinetic model",
European Journal of Biochemistry (1968), https://doi.org/10.1111/j.1432-1033.1968.tb00175.x. -/
public theorem selkov_unbounded_oscillations (γ : ℝ) (hγ : 1 < γ) :
    (∀ α : ℝ, 0 < α → ∀ p : Plane, Positive p →
      ∃ z : ℝ → Plane, z 0 = p ∧ IsForwardSolution α γ z) ∧
    ∃! α₁ : ℝ, 1 / (γ - 1) < α₁ ∧
      (∃ z : ℝ → Plane, IsForwardSolution α₁ γ z ∧ Oscillates z) ∧
      (∀ α : ℝ, 1 / (γ - 1) < α → α < α₁ →
        ∃ z : ℝ → Plane, IsPeriodicSolution α γ z ∧
          IsOrbitallyAsymptoticallyStable α γ (range z) ∧
          ∀ w : ℝ → Plane, IsPeriodicSolution α γ w → range w = range z) ∧
      (∀ α : ℝ, α₁ < α → ∀ z : ℝ → Plane, IsForwardSolution α γ z →
        z 0 ≠ WithLp.toLp 2 ![(1 : ℝ), 1] →
        ¬ Bornology.IsBounded (z '' Ici (0 : ℝ)) ∧ EscapesMonotonically z) ∧
      PeriodicDiameterDiverges γ α₁ := by
  refine ⟨fun α hα p hp => sol_exists hα hγ hp, ?_⟩
  have hγ' : 0 < γ - 1 := by linarith
  have hα0 : 0 < 1 / (γ - 1) := by positivity
  set r0 := √(1 / (γ - 1)) with hr0
  have hr0p : 0 < r0 := Real.sqrt_pos.2 hα0
  have hr0s : r0 ^ 2 = 1 / (γ - 1) := Real.sq_sqrt hα0.le
  obtain ⟨r1, h1, h2, h3, h4⟩ := exists_threshold hγ hr0p (by rw [hr0s]; field_simp)
  have hr1 : 0 < r1 := hr0p.trans h1
  have hbig : ∀ r, r0 ≤ r → 1 ≤ r ^ 2 * (γ - 1) := fun r h => by
    have : r0 ^ 2 ≤ r ^ 2 := by gcongr
    rw [hr0s, div_le_iff₀ hγ'] at this
    exact this
  -- every parameter is a square
  have hsq : ∀ α, 1 / (γ - 1) < α → ∃ r, r0 < r ∧ r ^ 2 = α := fun α hα =>
    ⟨√α, Real.sqrt_lt_sqrt hα0.le hα, Real.sq_sqrt (hα0.trans hα).le⟩
  have hexp1 : ∀ a c, RP γ r1 a c → a < c := fun a c h => by
    obtain ⟨c', h5, h6⟩ := h2 a h.pos.1
    rwa [h.uniq hr1 h6]
  have osc : ∃ z : ℝ → Plane, IsForwardSolution (r1 ^ 2) γ z ∧ Oscillates z := by
    obtain ⟨z, hz, hz0⟩ := exists_sol_pt hγ hr1 one_pos
    refine ⟨z, hz, oscillates hγ hr1 (hbig _ h1.le) hz hexp1 (fun t a ht ha e => ?_) le_rfl
      one_pos hz0⟩
    rcases turn hγ hr1 (hbig _ h1.le) (sol_shift hz ht) (by simpa using e) ha with h5 | ⟨T1, b, h5⟩
    · exact h5
    · obtain ⟨c, -, w, T1', b', T', h6⟩ := h2 a ha
      exact (h6.not_esc h5).elim
  have esc : ∀ α : ℝ, r1 ^ 2 < α → ∀ z : ℝ → Plane, IsForwardSolution α γ z →
      z 0 ≠ WithLp.toLp 2 ![(1 : ℝ), 1] →
      ¬ Bornology.IsBounded (z '' Ici (0 : ℝ)) ∧ EscapesMonotonically z := by
    intro α hα z hz h0
    have hαp : 0 < α := (by positivity : 0 < r1 ^ 2).trans hα
    obtain ⟨r, hr, rfl⟩ : ∃ r, r1 < r ∧ r ^ 2 = α :=
      ⟨√α, (Real.lt_sqrt hr1.le).2 hα, Real.sq_sqrt hαp.le⟩
    have hrp : 0 < r := hr1.trans hr
    have hb := hbig r (h1.trans hr).le
    obtain ⟨h5, a', ha', h6⟩ := h4 r hr
    obtain ⟨t0, ht0, h7⟩ := all_escape hγ hrp hb hz h5
      (fun a1 a2 c2 ha1 ha h => RP.nest hγ hrp hb le_rfl ha1 ha h) ha' h6 (by rwa [pt_zero_eq])
    have h8 := escape hγ hrp hb hz ht0 h7
    exact ⟨h8.2.2, h8.2.1⟩
  refine ⟨r1 ^ 2, ⟨?_, osc, ?_, esc, ?_⟩, ?_⟩
  · rw [← hr0s]; gcongr
  · intro α hα hα1
    obtain ⟨r, hr, rfl⟩ := hsq α hα
    obtain ⟨x, A⟩ := h3 r hr (lt_of_pow_lt_pow_left₀ 2 hr1.le hα1)
    obtain ⟨z, T1, b, T, h⟩ := id A.fix
    obtain ⟨w, hw, -, hwr⟩ := h.extend
    refine ⟨w, hw, hwr ▸ A.stable h, fun w' hw' => ?_⟩
    rw [hwr, A.unique h hw']
  · intro R
    have hK : 0 < r1 * (|R| + 1) := by positivity
    obtain ⟨c, hc, hP⟩ := h2 _ hK
    obtain ⟨δ, hδ, H⟩ := RP.cont hγ hr1 hP (sub_pos.2 hc)
    refine ⟨δ * r1, by positivity, fun α hα hα1 hαδ z hz => ?_⟩
    obtain ⟨r, hr, rfl⟩ := hsq α hα
    have hrp : 0 < r := hr0p.trans hr
    have hr1' : r < r1 := lt_of_pow_lt_pow_left₀ 2 hr1.le hα1
    have hrδ : |r - r1| < δ := by
      rw [abs_lt]
      constructor
      · by_contra hn
        nlinarith [not_lt.1 hn]
      · linarith
    obtain ⟨x, A⟩ := h3 r hr hr1'
    obtain ⟨c', h5, h6⟩ := H r (r1 * (|R| + 1)) hrδ (by simpa using hδ)
    have hKx : r1 * (|R| + 1) < x := by
      have h7 : r1 * (|R| + 1) < c' := by linarith [(abs_lt.1 h6).1]
      rcases lt_trichotomy (r1 * (|R| + 1)) x with h8 | h8 | h8
      · exact h8
      · rw [h8] at h5 h7
        exact absurd (h5.uniq hrp A.fix) h7.ne'
      · linarith [A.hi _ _ h5 h8]
    obtain ⟨w, T1, b, T, h⟩ := id A.fix
    rw [A.unique h hz]
    have d1 := Metric.dist_le_diam_of_mem h.compact.isBounded
      (mem_image_of_mem w (mem_Ici.2 (le_refl (0 : ℝ))))
      (mem_image_of_mem w (mem_Ici.2 h.hT1.le))
    have d2 := (le_abs_self _).trans (abs_coord_le (w 0) (w T1) 0)
    rw [h.z0, h.z1, pt_zero', pt_zero'] at d2
    rw [h.z0, h.z1] at d1
    have d3 : |R| + 1 < x / r := by
      rw [lt_div_iff₀ hrp]
      have : (|R| + 1) * r ≤ (|R| + 1) * r1 := by gcongr
      linarith
    linarith [div_neg_of_neg_of_pos h.hb hrp, le_abs_self R]
  · rintro α ⟨g1, ⟨z, hz, hosc⟩, -, g4, -⟩
    rcases lt_trichotomy α (r1 ^ 2) with h | h | h
    · obtain ⟨w, hw, hwo⟩ := osc
      exact (osc_not_esc hwo (g4 _ h w hw (osc_ne hw hwo)).2).elim
    · exact h
    · exact (osc_not_esc hosc (esc _ h z hz (osc_ne hz hosc)).2).elim

end WantedExt.Biology.SelkovUnboundedOscillationsWanted
