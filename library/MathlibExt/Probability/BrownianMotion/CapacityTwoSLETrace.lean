/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/SLELowerPositivity.lean` (OpenAI, `openai/math` at
`3344da59991ed94f9ba711217b29c1d760badfa6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portions: the trace, conformal witness, Brownian driver, gauge and segment definitions.
-/

module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.BrownianMotion.Basic
public import MathlibExt.Analysis.Complex.Loewner.Defs

/-!
# Capacity-two chordal Loewner trace and Hausdorff gauge

A capacity-two trace determines the surviving domain by removing its past from the upper
half-plane and retaining the unbounded component. The forward and inverse holomorphic maps
witness the time derivative, hydrodynamic normalization, and vertical tip limit. Ordinary chordal
SLE uses a real Brownian motion as the driver after scaling by the square root of the parameter.
A gauge gives the diameter costs for the Hausdorff measure of trace segments.

These are definitions; they do not assert existence of a trace or positivity of a gauge measure.

## References

* OpenAI, `SLELowerPositivity.lean`, lines 17–54 and 62–68:
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SLELowerPositivity.lean#L17-L68
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set
open UpperHalfPlane (upperHalfPlaneSet)

namespace StatMech.SLE

/-- **Trace segment.** The image of the closed nonnegative-time interval $[s,t]$ under $\gamma$.
It is empty for $t<s$. See OpenAI, `SLELowerPositivity.lean`, line 68. -/
def traceSegment (γ : ℝ≥0 → ℂ) (s t : ℝ≥0) : Set ℂ := γ '' Icc s t

/-- **Membership in a trace segment.** A point belongs to the segment precisely when the trace
visits it at some time between the two endpoints, inclusive. -/
lemma mem_traceSegment {γ : ℝ≥0 → ℂ} {s t : ℝ≥0} {z : ℂ} :
    z ∈ traceSegment γ s t ↔ ∃ u, s ≤ u ∧ u ≤ t ∧ γ u = z := by
  simp only [traceSegment, mem_image, mem_Icc, and_assoc]

/-- **Surviving domain of a trace.** Retain the points in $\mathbb H\setminus\gamma([0,t])$
whose connected component in that complement is unbounded. The definition takes this union of
components for any input path; it does not require a witness. See OpenAI,
`SLELowerPositivity.lean`, lines 17–21. -/
def traceSurvivingDomain (γ : ℝ≥0 → ℂ) (t : ℝ≥0) : Set ℂ :=
  let D := upperHalfPlaneSet \ traceSegment γ 0 t
  {z ∈ D | ¬ Bornology.IsBounded (connectedComponentIn D z)}

/-- **Membership in the surviving domain.** A point survives if and only if it is in the upper
half-plane off the past segment and its component in that complement is unbounded. -/
lemma mem_traceSurvivingDomain {γ : ℝ≥0 → ℂ} {t : ℝ≥0} {z : ℂ} :
    z ∈ traceSurvivingDomain γ t ↔
      z ∈ upperHalfPlaneSet \ traceSegment γ 0 t ∧
        ¬ Bornology.IsBounded
          (connectedComponentIn (upperHalfPlaneSet \ traceSegment γ 0 t) z) := Iff.rfl

/-- **Capacity-two conformal mapping witness.** The trace $\gamma$ is continuous, starts at zero,
and stays in the closed upper half-plane. For every $t\ge 0$, $g_t$ and $f_t$ are inverse
holomorphic maps between the surviving domain $D_t$ and $\mathbb H$, with $g_t$ the forward map.
At time zero $g_0$ is the identity on $\mathbb H$. For every $z\in D_t$, the derivative of
$u\mapsto g_{\max(u,0)}(z)$ within $[0,\infty)$ at $t$ is $2/(g_t(z)-U_t)$.
Within $D_t$, $z(g_t(z)-z)\to 2t$ as $z$ escapes compact sets; the tip satisfies
$f_t(U_t+iy)\to\gamma(t)$ as $y\downarrow 0$. No separate regularity of $U$ is assumed.
See OpenAI, `SLELowerPositivity.lean`, lines 23–39. -/
structure IsCapacityTwoWitness (U : ℝ≥0 → ℝ) (γ : ℝ≥0 → ℂ)
    (g f : ℝ≥0 → ℂ → ℂ) : Prop where
  /-- **Trace continuity.** The path is continuous on nonnegative times. -/
  continuous_trace : Continuous γ
  /-- **Trace origin.** The path starts at zero. -/
  trace_zero : γ 0 = 0
  /-- **Trace range.** The path stays in the closed upper half-plane. -/
  trace_mem_closed : ∀ t, γ t ∈ closedUpperHalfPlane
  /-- **Forward holomorphic map.** At each time the forward map is complex differentiable
  on the surviving domain. -/
  differentiableOn_forward : ∀ t, DifferentiableOn ℂ (g t) (traceSurvivingDomain γ t)
  /-- **Inverse holomorphic map.** At each time the inverse map is complex differentiable
  on the upper half-plane. -/
  differentiableOn_inverse : ∀ t, DifferentiableOn ℂ (f t) upperHalfPlaneSet
  /-- **Forward range.** At each time the forward map sends the surviving domain into the
  upper half-plane. -/
  mapsTo_forward : ∀ t, MapsTo (g t) (traceSurvivingDomain γ t) upperHalfPlaneSet
  /-- **Inverse range.** At each time the inverse map sends the upper half-plane into the
  surviving domain. -/
  mapsTo_inverse : ∀ t, MapsTo (f t) upperHalfPlaneSet (traceSurvivingDomain γ t)
  /-- **Inverse on surviving points.** Applying the forward map and then the inverse fixes
  each point of the surviving domain at the same time. -/
  leftInvOn : ∀ t, LeftInvOn (f t) (g t) (traceSurvivingDomain γ t)
  /-- **Inverse on the half-plane.** Applying the inverse and then the forward map fixes each
  point of the upper half-plane at the same time. -/
  rightInvOn : ∀ t, RightInvOn (f t) (g t) upperHalfPlaneSet
  /-- **Initial map.** The forward map at time zero fixes each point of the upper half-plane. -/
  initial : EqOn (g 0) id upperHalfPlaneSet
  /-- **Loewner time derivative.** At each time $t$ and surviving point $z$, the within-$[0,\infty)$
  derivative of the forward map in time is $2/(g_t(z)-U_t)$. The real-time extension uses time
  zero for negative inputs. -/
  hasDerivWithinAt : ∀ t, ∀ z ∈ traceSurvivingDomain γ t,
    HasDerivWithinAt (fun u : ℝ => g u.toNNReal z)
      (loewnerField (U ∘ Real.toNNReal) (t : ℝ) (g t z)) (Ici 0) (t : ℝ)
  /-- **Capacity-two normalization.** For every $t$, $z(g_t(z)-z)$ tends to $2t$ at infinity
  within the surviving domain. -/
  capacity : ∀ t, Tendsto (fun z => z * (g t z - z))
    (cocompact ℂ ⊓ 𝓟 (traceSurvivingDomain γ t)) (𝓝 (2 * (t : ℂ)))
  /-- **Tip limit.** The inverse map evaluated vertically above the driver tends to the trace
  tip as the positive height tends to zero, at every time. -/
  tip : ∀ t, Tendsto (fun y : ℝ => f t ((U t : ℂ) + (y : ℂ) * Complex.I))
    (𝓝[>] 0) (𝓝 (γ t))

/-- **Capacity-two trace.** A path $\gamma$ is driven by $U$ in the capacity-two convention if
there exist forward and inverse map families forming an `IsCapacityTwoWitness` for $U$ and
$\gamma$. See OpenAI, `SLELowerPositivity.lean`, lines 41–42. -/
def IsCapacityTwoTrace (U : ℝ≥0 → ℝ) (γ : ℝ≥0 → ℂ) : Prop :=
  ∃ g f, IsCapacityTwoWitness U γ g f

/-- **Characterization of a capacity-two trace.** Being a capacity-two trace is equivalent to
admitting forward and inverse map families satisfying the witness conditions. -/
lemma isCapacityTwoTrace_iff {U : ℝ≥0 → ℝ} {γ : ℝ≥0 → ℂ} :
    IsCapacityTwoTrace U γ ↔ ∃ g f, IsCapacityTwoWitness U γ g f := Iff.rfl

/-- **Ordinary chordal SLE trace.** The trace is measurable in the sample at each fixed time.
There is a real Brownian motion under $P$ such that almost surely the entire sample path is a
capacity-two trace driven by $t\mapsto\sqrt{\kappa}\,B_t$. The definition uses Lean's real
square root (zero for $\kappa\le 0$) and imposes no separate restriction on $\kappa$.
See OpenAI, `SLELowerPositivity.lean`, lines 44–48. -/
structure IsOrdinaryChordalSLE {Ω : Type*} [MeasurableSpace Ω]
    (κ : ℝ) (γ : Ω → ℝ≥0 → ℂ) (P : Measure Ω) : Prop where
  /-- **Timewise measurability.** The trace at each fixed time is a measurable random variable. -/
  measurable_eval : ∀ t, Measurable (fun ω => γ ω t)
  /-- **Brownian driving.** Some real Brownian motion under $P$, scaled by $\sqrt\kappa$,
  drives almost every trace path in the capacity-two convention. -/
  brownian_driver : ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧
    ∀ᵐ ω ∂P, IsCapacityTwoTrace (fun t => Real.sqrt κ * B t ω) (γ ω)

/-- **SLE Hausdorff gauge.** A real function $h$ that is continuous and nondecreasing on
$[0,\infty)$, is zero at zero, and is strictly positive on $(0,\infty)$. Its values on negative
arguments are not restricted. See OpenAI, `SLELowerPositivity.lean`, lines 50–54. -/
structure IsSLEGauge (h : ℝ → ℝ) : Prop where
  /-- **Gauge continuity.** The gauge is continuous on the nonnegative reals. -/
  continuousOn : ContinuousOn h (Ici 0)
  /-- **Gauge monotonicity.** The gauge is nondecreasing on the nonnegative reals. -/
  monotoneOn : MonotoneOn h (Ici 0)
  /-- **Zero-radius cost.** The gauge is zero at zero. -/
  zero : h 0 = 0
  /-- **Positive-radius cost.** The gauge is strictly positive at every positive real radius. -/
  positive : ∀ r, 0 < r → 0 < h r

/-- **Hausdorff gauge measure.** The metric measure on $\mathbb C$ obtained by taking the supremum
of the infimal total costs of countable covers with diameter at most $\varepsilon$, for
$\varepsilon>0$. The cost of a nonempty cover set of extended diameter $r$ is
`ENNReal.ofReal (h r.toReal)`; empty sets cost zero. For finite $r$ this takes the real gauge
value at that radius and embeds it, clipping negative values to zero. The total extension
uses `⊤.toReal = 0`, so the infinite-radius cost is `ENNReal.ofReal (h 0)`.
This construction does not require `IsSLEGauge h`. See OpenAI, `SLELowerPositivity.lean`,
lines 62–66. -/
noncomputable def sleHausdorffGauge (h : ℝ → ℝ) : Measure ℂ :=
  Measure.mkMetric (fun r => ENNReal.ofReal (h r.toReal))

/-- **Covering formula for the Hausdorff gauge measure.** For any real function $h$ and set $S$,
the measure of $S$ is the supremum over positive scales of the infimum over countable covers
of $S$ with that diameter bound. Sum the embedded gauge costs of the nonempty covering sets,
using `ENNReal.toReal` on their extended diameters. -/
lemma sleHausdorffGauge_apply (h : ℝ → ℝ) (s : Set ℂ) :
    sleHausdorffGauge h s =
      ⨆ (r : ℝ≥0∞) (_ : 0 < r),
        ⨅ (v : ℕ → Set ℂ) (_ : s ⊆ iUnion v) (_ : ∀ n, Metric.ediam (v n) ≤ r),
          ∑' n, ⨆ _ : (v n).Nonempty, ENNReal.ofReal (h (Metric.ediam (v n)).toReal) :=
  Measure.mkMetric_apply _ _

end StatMech.SLE
