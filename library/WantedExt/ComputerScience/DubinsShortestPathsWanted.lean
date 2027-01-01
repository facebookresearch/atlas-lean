/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Dubins shortest bounded-curvature paths

This file states Dubins' classification of shortest forward-only paths for a planar car with a
positive minimum turning radius. Trajectories use the integral form of the control system with a
measurable, interval-integrable bounded control, fixing the curve class explicitly.
-/

@[expose] public section

namespace WantedExt.ComputerScience.Dubins

open MeasureTheory Set intervalIntegral

noncomputable section

/-- An oriented planar pose: two Cartesian coordinates and a heading modulo `2π`. -/
structure Pose where
  /-- Horizontal coordinate. -/
  x : ℝ
  /-- Vertical coordinate. -/
  y : ℝ
  /-- Heading as an element of `ℝ / 2πℤ`. -/
  heading : Real.Angle

/-- A candidate Dubins trajectory. Its duration is also its planar length because the car moves
forward at unit speed. The real-valued heading is a lift of the angle-valued pose. -/
structure Trajectory where
  /-- Travel time, equal to path length at unit speed. -/
  duration : ℝ
  /-- Horizontal position as a function of time. -/
  x : ℝ → ℝ
  /-- Vertical position as a function of time. -/
  y : ℝ → ℝ
  /-- A real-valued lift of the car's heading. -/
  heading : ℝ → ℝ
  /-- Signed curvature control. -/
  control : ℝ → ℝ

/-- A trajectory of the forward-only unit-speed Dubins car from `q₀` to `q₁`, with minimum turning
radius `ρ`. On `[0, duration]` the measurable control satisfies `|u| ≤ 1 / ρ`, and the three
integral equations are the Carathéodory form of `ẋ = cos θ`, `ẏ = sin θ`, `θ̇ = u`. -/
def IsAdmissible (ρ : ℝ) (q₀ q₁ : Pose) (γ : Trajectory) : Prop :=
  0 ≤ γ.duration ∧
  AEMeasurable γ.control (volume.restrict (Icc 0 γ.duration)) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 γ.duration), |γ.control t| ≤ ρ⁻¹) ∧
  IntervalIntegrable γ.control volume 0 γ.duration ∧
  IntervalIntegrable (fun t => Real.cos (γ.heading t)) volume 0 γ.duration ∧
  IntervalIntegrable (fun t => Real.sin (γ.heading t)) volume 0 γ.duration ∧
  (γ.heading 0 : Real.Angle) = q₀.heading ∧
  (∀ t ∈ Icc 0 γ.duration,
    γ.x t = q₀.x + ∫ s in (0 : ℝ)..t, Real.cos (γ.heading s)) ∧
  (∀ t ∈ Icc 0 γ.duration,
    γ.y t = q₀.y + ∫ s in (0 : ℝ)..t, Real.sin (γ.heading s)) ∧
  (∀ t ∈ Icc 0 γ.duration,
    γ.heading t = γ.heading 0 + ∫ s in (0 : ℝ)..t, γ.control s) ∧
  γ.x γ.duration = q₁.x ∧
  γ.y γ.duration = q₁.y ∧
  (γ.heading γ.duration : Real.Angle) = q₁.heading

/-- An admissible trajectory is shortest when its duration, hence its unit-speed length, is no
larger than that of every other admissible trajectory with the same endpoints and turning bound. -/
def IsShortest (ρ : ℝ) (q₀ q₁ : Pose) (γ : Trajectory) : Prop :=
  IsAdmissible ρ q₀ q₁ γ ∧
    ∀ δ : Trajectory, IsAdmissible ρ q₀ q₁ δ → γ.duration ≤ δ.duration

/-- The three elementary Dubins motions: maximum left curvature, zero curvature, and maximum right
curvature. -/
inductive Primitive where
  /-- Maximum-curvature left circular arc. -/
  | left
  /-- Straight segment. -/
  | straight
  /-- Maximum-curvature right circular arc. -/
  | right
  deriving DecidableEq

/-- The six words that can describe a shortest forward-only bounded-curvature path. -/
inductive Word where
  | lsl
  | rsr
  | lsr
  | rsl
  | rlr
  | lrl
  deriving DecidableEq

/-- First primitive in a canonical Dubins word. -/
def Word.first : Word → Primitive
  | .lsl | .lsr | .lrl => .left
  | .rsr | .rsl | .rlr => .right

/-- Second primitive in a canonical Dubins word. -/
def Word.second : Word → Primitive
  | .lsl | .rsr | .lsr | .rsl => .straight
  | .rlr => .left
  | .lrl => .right

/-- Third primitive in a canonical Dubins word. -/
def Word.third : Word → Primitive
  | .lsl | .rsl | .lrl => .left
  | .rsr | .lsr | .rlr => .right

/-- The signed curvature of one elementary motion for turning radius `ρ`. -/
def primitiveControl (ρ : ℝ) : Primitive → ℝ
  | .left => ρ⁻¹
  | .straight => 0
  | .right => -ρ⁻¹

/-- The piecewise-constant control for a three-segment word with first two durations `a` and `b`.
The third segment occupies the remainder of the trajectory's duration. -/
def wordControl (ρ : ℝ) (w : Word) (a b : ℝ) (t : ℝ) : ℝ :=
  if t < a then primitiveControl ρ w.first
  else if t < a + b then primitiveControl ρ w.second
  else primitiveControl ρ w.third

/-- Valid segment parameters for a canonical Dubins word. Circular arcs sweep angles in `[0, 2π)`.
For `RLR` and `LRL`, the middle arc additionally sweeps an angle strictly greater than `π`;
straight segments have arbitrary nonnegative length. -/
def ValidParameters (ρ : ℝ) : Word → ℝ → ℝ → ℝ → Prop
  | .lsl, a, b, c
  | .rsr, a, b, c
  | .lsr, a, b, c
  | .rsl, a, b, c =>
      0 ≤ a ∧ a < 2 * Real.pi * ρ ∧ 0 ≤ b ∧ 0 ≤ c ∧ c < 2 * Real.pi * ρ
  | .rlr, a, b, c
  | .lrl, a, b, c =>
      0 ≤ a ∧ a < 2 * Real.pi * ρ ∧ Real.pi * ρ < b ∧ b < 2 * Real.pi * ρ ∧
        0 ≤ c ∧ c < 2 * Real.pi * ρ

/-- A trajectory has canonical Dubins form when, up to changes on a null set, its control is the
piecewise-constant control of one of the six words with valid segment parameters. Zero-length
outer arcs and straight segments encode the degenerate paths with fewer than three segments. -/
def IsCanonical (ρ : ℝ) (γ : Trajectory) : Prop :=
  ∃ (w : Word) (a b c : ℝ),
    ValidParameters ρ w a b c ∧
    γ.duration = a + b + c ∧
    γ.control =ᵐ[volume.restrict (Icc 0 γ.duration)] wordControl ρ w a b

/-- **Dubins' shortest bounded-curvature path theorem.** For every positive minimum turning radius
`ρ` and every two oriented planar poses, a shortest forward-only unit-speed admissible trajectory
exists. Every shortest trajectory is, allowing zero-length degenerate subsegments, an `LSL`,
`RSR`, `LSR`, `RSL`, `RLR`, or `LRL` path. In a three-circle path the middle circular arc sweeps an
angle in `(π, 2π)`; every other circular arc sweeps an angle in `[0, 2π)`.

The trajectory equations are the integral form of `ẋ = cos θ`, `ẏ = sin θ`, and `θ̇ = u` with
measurable `u ∈ [-1/ρ, 1/ρ]`. Headings in the endpoint poses lie in `Real.Angle = ℝ / 2πℤ`, so the
statement is on `SE(2)` rather than on its universal cover.

Sources: L. E. Dubins, *On Curves of Minimal Length with a Constraint on Average Curvature, and
with Prescribed Initial and Terminal Positions and Tangents*, American Journal of Mathematics
79(3) (1957), 497–516; S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
Section 15.3.1, equations (15.42)–(15.47). -/
theorem_wanted shortest_boundedCurvature_paths (ρ : ℝ) (hρ : 0 < ρ) (q₀ q₁ : Pose) :
    (∃ γ : Trajectory, IsShortest ρ q₀ q₁ γ) ∧
      ∀ γ : Trajectory, IsShortest ρ q₀ q₁ γ → IsCanonical ρ γ

end

end WantedExt.ComputerScience.Dubins
