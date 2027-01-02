/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Three regions for a wall faster than the wave

The worked example of the wave equation $9u_{tt} = u_{xx}$ on $x > -t$ with
sinusoidal initial data and a wall at $x = -t$ receding faster than the wave: the
d'Alembert profiles and the explicit continuous solution on its three open regions,
with its regularity and derivative-jump claims.
-/

@[expose] public section

namespace WantedExt.Analysis.WallFasterThanWaveWanted

open Set

open Classical in
/-- **Three regions for a wall faster than the wave.** For the equation $9u_{tt} = u_{xx}$
on the half-plane $x > -t$, with initial data $u(x, 0) = 4\sin(3x)$ and
$u_t(x, 0) = -2\cos(3x)$ for $x > 0$ and wall conditions $u = u_x = 0$ at $x = -t$ for
$t > 0$: with the d'Alembert splitting $u(x, t) = F(x + t/3) + G(x - t/3)$, the normalized
profiles $F(s) = \sin(3s)$ and $G(s) = 3\sin(3s)$ for $s > 0$ and $0$ for $s < 0$ give the
continuous solution $u(x, t) = \sin(3x+t) + 3\sin(3x-t)$ for $x > |t|/3$,
$u(x, t) = \sin(3x+t)$ for $t > 0$ and $-t/3 < x < t/3$, and $u = 0$ for $t > 0$ and
$-t < x < -t/3$. The field is continuous for $t > 0$, twice continuously differentiable
with $9u_{tt} = u_{xx}$ in each of the three open regions, its first derivatives jump
across $x = t/3$ and $x = -t/3$, and for $t < 0$ the whole spatial domain lies in the
first region.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346,
snapshot of 7 June 2021 (§2.6.1, worked Example 2.6.7, (2.6.28)–(2.6.34), pp. 73–74)
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=84). -/
public theorem_wanted wallFasterThanWave_threeRegions :
    let F : ℝ → ℝ := fun s => if 0 < s then Real.sin (3 * s) else 0
    let G : ℝ → ℝ := fun s => if 0 < s then 3 * Real.sin (3 * s) else 0
    let u : ℝ → ℝ → ℝ := fun x t => F (x + t / 3) + G (x - t / 3)
    let dom : Set (ℝ × ℝ) := {p | -p.2 < p.1}
    let r1 : Set (ℝ × ℝ) := {p | |p.2| / 3 < p.1}
    let r2 : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ -p.2 / 3 < p.1 ∧ p.1 < p.2 / 3}
    let r3 : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ -p.2 < p.1 ∧ p.1 < -p.2 / 3}
    let wave (x t : ℝ) : Prop :=
      9 * iteratedDeriv 2 (u x) t = iteratedDeriv 2 (fun y => u y t) x
    (∀ s, 0 < s → F s = Real.sin (3 * s)) ∧
    (∀ s, s < 0 → F s = 0) ∧
    (∀ s, 0 < s → G s = 3 * Real.sin (3 * s)) ∧
    (∀ s, s < 0 → G s = 0) ∧
    (∀ x t, u x t = F (x + t / 3) + G (x - t / 3)) ∧
    (∀ x t, (x, t) ∈ r1 → u x t = Real.sin (3 * x + t) + 3 * Real.sin (3 * x - t)) ∧
    (∀ x t, (x, t) ∈ r2 → u x t = Real.sin (3 * x + t)) ∧
    (∀ x t, (x, t) ∈ r3 → u x t = 0) ∧
    (∀ x t, (x, t) ∈ r1 → wave x t) ∧
    (∀ x t, (x, t) ∈ r2 → wave x t) ∧
    (∀ x t, (x, t) ∈ r3 → wave x t) ∧
    (∀ x, 0 < x → u x 0 = 4 * Real.sin (3 * x) ∧ deriv (u x) 0 = -2 * Real.cos (3 * x)) ∧
    (∀ t, 0 < t → u (-t) t = 0 ∧ deriv (fun y => u y t) (-t) = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) {p | 0 < p.2 ∧ p ∈ dom} ∧
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) r1 ∧
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) r2 ∧
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => u p.1 p.2) r3 ∧
    (IsOpen r1 ∧ IsOpen r2 ∧ IsOpen r3) ∧
    (∀ t, 0 < t →
      derivWithin (fun y => u y t) (Iio (t / 3)) (t / 3) ≠
        derivWithin (fun y => u y t) (Ioi (t / 3)) (t / 3)) ∧
    (∀ t, 0 < t →
      derivWithin (fun y => u y t) (Iio (-t / 3)) (-t / 3) ≠
        derivWithin (fun y => u y t) (Ioi (-t / 3)) (-t / 3)) ∧
    (∀ x, 0 < x →
      derivWithin (u x) (Iio (3 * x)) (3 * x) ≠ derivWithin (u x) (Ioi (3 * x)) (3 * x)) ∧
    (∀ x, x < 0 →
      derivWithin (u x) (Iio (-3 * x)) (-3 * x) ≠
        derivWithin (u x) (Ioi (-3 * x)) (-3 * x)) ∧
    ∀ p, p.2 < 0 → p ∈ dom → p ∈ r1

end WantedExt.Analysis.WallFasterThanWaveWanted
