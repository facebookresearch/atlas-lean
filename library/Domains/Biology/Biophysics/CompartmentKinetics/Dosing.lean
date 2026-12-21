/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Periodic dosing trajectory

A fixed-spacing periodic dosing schedule (`tau > 0`, dose `D`,
decay rate `k`) defines an amount trajectory by finite dose sums;
between events it is the post-dose amount decayed freely. No
differentiability at dose jumps is claimed.
-/

@[expose] public section

open Finset

namespace MathlibExt.Biology.Biophysics.CompartmentKinetics.Dosing

/-- The amount just after dose `n` in the fixed-spacing trajectory:
the sum of the first `n + 1` doses, each decayed from its event
time to `n * tau`. This is the event-time value of the trajectory
in `periodic_amount_decay`. -/
noncomputable def postDoseAmount (D k tau : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    D * Real.exp (-k * ((n : ℝ) * tau - (i : ℝ) * tau))

/-- **Factorization of the periodic-dose sum at a fixed natural floor.** For any real
`D, k, tau, t` and natural number `n` with `⌊t / tau⌋₊ = n`, the exponential sum
`∑ i ∈ range (⌊t / tau⌋₊ + 1), D * exp (-k * (t - i * tau))` factors as
`exp (-k * (t - n * tau)) * postDoseAmount D k tau n`. (In Lean, real division by `0` gives `0`
and `⌊x⌋₊ = 0` for `x ≤ 0`, so the algebraic factorization holds for arbitrary real `tau, t`.)
When `tau > 0` and `t ≥ 0`, the condition `⌊t / tau⌋₊ = n` says `t` lies in the dosing window
`[n * tau, (n + 1) * tau)`, and the sum is the amount just after the `n`-th dose decayed freely
over `t - n * tau` (with the `i = n` term `D * exp 0 = D` included at `t = n * tau`). -/
lemma periodic_amount_decay {D k tau t : ℝ} (n : ℕ)
    (hfloor : ⌊t / tau⌋₊ = n) :
    (∑ i ∈ Finset.range (⌊t / tau⌋₊ + 1),
      D * Real.exp (-k * (t - i * tau))) =
      Real.exp (-k * (t - n * tau)) * postDoseAmount D k tau n := by
  rw [hfloor, postDoseAmount, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : -k * (t - (i : ℝ) * tau) =
      -k * (t - (n : ℝ) * tau) + -k * ((n : ℝ) * tau - (i : ℝ) * tau) := by
    ring
  rw [h, Real.exp_add]
  ring

end MathlibExt.Biology.Biophysics.CompartmentKinetics.Dosing
