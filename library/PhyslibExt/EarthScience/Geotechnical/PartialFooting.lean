/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.EarthScience.Geotechnical.WinklerFullContact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular pressure under a wall footing in partial contact

The area and first moment of a triangular pressure diagram determine equilibrium about the toe.

## i. Overview

Consider a unit strip of a rigid wall on a flat rectangular footing of width $B$. Geometry and
loading are uniform along the wall, and end effects are neglected. Forces and moments are per
unit length of wall. The effective normal force $N$ acts outside the middle third but inside
the base. Its signed eccentricity $e$ from the center depends on the transverse axis, whereas
its distance $B/2-|e|$ from the toe does not.

Measure $x$ from the toe toward the heel. The interface can carry compression but no tension.
Pressure falls linearly from $P$ at the toe to zero at $b$ and stays zero up to the heel.
Only the contact interval contributes to the two integrals, taken with length measure.

## ii. Key results

- `EarthScience.PartialFooting.equilibrium` states the force and toe-moment balances.
- `EarthScience.PartialFooting.pressure_profile` gives both branches and nonnegativity.
- `EarthScience.PartialFooting.pressure_integrals` evaluates the force and toe moment.
- `EarthScience.PartialFooting.equilibrium_iff` tests a proposed contact width and toe pressure.

## iii. Table of contents

- A. Contact pressure and equilibrium
- B. The compressed interval and the unloaded part of the base
- C. Resultant and moment about the toe

## iv. References

The model and the related reading are listed separately under `equilibrium`. The integral
formulas and the test for an admissible pair are derived here.
-/

@[expose] public noncomputable section

namespace EarthScience.PartialFooting

open Set

/-! ## A. Contact pressure and equilibrium -/

/-- Effective contact pressure at distance $x$ from the toe toward the heel. For contact width
$b>0$ and toe pressure $P>0$ it is $P(1-x/b)$ on $[0,b]$ and zero elsewhere. The value outside
the base is a zero extension. The physical restrictions on the parameters are in `equilibrium`. -/
def pressure (b P x : ℝ) : ℝ := if x ∈ Icc 0 b then P * (1 - x / b) else 0

/-- Equilibrium of a rigid rectangular wall footing in partial contact, per unit wall length.
The base width $B$ and normal force $N$ are positive, and the signed eccentricity satisfies
$B/6<|e|<B/2$. For a contact width $0<b<B$ and toe pressure $P>0$, the integral of `pressure`
over $[0,b]$ must equal $N$ and its first moment about the toe must equal $N(B/2-|e|)$.

Source: [U.S. Army Corps of Engineers, *Retaining and Flood Walls* (EM 1110-2-2502,
29 September 1989, §3-9a–b, pp. 3-9 and 3-11, and Glossary, Kern, for equilibrium, the effective
normal resultant at the centroid, linear pressure, the middle third and the triangular pressure
diagram with compression from the toe)][usace1989retaining] (not read; unverified).

Source: [U.S. Army Corps of Engineers, *Stability Analysis of Concrete Structures* (EM 1110-2-2100,
1 December 2005, related reading only)][usace2005stability] (not read; unverified). -/
def equilibrium (B N e b P : ℝ) : Prop :=
  0 < B ∧ 0 < N ∧ B / 6 < |e| ∧ |e| < B / 2 ∧ 0 < b ∧ b < B ∧ 0 < P ∧
    (∫ x in (0 : ℝ)..b, pressure b P x) = N ∧
    (∫ x in (0 : ℝ)..b, x * pressure b P x) = N * (B / 2 - |e|)

variable {B N e b P : ℝ}

/-! ## B. The compressed interval and the unloaded part of the base -/

/-- With $b,P>0$, pressure is nonnegative for $x\ge0$, equals $P(1-x/b)$ up to $b$ and vanishes
beyond $b$. On the contact interval alone the formula is `EarthScience.footingPressure` with
parameters $(P/b,b/2,-1)$ in the centered coordinate $x-b/2$. This is an algebraic identification,
not a full-contact assumption on the whole footing. -/
lemma pressure_profile (hb : 0 < b) (hP : 0 < P) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ pressure b P x ∧
    (x ≤ b → pressure b P x = P * (1 - x / b) ∧
      pressure b P x = footingPressure (P / b) (b / 2) (-1) (x - b / 2)) ∧
    (b < x → pressure b P x = 0) := by
  rcases le_or_gt x b with h | h
  · rw [pressure, ite_eq_left (show x ∈ Icc 0 b from ⟨hx, h⟩)]
    refine ⟨mul_nonneg hP.le (sub_nonneg.mpr ((div_le_one hb).mpr h)),
      fun _ => ⟨rfl, ?_⟩, fun h' => (h.not_gt h').elim⟩
    unfold footingPressure
    field_simp
    ring
  · simp [pressure, h.not_ge]

/-! ## C. Resultant and moment about the toe -/

/-- For $b>0$ and any real $P$, the area is $Pb/2$ and the first moment about the toe is
$Pb^2/6$. These evaluations use `integral_quadratic` on the contact interval. -/
lemma pressure_integrals (hb : 0 < b) (P : ℝ) :
    (∫ x in (0 : ℝ)..b, pressure b P x) = P * b / 2 ∧
    (∫ x in (0 : ℝ)..b, x * pressure b P x) = P * b ^ 2 / 6 := by
  have hq (x : ℝ) (hx : x ∈ uIcc 0 b) : pressure b P x = P * (1 - x / b) := by
    rw [uIcc_of_le hb.le] at hx
    exact ite_eq_left hx
  constructor
  · have h (x : ℝ) (hx : x ∈ uIcc 0 b) :
        pressure b P x = P + (-P / b) * x + 0 * x ^ 2 := by
      rw [hq x hx]
      ring
    rw [intervalIntegral.integral_congr h, integral_quadratic]
    field_simp
    ring
  · have h (x : ℝ) (hx : x ∈ uIcc 0 b) :
        x * pressure b P x = 0 + P * x + (-P / b) * x ^ 2 := by
      rw [hq x hx]
      ring
    rw [intervalIntegral.integral_congr h, integral_quadratic]
    field_simp
    ring

/-- Given $B,N>0$ and $B/6<|e|<B/2$, a proposed pair $0<b<B$, $P>0$ satisfies both equilibrium
conditions if and only if $b=3(B/2-|e|)$ and $P=2N/b$. This is derived from `pressure_integrals`. -/
lemma equilibrium_iff (hB : 0 < B) (hN : 0 < N) (he : B / 6 < |e|) (he' : |e| < B / 2)
    (hb : 0 < b) (hb' : b < B) (hP : 0 < P) :
    equilibrium B N e b P ↔ b = 3 * (B / 2 - |e|) ∧ P = 2 * N / b := by
  obtain ⟨ha, hm⟩ := pressure_integrals hb P
  simp only [equilibrium, hB, hN, he, he', hb, hb', hP, ha, hm, true_and]
  rw [show P * b ^ 2 / 6 = P * b / 2 * (b / 3) by ring]
  constructor
  · rintro ⟨force, moment⟩
    rw [force, mul_right_inj' hN.ne'] at moment
    exact ⟨by linarith, (eq_div_iff hb.ne').mpr (by linarith)⟩
  · rintro ⟨width, peak⟩
    have force : P * b / 2 = N := by rw [peak, div_mul_cancel₀ _ hb.ne']; ring
    exact ⟨force, by rw [force, width]; ring⟩

end EarthScience.PartialFooting
