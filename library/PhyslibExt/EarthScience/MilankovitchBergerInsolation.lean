/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Milankovitch–Berger insolation

## i. Overview

A half-turn of true longitude reverses the solar declination. Reflecting
latitude instead gives exactly the same pair of inputs to the sunset
angle, including the polar cases.

## ii. Key results

- `insolationGeometry_add_pi`: opposite latitudes have the same geometry
  factor half a revolution apart.

## iii. Table of contents

- A. Reflection of the daily geometry factor

## iv. References

- ATLAS, *Milankovitch–Berger insolation theorem*, preamble and item 3.
-/

namespace EarthScience

open Real

/-! ## A. Reflection of the daily geometry factor -/

/-- The geometric part of daily insolation, with the polar-night branch
taking precedence when the Sun stays on the horizon. -/
private noncomputable def insolationGeometry (ε p l : ℝ) : ℝ :=
  let δ := arcsin (sin ε * sin l)
  let u := sin p * sin δ
  let v := cos p * cos δ
  let h := if u ≤ -v then 0 else if v ≤ u then π else arccos (-u / v)
  h * u + v * sin h

private lemma insolationGeometry_add_pi (ε p l : ℝ) :
    insolationGeometry ε p (l + π) = insolationGeometry ε (-p) l := by
  simp only [insolationGeometry, sin_add_pi, mul_neg, arcsin_neg, sin_neg, cos_neg, neg_mul]

private lemma insolationGeometry_periodic (ε p : ℝ) :
    Function.Periodic (insolationGeometry ε p) (2 * π) := by
  intro l
  rw [two_mul, ← add_assoc, insolationGeometry_add_pi, insolationGeometry_add_pi, neg_neg]

end EarthScience
