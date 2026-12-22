/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fixed string under a spatially uniform cosine force

The forced wave equation, its cosine ansatz and the separate problem from rest.

## i. Overview

The displacement is a function of position and then time. The equation is imposed for
positive times only. The cosine ansatz and the initial conditions are separate restrictions
on solutions, not cumulative requirements.

## ii. Key results

* `IsUniformlyDrivenString` specifies the field equation, regularity and fixed ends.
* `IsCosineResponse` tests a spatial profile at the driving frequency.
* `IsDrivenStringFromRest` adds the two initial conditions to the field equation.

## iii. Table of contents

- A. Driven-string problem

## iv. References

- [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (§4.7, p. 243; §5.3.1, pp. 286–287)][lebl2026diffyqs].
-/

@[expose] public section

namespace PhyslibExt.ClassicalMechanics.WaveEquation

open Set

/-! ## A. Driven-string problem -/

/-- **Fixed string under a spatially uniform cosine force.** The length `L`, wave speed `a`
and angular frequency `w` are positive. The displacement `y` is continuous on the closed
spatial interval for positive times and jointly `C²` in the interior. At each positive time
it vanishes at both ends and satisfies `y_tt = a² y_xx + F₀ cos(w t)` at interior points.
The force per unit mass has arbitrary real amplitude `F₀`. The regularity is part of the
classical solution convention of the roadmap page.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.7, p. 243; §5.3.1, (5.6)–(5.7), p. 286)][lebl2026diffyqs]. -/
def IsUniformlyDrivenString (L a w F₀ : ℝ) (y : ℝ → ℝ → ℝ) : Prop :=
  0 < L ∧ 0 < a ∧ 0 < w ∧
  ContinuousOn (fun p : ℝ × ℝ => y p.1 p.2) (Icc 0 L ×ˢ Ioi 0) ∧
  ContDiffOn ℝ 2 (fun p : ℝ × ℝ => y p.1 p.2) (Ioo 0 L ×ˢ Ioi 0) ∧
  (∀ t > 0, y 0 t = 0 ∧ y L t = 0) ∧
  ∀ x ∈ Ioo 0 L, ∀ t > 0,
    iteratedDeriv 2 (y x) t = a ^ 2 * iteratedDeriv 2 (fun z => y z t) x + F₀ * Real.cos (w * t)

/-- A cosine particular response for the uniformly driven string: the field with spatial
profile `X` and time factor `cos(w t)` satisfies `IsUniformlyDrivenString`. Length, speed and
angular frequency are positive. For positive times the field is continuous up to the fixed
ends and jointly `C²` in the interior, where it solves the forced equation. No initial
conditions are required.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§5.3.1, (5.7) and the ansatz following (5.8), pp. 286–287)][lebl2026diffyqs]. -/
def IsCosineResponse (L a w F₀ : ℝ) (X : ℝ → ℝ) : Prop :=
  IsUniformlyDrivenString L a w F₀ (fun x t => X x * Real.cos (w * t))

/-- The uniformly driven fixed string with positive length, speed and angular frequency,
starting from rest. The field satisfies `IsUniformlyDrivenString`: for positive times it is
continuous up to the fixed ends and jointly `C²` in the interior, where it solves the forced
equation. At time zero the displacement and its right time derivative vanish for `0 < x < L`.
The corner values are not prescribed. No cosine ansatz is required.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.7, p. 243; §5.3.1, (5.7)–(5.8), pp. 286–287)][lebl2026diffyqs]. -/
def IsDrivenStringFromRest (L a w F₀ : ℝ) (y : ℝ → ℝ → ℝ) : Prop :=
  IsUniformlyDrivenString L a w F₀ y ∧
  ∀ x ∈ Ioo 0 L, y x 0 = 0 ∧ HasDerivWithinAt (y x) 0 (Ici 0) 0

end PhyslibExt.ClassicalMechanics.WaveEquation
