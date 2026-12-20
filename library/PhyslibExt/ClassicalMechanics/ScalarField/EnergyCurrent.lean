/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs

/-!
# Energy current for time translations of a scalar field

## i. Overview

For a real scalar field `φ` on the plane with coordinates `(t, x)` and a first-order Lagrangian
density `L(u, v, w)`, the canonical time-translation current is the pair
`(φ_t * L_v - L, φ_t * L_w)`, evaluated at `(φ, φ_t, φ_x)`. No field equation is assumed.

## ii. Key results

- `PhyslibExt.ClassicalMechanics.ScalarField.timeTranslationCurrent`: the current.

## iii. Table of contents

- A. The time-translation current

## iv. References

- David Tong, *Classical Field Theory*, §§1.3.1–1.3.2, Eqs. (1.36)–(1.44).
-/

@[expose] public section

namespace PhyslibExt.ClassicalMechanics.ScalarField

/-! ## A. The time-translation current -/

/-- **Energy current for time translations of a scalar field.** Let `φ` be a real scalar field
on the plane with coordinates `(t, x)`, and `L(u, v, w)` a real first-order Lagrangian density
with no explicit time dependence. At a point `p`, put `φ_t` and `φ_x` for the Fréchet derivative
of `φ` at `p` applied to `(1, 0)` and `(0, 1)`, and `z = (φ p, φ_t, φ_x)`; write `L_v` and `L_w`
for the Fréchet derivative of `L` at `z` applied to `(0, 1, 0)` and `(0, 0, 1)`. The canonical
time-translation current at `p` is the ordered pair `(e, j)` with `e = φ_t * L_v - L z` and
`j = φ_t * L_w`. A Fréchet derivative is zero where the function is not differentiable.

The first component is energy per unit length, and the second is energy per unit time crossing a
point toward increasing `x`. The time coordinate is `t`, not `ct`.

Source: David Tong, *Classical Field Theory*, §§1.3.1–1.3.2, Eqs. (1.36)–(1.44). -/
noncomputable def timeTranslationCurrent (φ : ℝ × ℝ → ℝ) (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  let v := fderiv ℝ φ p (1, 0)
  let w := fderiv ℝ φ p (0, 1)
  let z : ℝ × ℝ × ℝ := (φ p, v, w)
  (v * fderiv ℝ L z (0, 1, 0) - L z, v * fderiv ℝ L z (0, 0, 1))

end PhyslibExt.ClassicalMechanics.ScalarField
