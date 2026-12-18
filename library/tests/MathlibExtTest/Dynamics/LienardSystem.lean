/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.LienardSystem

/-!
# Tests for the planar Liénard system

* The two components of the field are $y - f(x)$ and $-x$.
* When $f(0) = 0$, as in the source's setting, the origin is an equilibrium.
* With $f = 1$, outside that setting, the field at the origin is $(-1, 0)$, so the origin is no
  equilibrium.
* With $f = 0$ the field is the rotation $(x, y) \mapsto (y, -x)$ of the harmonic oscillator.
* With $f(x) = x^3 - x$, of van der Pol type, the field at $(1, 0)$ is $(0, -1)$.
-/

open MathlibExt.Dynamics.LienardSystem MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

namespace MathlibExtTest.Dynamics.LienardSystem

/-- The two components of the field. -/
theorem lienardField_apply (f : ℝ → ℝ) (p : Plane) :
    lienardField f p 0 = p 1 - f (p 0) ∧ lienardField f p 1 = -p 0 := by
  simp [lienardField]

/-- When `f 0 = 0`, the origin is an equilibrium. -/
theorem lienardField_zero (f : ℝ → ℝ) (h0 : f 0 = 0) : lienardField f 0 = 0 := by
  ext i
  fin_cases i <;> simp [lienardField, h0]

/-- With `f = 1`, outside the source's setting, the field at the origin is `(-1, 0)`. -/
theorem lienardField_const_one_zero : lienardField (fun _ => 1) 0 = !₂[-1, 0] := by
  ext i
  fin_cases i <;> simp [lienardField]

/-- With no damping, the field is the rotation of the harmonic oscillator. -/
theorem lienardField_const_zero (p : Plane) :
    lienardField (fun _ => 0) p = !₂[p 1, -p 0] := by
  simp [lienardField]

/-- With $f(x) = x^3 - x$, the field at $(1, 0)$ is $(0, -1)$. -/
theorem lienardField_cubic : lienardField (fun x => x ^ 3 - x) !₂[1, 0] = !₂[0, -1] := by
  ext i
  fin_cases i <;> simp [lienardField]

end MathlibExtTest.Dynamics.LienardSystem
