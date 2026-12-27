/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Elasticity.BeamModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right-hinge constraints on a unit beam

Use the two right-end conditions to eliminate the exponential term of the reduced profile.

## i. Overview

After the left hinge has removed the even terms, the remaining profile combines a
hyperbolic sine and a sine. At the right hinge their curvatures have opposite signs
relative to their displacements. Adding the displacement to the scaled curvature
isolates the hyperbolic part. The calculation also applies to the zero profile.

## ii. Key results

* `BeamModes.rightHinge_constraints` gives the two coefficient constraints at the right hinge.

## iii. Table of contents

* A. Elimination at the right endpoint

## iv. References

* [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., v6.12
  (§5.2, p. 283, right endpoint)][lebl2026diffyqs612].
-/

namespace BeamModes

open Real

/-! ## A. Elimination at the right endpoint -/

/-- **Right-hinge constraints on the reduced spatial solution.** For a positive wavenumber
$\omega$ and real coefficients $A,C$, consider the unit-beam profile
$X(x)=A(e^{\omega x}-e^{-\omega x})+C\sin(\omega x)$. If the displacement $X(1)$
and curvature $X''(1)$ both vanish, then $A=0$ and $C\sin\omega=0$.
The sine coefficient may be zero.

Source: [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed.,
v6.12 (§5.2, p. 283, evaluation at the right hinge)][lebl2026diffyqs612]. -/
public lemma rightHinge_constraints {ω A C : ℝ} (hω : 0 < ω)
    (hvalue : A * (exp ω - exp (-ω)) + C * sin ω = 0)
    (hcurv : iteratedDeriv 2
      (fun x : ℝ => A * (exp (ω * x) - exp (-(ω * x))) + C * sin (ω * x)) 1 = 0) :
    A = 0 ∧ C * sin ω = 0 := by
  -- The exponential difference is twice the hyperbolic sine.
  have hprofile : (fun x : ℝ => A * (exp (ω * x) - exp (-(ω * x))) + C * sin (ω * x)) =
      modeFamily ω ![0, C, 0, 2 * A] := by
    funext x
    simp [modeFamily, Real.sinh_eq]
    ring
  rw [hprofile, (modeFamily_traces ω 1 ![0, C, 0, 2 * A]).2.2.1] at hcurv
  have hdiff : A * (exp ω - exp (-ω)) - C * sin ω = 0 := by
    calc
      _ = (clampedFreeMatrix (ω * 1)).mulVec ![0, C, 0, 2 * A] 2 := by
        simp [clampedFreeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Real.sinh_eq]
        ring
      _ = 0 := (mul_eq_zero.mp hcurv).resolve_left (pow_ne_zero 2 hω.ne')
  have hA : A * (exp ω - exp (-ω)) = 0 := by linarith only [hvalue, hdiff]
  have hgap : 0 < exp ω - exp (-ω) := sub_pos.mpr (exp_strictMono (neg_lt_self hω))
  rw [hA, zero_add] at hvalue
  exact ⟨(mul_eq_zero.mp hA).resolve_right hgap.ne', hvalue⟩

end BeamModes
