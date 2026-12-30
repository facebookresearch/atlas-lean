/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-!
# The fourth-order spatial profile of a hinged beam at the origin

## i. Overview

For real numbers `ω`, `A`, `B`, `C` and `D`, the spatial profile
`X x = A * exp (ω * x) + B * exp (-(ω * x)) + C * sin (ω * x) + D * cos (ω * x)` of a vibrating
beam has value `A + B + D` and second derivative `ω ^ 2 * (A + B - D)` at the origin. The
derivatives are stated with `HasFDerivAt`: `X` has derivative `X'` at every point, and `X'` has
derivative `ω ^ 2 * (A + B - D)` at `0`.

## ii. Key results

- `Mechanics.HingedBeam.fourthOrderProfile_zero`: the value and the second derivative at the
  origin, for every real `ω`.
- `Mechanics.HingedBeam.fourthOrderProfile_zero_of_pos`: the same statement for `ω > 0`.

## iii. Table of contents

- A. The profile at the origin.

## iv. References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (ed. 6, version 6.12, §5.2, p. 283)][lebl2026diffyqs612] (not read; unverified).
-/

public section

namespace Mechanics.HingedBeam

open Real

/-! ## A. The profile at the origin -/

/-- **Value and second derivative of the fourth-order spatial profile at the origin, for every
frequency.** Let $\omega, A, B, C, D$ be real numbers and let $X$ be the real function with
$X(x) = Ae^{\omega x} + Be^{-\omega x} + C\sin(\omega x) + D\cos(\omega x)$ for every real $x$.
Then $X(0) = A + B + D$, and there is a function $X'$ such that $X$ has derivative $X'(x)$ at every
$x$ and $X'$ has derivative $\omega^2(A + B - D)$ at $0$; that is,
$X''(0) = \omega^2(A + B - D)$. Here a real function $f$ has derivative $c$ at $x$ when it has the
Fréchet derivative $h \mapsto c\,h$ there. This removes the assumption $\omega > 0$ from
`Mechanics.HingedBeam.fourthOrderProfile_zero_of_pos`.

Source: derived here. -/
lemma fourthOrderProfile_zero (ω A B C D : ℝ) {X : ℝ → ℝ}
    (hX : ∀ x, X x = A * exp (ω * x) + B * exp (-(ω * x)) + C * sin (ω * x) + D * cos (ω * x)) :
    X 0 = A + B + D ∧ ∃ X' : ℝ → ℝ,
      (∀ x, HasFDerivAt X (ContinuousLinearMap.toSpanSingleton ℝ (X' x)) x) ∧
        HasFDerivAt X' (ContinuousLinearMap.toSpanSingleton ℝ (ω ^ 2 * (A + B - D))) 0 := by
  obtain rfl : X = fun x => A * exp (ω * x) + B * exp (-(ω * x)) + C * sin (ω * x) +
      D * cos (ω * x) := funext hX
  have lin : ∀ x : ℝ, HasDerivAt (fun x => ω * x) ω x := fun x => by
    simpa using (hasDerivAt_id x).const_mul ω
  refine ⟨by simp, fun x => ω * (A * exp (ω * x) - B * exp (-(ω * x)) + C * cos (ω * x) -
    D * sin (ω * x)), fun x => ?_, ?_⟩
  · rw [← hasDerivAt_iff_hasFDerivAt]
    convert ((((lin x).exp.const_mul A).add ((lin x).neg.exp.const_mul B)).add
      ((lin x).sin.const_mul C)).add ((lin x).cos.const_mul D) using 1
    simp only [Pi.neg_apply]
    ring
  · rw [← hasDerivAt_iff_hasFDerivAt]
    convert (((((lin 0).exp.const_mul A).sub ((lin 0).neg.exp.const_mul B)).add
      ((lin 0).cos.const_mul C)).sub ((lin 0).sin.const_mul D)).const_mul ω using 1
    simp only [Pi.neg_apply, mul_zero, neg_zero, exp_zero, cos_zero, sin_zero]
    ring

/-- **Value and second derivative of the fourth-order spatial profile at the origin.** Let
$\omega > 0$ and $A, B, C, D$ be real, and define the profile $X$ for real $x$ by
$X(x) = Ae^{\omega x} + Be^{-\omega x} + C\sin(\omega x) + D\cos(\omega x)$. Its value and second
derivative at $x = 0$ are $X(0) = A + B + D$ and $X''(0) = \omega^2(A + B - D)$: there is a
function $X'$ such that $X$ has derivative $X'(x)$ at every $x$ and $X'$ has derivative
$\omega^2(A + B - D)$ at $0$, where a real function $f$ has derivative $c$ at $x$ when it has the
Fréchet derivative $h \mapsto c\,h$ there. The assumption $\omega > 0$ is not needed for these
values: `Mechanics.HingedBeam.fourthOrderProfile_zero` holds for every real $\omega$.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(ed. 6, version 6.12, §5.2, p. 283)][lebl2026diffyqs612] (not read; unverified). -/
lemma fourthOrderProfile_zero_of_pos {ω : ℝ} (_hω : 0 < ω) (A B C D : ℝ) {X : ℝ → ℝ}
    (hX : ∀ x, X x = A * exp (ω * x) + B * exp (-(ω * x)) + C * sin (ω * x) + D * cos (ω * x)) :
    X 0 = A + B + D ∧ ∃ X' : ℝ → ℝ,
      (∀ x, HasFDerivAt X (ContinuousLinearMap.toSpanSingleton ℝ (X' x)) x) ∧
        HasFDerivAt X' (ContinuousLinearMap.toSpanSingleton ℝ (ω ^ 2 * (A + B - D))) 0 :=
  fourthOrderProfile_zero ω A B C D hX

end Mechanics.HingedBeam
