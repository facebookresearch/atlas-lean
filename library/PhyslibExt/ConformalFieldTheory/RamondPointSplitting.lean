/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ramond stress expectation from point splitting

The complex derivative in the second variable of the subtracted Ramond fermion kernel.

## i. Overview

Use the chiral Ramond contraction `(z+w)/(2√z√w(z-w))`, the plane contraction
`1/(z-w)`, and `T = -(1/2) :χ∂χ:`. The individual complex square roots specify a consistent
branch on the product of slit planes. Point splitting differentiates the difference of
these kernels in the second complex variable `w`. This is an analytic-kernel model; a
Ramond representation or a twist-field operator requires separate results.

## ii. Key results

* `subtractedContraction_eq_regular`: for nonzero `z` and `w`, the subtracted kernel
  equals `(√z - √w) / (2√z√w(√z + √w))`.
* `deriv_subtractedContraction`: for `z ≠ 0` and `w` in the slit plane, the derivative
  in `w` equals `regularDerivative z w`.
* `splitStress_self`: for `z` in the slit plane, the stress at coincidence is `1/(16z²)`.
* `ramondStress_limit` and `ramondStress_punctured_limit`: the same value is the limit
  as `w → z`, on the full and punctured complex neighbourhoods respectively.

## iii. Table of contents

* A. The fermion kernels.
* B. The normal-order subtraction and its derivative.
* C. The stress point-splitting limit.

## iv. References

* [P. Ginsparg, *Applied Conformal Field Theory*
  (§6.2, (6.9)–(6.10), pp. 74–75)][ginsparg1988appliedcft]. Ginsparg uses the negative
  fermion kernel and positive stress prefactor; `χ = iψ` gives the normalization here.

Related bosonic work is credited to Fedor K. Popov and Leonardo Rastelli's LeanVOA:
[the twisted-Heisenberg conformal-mode calculation][leanvoa-heis].

[leanvoa-heis]:
  https://github.com/Fedor-Popov/Lean_VOA/blob/b38cd3d/VOA/Moonshine/HeisenbergTwistedModuleL0.lean
Mathlib's complex square-root derivative API is by Chris Birkbeck.
No code from LeanVOA is copied here.
The positive-kernel conversion `χ = iψ`, separate principal-root branch, closed subtraction
and derivative formulas, and slit-plane analytic extension are derived here.
-/

@[expose] public section

namespace ConformalFieldTheory.Ramond

open Filter
open scoped Topology

/-! ## A. The fermion kernels -/

/-- The Ramond two-point kernel `(z + w) / (2√z√w(z - w))`, using the principal
square root `Complex.sqrt` separately at each of the two complex points.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§6.2, (6.9), p. 74)]
[ginsparg1988appliedcft] gives the negative fermion kernel. The conversion `χ = iψ`,
separate principal-root branch and totalized values at singular points are defined here.
-/
noncomputable def ramondContraction (z w : ℂ) : ℂ :=
  (z + w) / (2 * Complex.sqrt z * Complex.sqrt w * (z - w))

/-- The Ramond contraction with the positive plane kernel `1/(z - w)` subtracted.

Source: Derived here by subtracting the positive plane kernel from the chosen Ramond
kernel; the subtraction convention follows the point-split stress on Ginsparg p. 74.
-/
noncomputable def subtractedContraction (z w : ℂ) : ℂ :=
  ramondContraction z w - (z - w)⁻¹

/-- The expression `(√z - √w) / (2√z√w(√z + √w))` for the subtracted kernel,
using the principal square roots separately.

Source: The closed subtraction expression with separate principal roots is defined here
and its equality to the subtracted kernel at nonzero points is derived here.
-/
noncomputable def regularContraction (z w : ℂ) : ℂ :=
  (Complex.sqrt z - Complex.sqrt w) /
    (2 * Complex.sqrt z * Complex.sqrt w * (Complex.sqrt z + Complex.sqrt w))

/-- The expression `-(s² + 2st - t²) / (4st³(s + t)²)`, with `s = √z` and `t = √w`
the principal roots. It is the derivative in `w` of the subtracted kernel for
`z ≠ 0` and `w ∈ Complex.slitPlane`.

Source: The closed formula and nonzero/slit-plane domain are derived here from Mathlib’s
complex derivative of the principal square root, credited to Chris Birkbeck.
-/
noncomputable def regularDerivative (z w : ℂ) : ℂ :=
  -(Complex.sqrt z ^ 2 + 2 * Complex.sqrt z * Complex.sqrt w - Complex.sqrt w ^ 2) /
    (4 * Complex.sqrt z * Complex.sqrt w ^ 3 * (Complex.sqrt z + Complex.sqrt w) ^ 2)

/-- The point-split stress `-(1/2) ∂_w (G_R(z,w) - 1/(z - w))`, with `G_R` the
Ramond contraction and Mathlib's complex `deriv` acting in the second variable `w`.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§6.2, p. 74)]
[ginsparg1988appliedcft] defines the point-split stress with the negative fermion kernel.
The conversion `χ = iψ`, sign and explicit second-variable derivative are defined here.
-/
noncomputable def splitStress (z w : ℂ) : ℂ :=
  (-1 / 2 : ℂ) * deriv (subtractedContraction z) w

/-! ## B. The normal-order subtraction and its derivative -/

private lemma sqrt_square (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simpa only [Complex.sqrt, Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)

private lemma sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  apply hz
  rw [← sqrt_square z, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private lemma sqrt_sum_ne_zero {z w : ℂ} (hz : z ≠ 0) :
    Complex.sqrt z + Complex.sqrt w ≠ 0 := by
  intro h
  have ht : Complex.sqrt w = -Complex.sqrt z := by
    calc
      Complex.sqrt w = (Complex.sqrt z + Complex.sqrt w) - Complex.sqrt z := by ring
      _ = -Complex.sqrt z := by rw [h, zero_sub]
  have hzw : z = w := by
    calc
      z = Complex.sqrt z ^ 2 := (sqrt_square z).symm
      _ = (-Complex.sqrt z) ^ 2 := by ring
      _ = Complex.sqrt w ^ 2 := by rw [ht]
      _ = w := sqrt_square w
  subst w
  have htwo : (2 : ℂ) * Complex.sqrt z = 0 := by
    calc
      (2 : ℂ) * Complex.sqrt z = Complex.sqrt z + Complex.sqrt z := by ring
      _ = 0 := h
  exact sqrt_ne_zero hz ((mul_eq_zero.mp htwo).resolve_left (by norm_num))

/-- For any complex `z` and `w`, exchanging the two insertions negates the Ramond kernel.

Source: Derived here from the explicit kernel with separate principal roots, including
its totalized singular values; no hypothesis on `z,w` is needed.
-/
theorem ramondContraction_skew (z w : ℂ) :
    ramondContraction z w = -ramondContraction w z := by
  have hden : 2 * Complex.sqrt w * Complex.sqrt z * (w - z) =
      -(2 * Complex.sqrt z * Complex.sqrt w * (z - w)) := by ring
  simp only [ramondContraction, hden, div_neg, neg_neg, add_comm w z]

private lemma subtraction_identity (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0)
    (hsep : s ^ 2 - t ^ 2 ≠ 0) :
    (s ^ 2 + t ^ 2) / (2 * s * t * (s ^ 2 - t ^ 2)) - (s ^ 2 - t ^ 2)⁻¹ =
      (s - t) / (2 * s * t * (s + t)) := by
  have hsum : s + t ≠ 0 := by
    intro h
    apply hsep
    calc
      s ^ 2 - t ^ 2 = (s - t) * (s + t) := by ring
      _ = 0 := by rw [h, mul_zero]
  field_simp [hs, ht, hsum, hsep]
  ring

/-- For nonzero complex `z` and `w`, the subtracted kernel equals
`(√z - √w) / (2√z√w(√z + √w))`, with principal roots taken separately.

For `z = w`, both expressions are zero under Lean's totalized division convention.

Source: The Ramond kernel is given in
[P. Ginsparg, *Applied Conformal Field Theory*
(§6.2, (6.9), p. 74)][ginsparg1988appliedcft], converted to the positive plane-kernel
convention by `χ = iψ`. The closed subtraction formula and coincidence convention are derived here.
-/
lemma subtractedContraction_eq_regular {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    subtractedContraction z w = regularContraction z w := by
  by_cases hzw : z = w
  · subst w
    simp [subtractedContraction, ramondContraction, regularContraction]
  · have hsep : Complex.sqrt z ^ 2 - Complex.sqrt w ^ 2 ≠ 0 := by
      simpa only [sqrt_square] using sub_ne_zero.mpr hzw
    simpa only [subtractedContraction, ramondContraction, regularContraction, sqrt_square]
      using subtraction_identity (Complex.sqrt z) (Complex.sqrt w)
        (sqrt_ne_zero hz) (sqrt_ne_zero hw) hsep

private lemma hasDerivAt_sqrt_half {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt (1 / (2 * Complex.sqrt w)) w := by
  refine (Complex.hasDerivAt_sqrt hw).congr_deriv ?_
  rw [neg_div, one_div, Complex.cpow_neg]
  change (Complex.sqrt w)⁻¹ / 2 = 1 / (2 * Complex.sqrt w)
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]

/-- For `z ≠ 0` and `w` in `Complex.slitPlane`, the regular expression has complex
derivative `regularDerivative z w` in its second variable at `w`.
The derivative's closed form is derived here from the principal square-root derivative.

Source: Derived here from the explicit regular expression and Mathlib’s principal-root
complex derivative; this formula and extended domain are not stated in the source.
-/
lemma hasDerivAt_regularContraction {z w : ℂ} (hz : z ≠ 0)
    (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (regularContraction z) (regularDerivative z w) w := by
  have hs := sqrt_ne_zero hz
  have ht := sqrt_ne_zero (Complex.slitPlane_ne_zero hw)
  have hsum : Complex.sqrt z + Complex.sqrt w ≠ 0 := sqrt_sum_ne_zero hz
  have hroot := hasDerivAt_sqrt_half hw
  have hnum := (hasDerivAt_const w (Complex.sqrt z)).sub hroot
  have hden := (hroot.const_mul (2 * Complex.sqrt z)).mul
    ((hasDerivAt_const w (Complex.sqrt z)).add hroot)
  have hnonzero : 2 * Complex.sqrt z * Complex.sqrt w *
      (Complex.sqrt z + Complex.sqrt w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) ht) hsum
  have h := hnum.div hden hnonzero
  change HasDerivAt (regularContraction z) _ w at h
  refine h.congr_deriv ?_
  dsimp [regularDerivative]
  field_simp [hs, ht, hsum]
  ring

/-- For `z ≠ 0` and `w` in `Complex.slitPlane`, the subtracted kernel has complex
derivative `regularDerivative z w` in its second variable at `w`.

Source: The Ramond kernel is given in
[P. Ginsparg, *Applied Conformal Field Theory*
(§6.2, (6.9), p. 74)][ginsparg1988appliedcft], converted by `χ = iψ`.
The closed derivative formula and its nonzero/slit-plane domain are derived here. -/
lemma hasDerivAt_subtractedContraction {z w : ℂ} (hz : z ≠ 0)
    (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (subtractedContraction z) (regularDerivative z w) w := by
  have heq : subtractedContraction z =ᶠ[𝓝 w] regularContraction z := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with v hv
    exact subtractedContraction_eq_regular hz (Complex.slitPlane_ne_zero hv)
  exact (hasDerivAt_regularContraction hz hw).congr_of_eventuallyEq heq

/-- For `z ≠ 0` and `w` in `Complex.slitPlane`,
`deriv (subtractedContraction z) w = regularDerivative z w`.

Source: Derived here from the explicit positive kernel, its regular expression and
principal-root derivative on the stated nonzero/slit-plane domain.
-/
lemma deriv_subtractedContraction {z w : ℂ} (hz : z ≠ 0)
    (hw : w ∈ Complex.slitPlane) :
    deriv (subtractedContraction z) w = regularDerivative z w :=
  (hasDerivAt_subtractedContraction hz hw).deriv

/-! ## C. The stress point-splitting limit -/

/-- For nonzero complex `z`, `regularDerivative z z = -1/(8z²)`.

Source: Derived here from the explicit regular derivative formula and the principal-root
square identity; no slit-plane assumption is needed for this algebraic evaluation.
-/
lemma regularDerivative_self {z : ℂ} (hz : z ≠ 0) :
    regularDerivative z z = (-1 / 8 : ℂ) / z ^ 2 := by
  have hs := sqrt_ne_zero hz
  have hval : regularDerivative z z = (-1 / 8 : ℂ) / Complex.sqrt z ^ 4 := by
    dsimp [regularDerivative]
    field_simp [hs]
    ring
  have hfour : Complex.sqrt z ^ 4 = z ^ 2 := by
    calc
      Complex.sqrt z ^ 4 = (Complex.sqrt z ^ 2) ^ 2 := by ring
      _ = z ^ 2 := by rw [sqrt_square]
  rw [hval, hfour]

/-- For `z` in `Complex.slitPlane`, the point-split stress satisfies
`splitStress z z = 1/(16z²)`.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§6.2, (6.10) and the stress display after it, pp. 74–75)][ginsparg1988appliedcft].
The positive-kernel conversion, separate principal-root branch and slit-plane analytic
version are derived here from the explicit kernel.
-/
theorem splitStress_self {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    splitStress z z = (1 / 16 : ℂ) / z ^ 2 := by
  rw [splitStress, deriv_subtractedContraction (Complex.slitPlane_ne_zero hz) hz,
    regularDerivative_self (Complex.slitPlane_ne_zero hz)]
  ring

private lemma continuousAt_regularDerivative {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt (regularDerivative z) z := by
  have hs := sqrt_ne_zero (Complex.slitPlane_ne_zero hz)
  have hsum : Complex.sqrt z + Complex.sqrt z ≠ 0 :=
    sqrt_sum_ne_zero (Complex.slitPlane_ne_zero hz)
  have hroot := (Complex.hasDerivAt_sqrt hz).continuousAt
  have hnum : ContinuousAt (fun w : ℂ => Complex.sqrt z ^ 2 +
      2 * Complex.sqrt z * Complex.sqrt w - Complex.sqrt w ^ 2) z :=
    ((continuousAt_const.pow 2).add
      ((continuousAt_const.mul continuousAt_const).mul hroot)).sub (hroot.pow 2)
  have hden : ContinuousAt (fun w : ℂ => 4 * Complex.sqrt z * Complex.sqrt w ^ 3 *
      (Complex.sqrt z + Complex.sqrt w) ^ 2) z :=
    ((continuousAt_const.mul continuousAt_const).mul (hroot.pow 3)).mul
      ((continuousAt_const.add hroot).pow 2)
  have hnonzero : 4 * Complex.sqrt z * Complex.sqrt z ^ 3 *
      (Complex.sqrt z + Complex.sqrt z) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero 3 hs))
      (pow_ne_zero 2 hsum)
  have h := hnum.neg.div hden hnonzero
  change ContinuousAt (regularDerivative z) z at h
  exact h

/-- For `z` in `Complex.slitPlane`, `splitStress z w` tends to `1/(16z²)` as the
second complex variable `w → z` on the full neighbourhood of `z`.

Source: [P. Ginsparg, *Applied Conformal Field Theory* (§6.2, pp. 74–75)]
[ginsparg1988appliedcft] supplies the point-split stress normalization and scalar value.
The positive-kernel conversion, principal-root branch and full slit-plane limit are derived here.
-/
lemma ramondStress_limit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Tendsto (splitStress z) (𝓝 z) (𝓝 ((1 / 16 : ℂ) / z ^ 2)) := by
  have hc : ContinuousAt (fun w : ℂ => (-1 / 2 : ℂ) * regularDerivative z w) z :=
    continuousAt_const.mul (continuousAt_regularDerivative hz)
  have h := hc.tendsto
  change Tendsto (fun w => (-1 / 2 : ℂ) * regularDerivative z w) (𝓝 z)
    (𝓝 ((-1 / 2 : ℂ) * regularDerivative z z)) at h
  have hval : (-1 / 2 : ℂ) * regularDerivative z z = (1 / 16 : ℂ) / z ^ 2 := by
    rw [regularDerivative_self (Complex.slitPlane_ne_zero hz)]
    ring
  rw [hval] at h
  have heq : splitStress z =ᶠ[𝓝 z] fun w => (-1 / 2 : ℂ) * regularDerivative z w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    rw [splitStress, deriv_subtractedContraction (Complex.slitPlane_ne_zero hz) hw]
  exact h.congr' heq.symm

/-- For `z` in `Complex.slitPlane`, `splitStress z w` tends to `1/(16z²)` as the
second complex variable `w → z` on the punctured neighbourhood of `z`.

The result concerns the analytic Ramond kernel; a full twist-field representation is a separate
construction.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§6.2, (6.10) and the stress display after it, pp. 74–75)][ginsparg1988appliedcft].
The positive-kernel conversion, separate principal-root branch and slit-plane analytic
version are derived here from the explicit kernel.
-/
theorem ramondStress_punctured_limit {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Tendsto (splitStress z) (𝓝[≠] z) (𝓝 ((1 / 16 : ℂ) / z ^ 2)) :=
  (ramondStress_limit hz).mono_left inf_le_left

end ConformalFieldTheory.Ramond
