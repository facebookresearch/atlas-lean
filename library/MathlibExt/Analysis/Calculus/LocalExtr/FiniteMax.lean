/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The derivative of a finite maximum at a local maximum

If `fmax` dominates a family of functions `f i` near `x`, agrees with one of them at `x`, each
`f i` is differentiable at `x`, and `x` is a local maximum of `fmax`, then `fmax` is
differentiable at `x` with derivative `0`. The case of a pointwise maximum attained at every
point, with each `f i` of class `C¹` at `x`, is a special case.

## Main declarations

* `IsLocalMax.hasDerivAt_zero_of_eq_max`
-/

@[expose] public section

open Filter Asymptotics

namespace IsLocalMax

/-- If `fmax x = f i x` for some `i`, every `f i` satisfies `f i ≤ fmax` near `x`, each `f i` is
differentiable at `x`, and `x` is a local maximum of `fmax`, then `HasDerivAt fmax 0 x`. The case
where `fmax` is a pointwise maximum attained at every point and each `f i` is `C¹` at `x` is a
special case. -/
theorem hasDerivAt_zero_of_eq_max
    {ι : Type*}
    (f : ι → ℝ → ℝ) (fmax : ℝ → ℝ) (x : ℝ)
    (hmax_eq : ∃ i, fmax x = f i x)
    (hle : ∀ i, ∀ᶠ t in nhds x, f i t ≤ fmax t)
    (hsmooth : ∀ i, DifferentiableAt ℝ (f i) x)
    (hx : IsLocalMax fmax x) :
    HasDerivAt fmax 0 x := by
  obtain ⟨i, hi⟩ := hmax_eq
  have hfi : IsLocalMax (f i) x := by
    filter_upwards [hx, hle i] with y hy hley
    calc
      f i y ≤ fmax y := hley
      _ ≤ fmax x := hy
      _ = f i x := hi
  have hdiffi : DifferentiableAt ℝ (f i) x := hsmooth i
  have hderiv : deriv (f i) x = 0 :=
    IsLocalExtr.deriv_eq_zero (Or.inr hfi)
  have hfzero : HasDerivAt (f i) 0 x := by
    simpa [hderiv] using hdiffi.hasDerivAt
  have ho :
      (fun y : ℝ => f i y - f i x) =o[nhds x]
        (fun y : ℝ => y - x) := by
    simpa using hfzero.isLittleO
  have hdom :
      Asymptotics.IsBigOWith 1 (nhds x)
        (fun y : ℝ => fmax y - fmax x)
        (fun y : ℝ => f i y - f i x) := by
    rw [Asymptotics.isBigOWith_iff]
    filter_upwards [hx, hle i] with y hy hley
    have hiy : f i y ≤ f i x := by
      calc
        f i y ≤ fmax y := hley
        _ ≤ fmax x := hy
        _ = f i x := hi
    simp only [one_mul, Real.norm_eq_abs]
    rw [abs_of_nonpos (sub_nonpos.mpr hy)]
    rw [abs_of_nonpos (sub_nonpos.mpr hiy)]
    linarith [hley]
  have hFo :
      (fun y : ℝ => fmax y - fmax x) =o[nhds x]
        (fun y : ℝ => y - x) := by
    exact hdom.isBigO.trans_isLittleO ho
  apply hasFDerivAt_iff_isLittleO.mpr
  simpa using hFo

end IsLocalMax
