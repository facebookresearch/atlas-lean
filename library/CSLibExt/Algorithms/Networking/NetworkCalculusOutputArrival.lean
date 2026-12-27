/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.NetworkCalculusExtendedBounds
import Mathlib.Tactic.Ring

/-! # Output arrival curve from minimum service

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, §1.4.1, Theorem 1.4.3 and proof.
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.NetworkCalculus.ExtendedCurve

open scoped NNReal ENNReal

/-- Finiteness of the numerator at every time makes signed deconvolution
admissible at every time, even for an infinite service curve. This condition
is sufficient, not necessary. It does not bound the supremum from above.

Derived here from the pointwise simultaneous-infinity exclusion.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Definition 3.1.13 and Theorem 1.4.3. -/
theorem deconvDomain_of_finite {α : ExtendedCurve} (β : ExtendedCurve)
    (hα : α.IsFinite) (t : ℝ) : t ∈ α.deconvDomain β :=
  fun u h => hα (t + u) h.1

/-- On nonnegative durations use the deconvolution of the arrival and
service curves; extend by zero at strictly negative times as required for
arrival curves. The `EReal.toENNReal` conversion is exact there when the
service curve starts at zero, and retains an unbounded value as `⊤`.

Derived here to package the signed expression as a nondecreasing extended curve.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Definition 3.1.13 and Theorem 1.4.3. -/
noncomputable def outputArrivalCurve (α β : ExtendedCurve) (hα : α.IsFinite) : ExtendedCurve where
  toOrderHom := {
    toFun := fun t => if t < 0 then 0 else (α.deconv β ⟨t, deconvDomain_of_finite β hα t⟩).toENNReal
    monotone' := by
      intro s t hst
      by_cases hs : s < 0
      · simp only [ite_eq_left hs]
        exact zero_le
      · simp only [ite_eq_right hs, ite_eq_right (not_lt.mpr ((le_of_not_gt hs).trans hst))]
        apply EReal.toENNReal_le_toENNReal
        apply (deconv_le_iff _ _ _).2
        intro u
        refine (EReal.sub_le_sub ?_ le_rfl).trans (le_deconv α β _ u)
        exact EReal.coe_ennreal_le_coe_ennreal_iff.2
          (α.toOrderHom.monotone (show s + (u : ℝ) ≤ t + (u : ℝ) from add_le_add hst le_rfl)) }
  zero_of_neg ht := ite_eq_left ht

/-- At every nonnegative duration the output arrival curve is exactly the
signed deconvolution, not a truncation of a negative answer. The shift
zero contributes `α(t) − β(0) = α(t) ≥ 0`.

Derived here from the shift-zero candidate in the supremum.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Theorem 1.4.3 and Definition 3.1.13. -/
theorem coe_outputArrivalCurve {α β : ExtendedCurve} (hα : α.IsFinite)
    (hβ : β 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    (outputArrivalCurve α β hα t : EReal) = α.deconv β ⟨t, deconvDomain_of_finite β hα t⟩ := by
  change ((if t < 0 then 0 else (α.deconv β ⟨t, _⟩).toENNReal : ℝ≥0∞) : EReal) = _
  rw [ite_eq_right ht.not_gt]
  apply EReal.coe_toENNReal
  have h := le_deconv α β ⟨t, deconvDomain_of_finite β hα t⟩ (0 : ℝ≥0)
  have h' : (α t : EReal) ≤ α.deconv β ⟨t, deconvDomain_of_finite β hα t⟩ := by
    simpa only [NNReal.coe_zero, add_zero, hβ, EReal.coe_ennreal_zero, sub_zero] using h
  exact (EReal.coe_ennreal_nonneg _).trans h'

private theorem tsub_le_outputArrivalCurve {α β : ExtendedCurve} (hα : α.IsFinite)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ≥0) :
    α (t + u) - β u ≤ outputArrivalCurve α β hα t := by
  have h := EReal.toENNReal_le_toENNReal
    (le_deconv α β ⟨t, deconvDomain_of_finite β hα t⟩ u)
  rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
    EReal.toENNReal_coe, EReal.toENNReal_coe] at h
  change _ ≤ if t < 0 then 0 else (α.deconv β ⟨t, _⟩).toENNReal
  rwa [ite_eq_right ht.not_gt]

/-- The output bound can be computed as a supremum of nonnegative
truncated differences on nonnegative durations. With `β(0) = 0` the
signed supremum is already nonnegative, so this representation changes
neither finite values nor an infinite supremum.

Derived here from the signed deconvolution by comparing every shift.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, Theorem 1.4.3 and Definition 3.1.13. -/
theorem outputArrivalCurve_apply {α β : ExtendedCurve} (hα : α.IsFinite)
    (hβ : β 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    outputArrivalCurve α β hα t = ⨆ u : ℝ≥0, α (t + u) - β u := by
  apply le_antisymm
  · apply EReal.coe_ennreal_le_coe_ennreal_iff.1
    rw [coe_outputArrivalCurve hα hβ ht]
    apply (deconv_le_iff _ _ _).2
    intro u
    let x : EReal := (α (t + u) : EReal) - (β u : EReal)
    have hx : x.toENNReal = α (t + u) - β u := by
      dsimp [x]
      rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _),
        EReal.toENNReal_coe, EReal.toENNReal_coe]
    calc x ≤ (x.toENNReal : EReal) := by rw [EReal.coe_toENNReal_eq_max]; exact le_max_right ..
      _ ≤ ((⨆ v : ℝ≥0, α (t + v) - β v : ℝ≥0∞) : EReal) := by
        rw [hx]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.2
          (le_iSup (fun v : ℝ≥0 => α (t + v) - β v) u)
  · exact iSup_le (tsub_le_outputArrivalCurve hα ht)

/-- The output of a cumulative flow pair with finite input arrival curve
`α` and minimum service curve `β` has arrival curve `α ⊘ β` on nonnegative
window lengths. The bound can be infinite. The no-early-departure part of
`IsCumulativePair` is used at the later endpoint of the window.

Derived here by bounding every candidate at the service convolution's
infimum, so neither continuity nor an attained optimum is needed.

Source: Le Boudec and Thiran, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>,
2022 online edition, §1.4 and Theorem 1.4.3, pp. 23–24. -/
theorem outputArrivalCurve_isArrivalFor {R D α β : ExtendedCurve}
    (hFlow : R.IsCumulativePair D) (hα : α.IsFinite) (hArr : α.IsArrivalFor R)
    (hServ : β.IsServiceFor R D) : (outputArrivalCurve α β hα).IsArrivalFor D := by
  intro s t hs hst
  let a := outputArrivalCurve α β hα (t - s)
  have ha : R t - a ≤ R.conv β s := by
    apply (le_conv_iff R β hs).2
    intro u hu
    have hsu : 0 ≤ s - u := sub_nonneg.mpr hu.2
    have hsut : s - u ≤ t := (sub_le_self _ hu.1).trans hst
    have hαu := tsub_le_outputArrivalCurve (β := β) hα (sub_nonneg.mpr hst) ⟨u, hu.1⟩
    have hLen : t - (s - u) = (t - s) + u := by ring
    have hR : R t ≤ R (s - u) + α ((t - s) + u) :=
      tsub_le_iff_left.mp (by simpa only [hLen] using hArr (s - u) t hsu hsut)
    have hαu' : α ((t - s) + u) ≤ β u + a := tsub_le_iff_left.mp hαu
    apply tsub_le_iff_right.mpr
    calc R t ≤ R (s - u) + α ((t - s) + u) := hR
      _ ≤ R (s - u) + (β u + a) := add_le_add le_rfl hαu'
      _ = (R (s - u) + β u) + a := (add_assoc _ _ _).symm
  apply tsub_le_iff_left.mpr
  calc D t ≤ R t := hFlow.2.2 t
    _ ≤ R.conv β s + a := tsub_le_iff_right.mp ha
    _ ≤ D s + a := add_le_add (hServ.2 s hs) le_rfl

end Cslib.Algorithms.Networking.NetworkCalculus.ExtendedCurve
