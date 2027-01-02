/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recovery of a point value from a weighted integral

On the unit interval, the value of a continuously differentiable function at a point, minus its
average against a weight of total integral one, is the integral of its derivative against a kernel
made of partial integrals of the weight.
-/

open MeasureTheory Set

namespace WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted

/-- **Recovery of a point value from a weighted integral.** Let $w : [0,1] \to \mathbb{R}$ be
continuous with $\int_0^1 w(s)\,ds = 1$, and let $x \in [0,1]$. Define the kernel
$K_x(t) = \int_0^t w(s)\,ds$ for $t \le x$ and $K_x(t) = -\int_t^1 w(s)\,ds$ for $t > x$. Then
every $u : [0,1] \to \mathbb{C}$ that is continuously differentiable on $[0,1]$ satisfies

$$u(x) - \int_0^1 w(t)\,u(t)\,dt = \int_0^1 K_x(t)\,u'(t)\,dt.$$

Here $w$ and $u$ are functions on $\mathbb{R}$ of which only the values on $[0,1]$ matter, and
$u'$ is the derivative of $u$ on $\mathbb{R}$: at each interior point of $[0,1]$ it is the
derivative of $u$ on $[0,1]$, and the two endpoints do not change the integral. All integrals are
oriented interval integrals for Lebesgue measure.

Source: J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, §10.4,
Lemma 10.24, pp. 265–266 (not read; unverified). -/
public theorem sub_integral_mul_eq_integral_kernel_mul_deriv {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (hw_int : ∫ s in (0 : ℝ)..1, w s = 1)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let K : ℝ → ℝ := fun t ↦ if t ≤ x then ∫ s in (0 : ℝ)..t, w s else -∫ s in t..1, w s
    u x - ∫ t in (0 : ℝ)..1, (w t : ℂ) * u t = ∫ t in (0 : ℝ)..1, (K t : ℂ) * deriv u t := by
  intro K
  have hwc : ContinuousOn (fun s ↦ (w s : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hw
  have hwi : IntegrableOn (fun s ↦ (w s : ℂ)) (Icc 0 1) := hwc.integrableOn_Icc
  -- At interior points the ordinary derivative agrees with the continuous derivative within.
  have hd : IntegrableOn (deriv u) (Icc 0 1) := by
    have hc := hu.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    exact fun t ht ↦ derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hftc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∫ t in Icc (0 : ℝ) 1, (Iic s).indicator (deriv u) t = u s - u 0 := by
    have hcut : Icc (0 : ℝ) 1 ∩ Iic s = Icc 0 s := by
      ext t
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iic, hcut, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.1]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hu.continuousOn.mono (Icc_subset_Icc_right hs.2))
    · exact fun t ht ↦ (hu.differentiableOn_one.differentiableAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))).hasDerivAt
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
      exact hd.mono_set (Icc_subset_Icc_right hs.2)
  -- Integrate over the triangle 0 ≤ t ≤ s ≤ 1, first in t and then in s.
  let F (s t : ℝ) := (Iic s).indicator (fun r ↦ (w s : ℂ) * deriv u r) t
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Icc 0 1)).prod (volume.restrict (Icc 0 1))) :=
    (Integrable.mul_prod hwi hd).indicator
      (show MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} from
        (isClosed_le continuous_snd continuous_fst).measurableSet)
  have htriangle : (∫ s in Icc (0 : ℝ) 1, ∫ t in Icc (0 : ℝ) 1, F s t) =
      (∫ s in Icc (0 : ℝ) 1, (w s : ℂ) * u s) - u 0 := by
    calc
      _ = ∫ s in Icc (0 : ℝ) 1, ((w s : ℂ) * u s - (w s : ℂ) * u 0) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        simp only [F, indicator_mul_right, integral_const_mul, hftc s hs, mul_sub]
      _ = _ := by
        have hwu : IntegrableOn (fun s ↦ (w s : ℂ) * u s) (Icc 0 1) :=
          (hwc.mul hu.continuousOn).integrableOn_Icc
        rw [integral_sub hwu (Integrable.mul_const hwi (u 0)),
          integral_mul_const, integral_complex_ofReal, integral_Icc_eq_integral_Ioc (f := w),
          ← intervalIntegral.integral_of_le zero_le_one, hw_int, Complex.ofReal_one, one_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← sub_sub_sub_cancel_right (u x) _ (u 0), ← hftc x hx, ← htriangle,
    integral_integral_swap hF,
    ← integral_sub (g := fun t ↦ ∫ s in Icc (0 : ℝ) 1, F s t)
      (hd.indicator measurableSet_Iic) hF.integral_prod_right]
  -- In the other order, the section of the triangle at t carries the weight from t to 1.
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hcut : Icc (0 : ℝ) 1 ∩ Ici t = Icc t 1 := by
    ext s
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨ht.1.trans h.1, h.2⟩, h.1⟩⟩
  change (Iic x).indicator (deriv u) t -
    (∫ s in Icc (0 : ℝ) 1, (Ici t).indicator (fun r ↦ (w r : ℂ) * deriv u t) s) = _
  rw [setIntegral_indicator measurableSet_Ici, hcut, integral_mul_const, integral_complex_ofReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2]
  by_cases htx : t ≤ x
  · have hsum := intervalIntegral.integral_add_adjacent_intervals
      ((hw.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1 (μ := volume))
      ((hw.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
    rw [hw_int] at hsum
    simp [K, htx, eq_sub_of_add_eq hsum, sub_mul]
  · simp [K, htx]

end WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted
