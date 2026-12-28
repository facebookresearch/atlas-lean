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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recovery of a point value from a weighted integral

On the unit interval, the value of a continuously differentiable function at a point, minus its
average against a weight of total integral one, is the integral of its derivative against a kernel
made of partial integrals of the weight.

## Main results

* `sub_integral_mul_eq_integral_kernel_mul_deriv` (in namespace
  `WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted`):
  for continuous `w : ℝ → ℝ` with total integral `1` on `[0, 1]`, `C¹` function
  `u : ℝ → ℂ` on `[0, 1]`, and `x ∈ [0, 1]`, the difference between `u x` and the
  `w`-weighted average of `u` equals the integral of `K t * deriv u t` over `[0, 1]`.

## References

* J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001, §10.4,
  Lemma 10.24, pp. 265–266 (not read; unverified).
-/

public section

namespace WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted

open MeasureTheory Set Filter
open scoped Topology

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
theorem sub_integral_mul_eq_integral_kernel_mul_deriv {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (hw_int : ∫ s in (0 : ℝ)..1, w s = 1)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let K : ℝ → ℝ := fun t ↦
      if t ≤ x then ∫ s in (0 : ℝ)..t, w s else -∫ s in t..1, w s
    u x - ∫ t in (0 : ℝ)..1, (w t : ℂ) * u t =
      ∫ t in (0 : ℝ)..1, (K t : ℂ) * deriv u t := by
  intro K
  let F₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, w s
  let F₂ : ℝ → ℝ := fun t ↦ -∫ s in t..1, w s
  have hF₂_eq : ∀ t, F₂ t = ∫ s in (1 : ℝ)..t, w s := fun t ↦ by
    dsimp only [F₂]
    rw [intervalIntegral.integral_symm, neg_neg]
  let G₁ : ℝ → ℂ := fun t ↦ (F₁ t : ℂ)
  let G₂ : ℝ → ℂ := fun t ↦ (F₂ t : ℂ)
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hw_int_Icc : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable w volume a b := fun a b ha hb ↦
    (hw.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hF₁_cont : ContinuousOn F₁ (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
      (by simpa [uIcc_of_le zero_le_one] using hw.integrableOn_Icc)
    simpa [uIcc_of_le zero_le_one] using h
  have hF₂_cont : ContinuousOn F₂ (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 1) (b := 0)
      (by simpa [uIcc_comm, uIcc_of_le zero_le_one] using hw.integrableOn_Icc)
    have h' : ContinuousOn (fun t ↦ ∫ s in (1 : ℝ)..t, w s) (Icc 0 1) := by
      simpa [uIcc_comm, uIcc_of_le zero_le_one] using h
    simpa only [← hF₂_eq] using h'
  have hG₁_cont : ContinuousOn G₁ (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hF₁_cont
  have hG₂_cont : ContinuousOn G₂ (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hF₂_cont
  have hdu_cont : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    hu.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have hdu_eq_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, deriv u t = derivWithin u (Icc 0 1) t :=
    fun t ht ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
  have hwu_int : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun t ↦ (w t : ℂ) * u t) volume a b := fun a b ha hb ↦
    (((Complex.continuous_ofReal.comp_continuousOn hw).mul hu.continuousOn).mono
      (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hG_du_int : ∀ {G : ℝ → ℂ}, ContinuousOn G (Icc 0 1) →
      ∀ a b, a ≤ b → a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun t ↦ G t * deriv u t) volume a b := by
    intro G hG a b hab ha hb
    have h1 : IntervalIntegrable (fun t ↦ G t * derivWithin u (Icc 0 1) t) volume a b :=
      ((hG.mul hdu_cont).mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    refine h1.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
    have hne : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht hmem
    have hIoo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt ha.1 hmem.1, lt_of_lt_of_le (lt_of_le_of_ne hmem.2 ht) hb.2⟩
    simp [hdu_eq_Ioo t hIoo]
  have hw_sm : ∀ t ∈ Ioo (0 : ℝ) 1, StronglyMeasurableAtFilter w (𝓝 t) volume :=
    fun t ht ↦ (hw.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hF₁_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F₁ (w t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right (hw_int_Icc 0 t h0_mem (Ioo_subset_Icc_self ht))
      (hw_sm t ht) (hw.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hF₂_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F₂ (w t) t := fun t ht ↦ by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hw_int_Icc 1 t h1_mem (Ioo_subset_Icc_self ht))
      (hw_sm t ht) (hw.continuousAt (Icc_mem_nhds ht.1 ht.2))
    simpa only [← hF₂_eq] using h
  have hu_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (deriv u t) t := fun t ht ↦
    ((hu.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hG₁_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G₁ (w t : ℂ) t := fun t ht ↦ by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hF₁_deriv t ht)
    convert h using 1
    · rfl
    · exact (Complex.ofRealCLM_apply _).symm
  have hG₂_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G₂ (w t : ℂ) t := fun t ht ↦ by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hF₂_deriv t ht)
    convert h using 1
    · rfl
    · exact (Complex.ofRealCLM_apply _).symm
  have hftc₁ : ∫ t in (0 : ℝ)..x, ((w t : ℂ) * u t + G₁ t * deriv u t) =
      G₁ x * u x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      ((hG₁_cont.mul hu.continuousOn).mono (Icc_subset_Icc_right hx.2))
      (fun t ht ↦ by
        have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩
        exact (hG₁_deriv t ht1).mul (hu_deriv t ht1))
      ((hwu_int 0 x h0_mem hx).add (hG_du_int hG₁_cont 0 x hx.1 h0_mem hx))
    simpa [G₁, F₁] using h
  have hftc₂ : ∫ t in x..1, ((w t : ℂ) * u t + G₂ t * deriv u t) = -(G₂ x * u x) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      ((hG₂_cont.mul hu.continuousOn).mono (Icc_subset_Icc_left hx.1))
      (fun t ht ↦ by
        have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩
        exact (hG₂_deriv t ht1).mul (hu_deriv t ht1))
      ((hwu_int x 1 hx h1_mem).add (hG_du_int hG₂_cont x 1 hx.2 hx h1_mem))
    simpa [G₂, F₂] using h
  have hpart₁ : ∫ t in (0 : ℝ)..x, G₁ t * deriv u t =
      G₁ x * u x - ∫ t in (0 : ℝ)..x, (w t : ℂ) * u t := by
    rw [intervalIntegral.integral_add (hwu_int 0 x h0_mem hx)
      (hG_du_int hG₁_cont 0 x hx.1 h0_mem hx)] at hftc₁
    exact eq_sub_of_add_eq' hftc₁
  have hpart₂ : ∫ t in x..1, G₂ t * deriv u t =
      -(G₂ x * u x) - ∫ t in x..1, (w t : ℂ) * u t := by
    rw [intervalIntegral.integral_add (hwu_int x 1 hx h1_mem)
      (hG_du_int hG₂_cont x 1 hx.2 hx h1_mem)] at hftc₂
    exact eq_sub_of_add_eq' hftc₂
  have hK₁ : ∫ t in (0 : ℝ)..x, (K t : ℂ) * deriv u t =
      ∫ t in (0 : ℝ)..x, G₁ t * deriv u t := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      simp [K, G₁, F₁, ht.2]
  have hK₂ : ∫ t in x..1, (K t : ℂ) * deriv u t =
      ∫ t in x..1, G₂ t * deriv u t := by
    rw [intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      simp [K, G₂, F₂, not_le.mpr ht.1]
  have hK_int₁ : IntervalIntegrable (fun t ↦ (K t : ℂ) * deriv u t) volume 0 x := by
    refine (hG_du_int hG₁_cont 0 x hx.1 h0_mem hx).congr ?_
    intro t ht
    rw [uIoc_of_le hx.1] at ht
    simp [K, G₁, F₁, ht.2]
  have hK_int₂ : IntervalIntegrable (fun t ↦ (K t : ℂ) * deriv u t) volume x 1 := by
    refine (hG_du_int hG₂_cont x 1 hx.2 hx h1_mem).congr ?_
    intro t ht
    rw [uIoc_of_le hx.2] at ht
    simp [K, G₂, F₂, not_le.mpr ht.1]
  have hsum_G : G₁ x - G₂ x = 1 := by
    have hF : F₁ x - F₂ x = 1 := by
      dsimp only [F₁, F₂]
      rw [sub_neg_eq_add,
        intervalIntegral.integral_add_adjacent_intervals
          (hw_int_Icc 0 x h0_mem hx) (hw_int_Icc x 1 hx h1_mem),
        hw_int]
    dsimp only [G₁, G₂]
    exact_mod_cast hF
  have hwu_split :
      (∫ t in (0 : ℝ)..x, (w t : ℂ) * u t) + ∫ t in x..1, (w t : ℂ) * u t =
        ∫ t in (0 : ℝ)..1, (w t : ℂ) * u t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hwu_int 0 x h0_mem hx) (hwu_int x 1 hx h1_mem)
  rw [← intervalIntegral.integral_add_adjacent_intervals hK_int₁ hK_int₂,
    hK₁, hK₂, hpart₁, hpart₂]
  linear_combination -hsum_G * u x + hwu_split

end WantedExt.Analysis.Calculus.PointValueFromWeightedIntegralWanted
