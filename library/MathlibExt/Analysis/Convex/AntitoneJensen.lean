/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Slope

/-!
# Jensen's inequality for convex antitone functions on `(0, b]`

Let `f` be convex and antitone on the half-open interval `(0, b]` and let `R` take values in
`(0, b]` on `[0, T]`, `T > 0`. Then the time average satisfies Jensen's inequality

  `T * f ((∫ t in 0..T, R t) / T) ≤ ∫ t in 0..T, f (R t)`,

provided `R` and `f ∘ R` are interval integrable on `[0, T]`.

Mathlib's `ConvexOn.map_set_average_le` asks for a closed domain on which `f` is continuous.
The domain `(0, b]` is not closed, and `f` may be unbounded near `0` (for instance
`f x = 1 / x`), so that lemma does not apply directly. The proof here uses a supporting line
at the average: antitonicity bounds the left secant slopes by `0`, so their supremum exists.

## Main results

* `mul_le_intervalIntegral_comp_of_convexOn_antitoneOn_Ioc`: Jensen's inequality for the time
  average, for `T > 0`, `f` convex and antitone on `(0, b]`, `R` with values in `(0, b]` on
  `[0, T]`, and `R`, `f ∘ R` interval integrable on `[0, T]`.
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace MetaMathlibExt.ConvexAntitone

/-- A convex function that is antitone on `(0, b]` has a supporting line of slope `s ≤ 0` at
every `m ∈ (0, b]`. -/
private theorem exists_add_mul_sub_le_of_convexOn_antitoneOn_Ioc {f : ℝ → ℝ} {b m : ℝ}
    (hf : ConvexOn ℝ (Ioc 0 b) f) (hfa : AntitoneOn f (Ioc 0 b)) (hm : m ∈ Ioc 0 b) :
    ∃ s ≤ 0, ∀ y ∈ Ioc 0 b, f m + s * (y - m) ≤ f y := by
  set S : Set ℝ := (fun x => (f m - f x) / (m - x)) '' Ioo 0 m with hS
  have hne : S.Nonempty := ⟨_, mem_image_of_mem _ (⟨half_pos hm.1, half_lt_self hm.1⟩ :
    m / 2 ∈ Ioo 0 m)⟩
  have hbdd : ∀ z ∈ S, z ≤ 0 := by
    rintro z ⟨x, hx, rfl⟩
    have hxm : x ≤ m := hx.2.le
    have hle : f m ≤ f x := hfa ⟨hx.1, hxm.trans hm.2⟩ hm hxm
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hx.2])
  have hS0 : sSup S ≤ 0 := csSup_le hne hbdd
  refine ⟨sSup S, hS0, fun y hy => ?_⟩
  rcases lt_trichotomy y m with hym | rfl | hmy
  · have hmem : (f m - f y) / (m - y) ∈ S := mem_image_of_mem _ ⟨hy.1, hym⟩
    have hle : (f m - f y) / (m - y) ≤ sSup S := le_csSup ⟨0, hbdd⟩ hmem
    have hpos : 0 < m - y := by linarith
    rw [div_le_iff₀ hpos] at hle
    nlinarith
  · simp
  · have hle : sSup S ≤ (f y - f m) / (y - m) := by
      refine csSup_le hne ?_
      rintro z ⟨x, hx, rfl⟩
      exact hf.slope_mono_adjacent ⟨hx.1, hx.2.le.trans hm.2⟩ hy hx.2 hmy
    have hpos : 0 < y - m := by linarith
    rw [le_div_iff₀ hpos] at hle
    linarith

/-- **Jensen's inequality for a convex antitone function of a path in `(0, b]`.** Let `f` be
convex and antitone on `(0, b]`, let `T > 0`, and let `R t ∈ (0, b]` for every `t ∈ [0, T]`.
If `R` and `f ∘ R` are interval integrable on `[0, T]`, then
`T * f ((∫ t in 0..T, R t) / T) ≤ ∫ t in 0..T, f (R t)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-A, proof of
Proposition 1 (Jensen's inequality for the time average of a convex function of the effective
reproduction number). -/
theorem mul_le_intervalIntegral_comp_of_convexOn_antitoneOn_Ioc {f R : ℝ → ℝ} {b T : ℝ}
    (hT : 0 < T) (hf : ConvexOn ℝ (Ioc 0 b) f) (hfa : AntitoneOn f (Ioc 0 b))
    (hR : ∀ t ∈ Icc 0 T, R t ∈ Ioc 0 b) (hRi : IntervalIntegrable R volume 0 T)
    (hfi : IntervalIntegrable (fun t => f (R t)) volume 0 T) :
    T * f ((∫ t in 0..T, R t) / T) ≤ ∫ t in 0..T, f (R t) := by
  set m := (∫ t in 0..T, R t) / T with hmdef
  have hpos : 0 < ∫ t in 0..T, R t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hRi
      (fun t ht => (hR t ⟨ht.1.le, ht.2.le⟩).1) hT
  have hleb : ∫ t in 0..T, R t ≤ T * b := by
    have := intervalIntegral.integral_mono_on hT.le hRi intervalIntegrable_const
      (fun t ht => (hR t ht).2)
    simpa [mul_comm] using this
  have hm : m ∈ Ioc 0 b := by
    refine ⟨div_pos hpos hT, ?_⟩
    rw [hmdef, div_le_iff₀ hT]
    linarith
  obtain ⟨s, -, hs⟩ := exists_add_mul_sub_le_of_convexOn_antitoneOn_Ioc hf hfa hm
  have hlin : IntervalIntegrable (fun t => f m + s * (R t - m)) volume 0 T :=
    intervalIntegrable_const.add ((hRi.sub intervalIntegrable_const).const_mul s)
  have hmono : ∫ t in 0..T, (f m + s * (R t - m)) ≤ ∫ t in 0..T, f (R t) :=
    intervalIntegral.integral_mono_on hT.le hlin hfi fun t ht => hs (R t) (hR t ht)
  have heval : ∫ t in 0..T, (f m + s * (R t - m)) = T * f m := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hRi.sub intervalIntegrable_const).const_mul s), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hRi intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hmdef]
    field_simp
    ring
  linarith

end MetaMathlibExt.ConvexAntitone
