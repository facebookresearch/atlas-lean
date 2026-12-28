/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A thin slice of the Euclidean unit ball

In coordinates along a given unit vector, a slab is contained in a cylinder. An inscribed
cylinder bounds the ratio between the volumes of unit balls in consecutive dimensions.
-/

namespace MathlibExt.GraphTheory.RamseyTuranK4

open Metric MeasureTheory Set
open scoped InnerProductSpace

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem slicing_coordinates {d : ℕ} (u : Space (d + 1)) (hu : ‖u‖ = 1) :
    ∃ f : Space (d + 1) → ℝ × Space d, MeasurePreserving f volume volume ∧
      ∀ x, (f x).1 = ⟪u, x⟫_ℝ ∧ ‖x‖ ^ 2 = (f x).1 ^ 2 + ‖(f x).2‖ ^ 2 := by
  let v : Space (d + 1) := EuclideanSpace.single 0 1
  let L := (ℝ ∙ (u - v))ᗮ.reflection
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single]
  have hL : L u = v := Submodule.reflection_sub (hu.trans hv.symm)
  let f (x : Space (d + 1)) : ℝ × Space d := ((L x) 0, WithLp.toLp 2 (fun j ↦ (L x) j.succ))
  refine ⟨f, ?_, ?_⟩
  · have mp := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin d))).comp <|
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).comp <|
          (PiLp.volume_preserving_ofLp (Fin (d + 1))).comp L.measurePreserving
    convert mp using 1
    ext x : 1
    simp [f, Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  · intro x
    constructor
    · simp [f, ← L.inner_map_map u x, hL, v, EuclideanSpace.inner_single_left]
    · dsimp [f]
      nth_rw 1 [← L.norm_map x]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]

/-- **Volume of an equatorial slab.** In dimension $h>0$, let $B$ be the closed Euclidean
unit ball and $u$ a unit vector. For $a\ge0$ the proportion of $B$ with inner product against
$u$ between zero and $a$ is at most $a\sqrt{2h}$. -/
public theorem slab_volume_le {h : ℕ} (hh : 0 < h) {u : EuclideanSpace ℝ (Fin h)}
    (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    volume.real (closedBall 0 1 ∩ {x | inner ℝ u x ∈ Icc 0 a}) ≤
      a * √(2 * h) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin h)) 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨f, hf, hcoord⟩ := slicing_coordinates u hu
  let B := closedBall (0 : Space (d + 1)) 1
  let T (r : ℝ) := closedBall (0 : Space d) r
  let cyl (l b r : ℝ) := f ⁻¹' (Icc l b ×ˢ T r)
  have hm (l b r : ℝ) : MeasurableSet (Icc l b ×ˢ T r) :=
    measurableSet_Icc.prod measurableSet_closedBall
  have hcyl (l b r : ℝ) (hl : l ≤ b) : volume.real (cyl l b r) =
      (b - l) * volume.real (T r) := by
    dsimp only [cyl]
    rw [hf.measureReal_preimage (hm l b r).nullMeasurableSet]
    change (volume.prod volume).real _ = _
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le hl]
  have hfin (l b r : ℝ) : volume (cyl l b r) ≠ ⊤ := by
    dsimp only [cyl]
    rw [hf.measure_preimage (hm l b r).nullMeasurableSet]
    change (volume.prod volume) _ ≠ ⊤
    rw [Measure.prod_prod]
    exact (ENNReal.mul_lt_top isCompact_Icc.measure_lt_top measure_closedBall_lt_top).ne
  let k : ℝ := √(2 * (d + 1 : ℕ))
  let t := k⁻¹
  let R := 1 - t ^ 2
  have hk : 0 < k := by dsimp [k]; positivity
  have ht : 0 < t := inv_pos.mpr hk
  have hk2 : k ^ 2 = 2 * ((d : ℝ) + 1) := by
    dsimp only [k]
    rw [Real.sq_sqrt (by positivity), Nat.cast_add_one]
  have ht2 : t ^ 2 * (2 * ((d : ℝ) + 1)) = 1 := by
    rw [← hk2]; simp [t, hk.ne']
  have htsq : t ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (Nat.cast_nonneg (α := ℝ) d)]
  have hR : 0 ≤ R := sub_nonneg.mpr htsq
  have hR2 : R ^ 2 + t ^ 2 ≤ 1 := by
    dsimp [R]; nlinarith only [mul_nonneg hR (sq_nonneg t)]
  have hin : cyl (-t) t R ⊆ B := by
    intro x hx
    obtain ⟨⟨hxlo, hxhi⟩, hxR⟩ := hx
    change dist (f x).2 0 ≤ R at hxR
    rw [dist_zero_right] at hxR
    change dist x 0 ≤ 1
    rw [dist_zero_right]
    nlinarith only [(hcoord x).2, sq_le_sq' hxlo hxhi, pow_le_pow_left₀ (norm_nonneg _) hxR 2,
      hR2, norm_nonneg x]
  have hlow := measureReal_mono (μ := volume) hin (by exact measure_closedBall_lt_top.ne)
  rw [hcyl _ _ _ (by linarith), show volume.real (T R) = R ^ d * volume.real (T 1) by
    simpa only [T, finrank_euclideanSpace_fin] using
      Measure.addHaar_real_closedBall' volume (0 : Space d) hR] at hlow
  have hpow : 1 / 2 ≤ R ^ d := by
    have hber := one_add_mul_le_pow (a := -(t ^ 2)) (by linarith) d
    dsimp [R]; rw [← sub_eq_add_neg] at hber
    nlinarith only [ht2, hber, sq_nonneg t]
  have hvol : volume.real (T 1) ≤ k * volume.real B := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
      (measureReal_nonneg (μ := volume) (s := T 1))) ht.le
    have hk' : t * k = 1 := inv_mul_cancel₀ hk.ne'
    calc
      _ = k * (t * volume.real (T 1)) := by linear_combination -(volume.real (T 1)) * hk'
      _ ≤ _ := by gcongr; linarith only [h, hlow]
  have hout : (closedBall 0 1 ∩ {x | inner ℝ u x ∈ Icc 0 a}) ⊆ cyl 0 a 1 := by
    intro x hx
    refine ⟨(hcoord x).1.symm ▸ hx.2, ?_⟩
    have hx₁ : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    change dist (f x).2 0 ≤ 1
    rw [dist_zero_right]
    nlinarith only [(hcoord x).2, sq_nonneg (f x).1, pow_le_pow_left₀ (norm_nonneg _) hx₁ 2,
      norm_nonneg (f x).2]
  have hupper := measureReal_mono (μ := volume) hout (hfin 0 a 1)
  rw [hcyl _ _ _ ha, sub_zero] at hupper
  calc _ ≤ _ := hupper
       _ ≤ a * (k * volume.real B) := mul_le_mul_of_nonneg_left hvol ha
       _ = _ := by rw [← mul_assoc]

end MathlibExt.GraphTheory.RamseyTuranK4
