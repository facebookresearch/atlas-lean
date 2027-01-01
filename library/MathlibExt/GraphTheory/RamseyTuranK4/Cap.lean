/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.GraphTheory.RamseyTuranK4.Slab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower bound on the area of a spherical cap

The cone over a near-hemisphere contains an open half-ball except for a thin slab.
-/

open MeasureTheory Set Metric
open scoped ENNReal Pointwise InnerProductSpace

namespace MathlibExt.GraphTheory.RamseyTuranK4

private theorem halfBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (u : E) : μ.real (ball 0 1) ≤
      2 * μ.real (ball 0 1 ∩ {x | 0 ≤ ⟪u, x⟫_ℝ}) := by
  let H := ball 0 1 ∩ {x | 0 ≤ ⟪u, x⟫_ℝ}
  let T := (fun x : E ↦ (-1 : ℝ) • x) ⁻¹' H
  have hT : μ.real T = μ.real H := by
    apply congrArg ENNReal.toReal
    simpa [T, abs_inv, abs_pow] using Measure.addHaar_preimage_smul μ (r := (-1 : ℝ))
      (by norm_num) H
  have heq : ball 0 1 = H ∪ T := by
    ext x
    simp [H, T, mem_ball, dist_zero_right, le_total 0 (inner ℝ u x), ← and_or_left]
  calc _ = μ.real (H ∪ T) := congrArg μ.real heq
       _ ≤ _ := measureReal_union_le H T
       _ = _ := by rw [hT, two_mul]

/-- **Lower bound for a spherical cap near a hemisphere.** In every positive dimension $h$, let
$0<b\le1$ and put $\varepsilon=b\sqrt h$. The closed cap of chordal radius $\sqrt2-b$ around
any unit vector has at least $1/2-2\varepsilon$ of the sphere's area. Fox, Loh and Zhao give
the sharper bound $1/2-\sqrt{2}\,\varepsilon$ for $h\ge5$; the bound here also covers
$1\le h<5$.

Source: [J. Fox, P.-S. Loh and Y. Zhao, *The critical window for the classical Ramsey–Turán
problem* (§8, Lemma 8.8)][foxLohZhao2015criticalWindow]. -/
public theorem cap_area_lower {h : ℕ} (hh : 0 < h) (u : sphere (0 : EuclideanSpace ℝ (Fin h)) 1)
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    (1 / 2 - 2 * b * √h) * (volume : Measure (EuclideanSpace ℝ (Fin h))).toSphere.real univ ≤
      (volume : Measure (EuclideanSpace ℝ (Fin h))).toSphere.real (closedBall u (√2 - b)) := by
  let E := EuclideanSpace ℝ (Fin h)
  let C := closedBall u (√2 - b)
  let S : Set E := Ioo (0 : ℝ) 1 • (Subtype.val '' C)
  let a := √2 * b
  let B := ball (0 : E) 1
  let H := B ∩ {x : E | 0 ≤ inner ℝ (u : E) x}
  let T := closedBall (0 : E) 1 ∩ {x | inner ℝ (u : E) x ∈ Icc 0 a}
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hb
  have hSB : S ⊆ B := by
    rintro _ ⟨r, hr, _, ⟨v, -, rfl⟩, rfl⟩
    simpa [B, mem_ball, norm_smul, abs_of_pos hr.1, mem_sphere_zero_iff_norm.mp v.property]
      using hr.2
  have hcover : H ⊆ T ∪ S := by
    intro x hx
    have hr : ‖x‖ < 1 := by simpa [B, mem_ball] using hx.1
    by_cases hc : inner ℝ (u : E) x ≤ a
    · exact Or.inl ⟨ball_subset_closedBall hx.1, hx.2, hc⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [ha.le] at hc
    have hr₀ := norm_pos_iff.mpr hx0
    let y : sphere (0 : E) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, hx0])⟩
    have hxy : ‖x‖ • (y : E) = x := smul_inv_smul₀ hr₀.ne' _
    have hiy : a ≤ inner ℝ (u : E) (y : E) := by
      change a ≤ inner ℝ (u : E) (‖x‖⁻¹ • x)
      rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hr₀]
      exact (mul_le_of_le_one_right ha.le hr.le).trans (le_of_not_ge hc)
    refine Or.inr ⟨‖x‖, ⟨hr₀, hr⟩, _, ⟨y, ?_, rfl⟩, hxy⟩
    change ‖(y : E) - u‖ ≤ √2 - b
    have hy := mem_sphere_zero_iff_norm.mp y.property
    rw [real_inner_comm] at hiy
    have hrad : 0 ≤ √2 - b := by linarith [Real.one_lt_sqrt_two]
    apply (sq_le_sq₀ (norm_nonneg _) hrad).mp
    rw [norm_sub_sq_real, hu, hy]
    dsimp [a] at hiy
    nlinarith only [hiy, sq_nonneg b, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hVu : volume.real (closedBall (0 : E) 1) = volume.real B := by
    simpa only [B, one_pow, one_mul] using
      Measure.addHaar_real_closedBall volume (0 : E) zero_le_one
  have hslab := slab_volume_le hh hu ha.le
  change volume.real T ≤ a * √(2 * h) * volume.real (closedBall (0 : E) 1) at hslab
  rw [hVu, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hslab
  have ha' : a * (√2 * √h) = 2 * b * √h := by
    dsimp [a]
    nlinarith only [congrArg (fun z : ℝ ↦ z * b * √h) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]
  rw [ha'] at hslab
  have hTfin : volume T ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne
  have hSfin : volume S ≠ ⊤ := measure_ne_top_of_subset hSB measure_ball_lt_top.ne
  have hH := (measureReal_mono (μ := volume) hcover
    (measure_union_lt_top hTfin.lt_top hSfin.lt_top).ne).trans (measureReal_union_le T S)
  have hhalf : volume.real B ≤ 2 * volume.real H := halfBall volume (u : E)
  have hcvol : (1 / 2 - 2 * b * √h) * volume.real B ≤ volume.real S := by
    linarith only [hhalf, hslab, hH]
  rw [Measure.toSphere_real_apply_univ, measureReal_def (s := closedBall u _),
    Measure.toSphere_apply' _ measurableSet_closedBall, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    finrank_euclideanSpace_fin]
  change _ * ((h : ℝ) * volume.real B) ≤ h * volume.real S
  linarith only [mul_le_mul_of_nonneg_left hcvol (Nat.cast_nonneg (α := ℝ) h)]

end MathlibExt.GraphTheory.RamseyTuranK4
