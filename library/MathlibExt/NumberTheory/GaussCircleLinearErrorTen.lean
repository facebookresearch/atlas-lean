/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gauss's explicit linear error bound for lattice points in a disk

## References
* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210313121153id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf),
  Theorem 2.2, p. 15.
-/

noncomputable section

namespace MetaMathlibExt
open Set Complex MeasureTheory
private def lattice (u : ℤ × ℤ) : ℂ := ⟨u.1,u.2⟩
private def cell (u : ℤ × ℤ) : Set ℂ := measurableEquivRealProd ⁻¹'
  ((Ico ((u.1:ℝ)-1/2) (u.1+1/2)) ×ˢ (Ico ((u.2:ℝ)-1/2) (u.2+1/2)))
private lemma cell_meas (u : ℤ × ℤ) : MeasurableSet (cell u) :=
  measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
private lemma cell_vol (u : ℤ × ℤ) : volume (cell u) = 1 := by
  rw [cell, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  rw [MeasureTheory.Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico]
  ring_nf; simp
private def nearest (z : ℂ) : ℤ × ℤ := (⌊z.re + 1/2⌋,⌊z.im + 1/2⌋)
private lemma cell_iff (u : ℤ × ℤ) (z : ℂ) : z ∈ cell u ↔ nearest z = u := by
  change (_ ≤ z.re ∧ z.re < _) ∧ (_ ≤ z.im ∧ z.im < _) ↔ _
  rw [Prod.ext_iff]; change _ ↔ ⌊z.re + 1/2⌋ = u.1 ∧ ⌊z.im + 1/2⌋ = u.2
  rw [Int.floor_eq_iff, Int.floor_eq_iff]; constructor <;> rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
private lemma near_dist {u : ℤ × ℤ} {z : ℂ} (h : z ∈ cell u) : ‖z-lattice u‖ ≤ 1 := by
  change (_ ≤ z.re ∧ z.re < _) ∧ (_ ≤ z.im ∧ z.im < _) at h
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := h
  have H := Complex.sq_norm (z-lattice u)
  rw [normSq_apply,sub_re,sub_im] at H
  change ‖z-lattice u‖^2 = (z.re-u.1)*(z.re-u.1)+(z.im-u.2)*(z.im-u.2) at H
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b.le),
    mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr d.le)]
private lemma disk_finite {r : ℝ} : Set.Finite {u : ℤ × ℤ | ‖lattice u‖ ≤ r} := by
  apply ((Set.finite_Icc (-⌈r⌉) ⌈r⌉).prod (Set.finite_Icc (-⌈r⌉) ⌈r⌉)).subset
  intro u hu; change ‖lattice u‖ ≤ r at hu
  have re := (abs_re_le_norm (lattice u)).trans (hu.trans (Int.le_ceil _))
  have im := (abs_im_le_norm (lattice u)).trans (hu.trans (Int.le_ceil _))
  change |(u.1:ℝ)| ≤ _ at re; change |(u.2:ℝ)| ≤ _ at im
  have a := abs_le.mp re; have b := abs_le.mp im
  exact ⟨⟨by exact_mod_cast a.1,by exact_mod_cast a.2⟩,
    ⟨by exact_mod_cast b.1,by exact_mod_cast b.2⟩⟩
private lemma ball_real {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0:ℂ) r)).toReal = Real.pi*r^2 := by
  rw [Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr]
  change r^2*Real.pi = _; ring

/-- **Gauss's circle discrepancy is at most ten times the radius for radii at least seven.**
For a real radius $r\ge7$, let $L(r)$ count the ordered integer pairs in the closed disk
$x^2+y^2\le r^2$, including the origin. Then $|L(r)-\pi r^2|\le 10r$.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210313121153id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf),
Theorem 2.2 (Gauss), p. 15. -/
public theorem gauss_circle_linear_error_ten (r : ℝ) (hr : 7 ≤ r) :
    |(({u : ℤ × ℤ | (u.1:ℝ)^2 + (u.2:ℝ)^2 ≤ r^2} : Set (ℤ × ℤ)).ncard : ℝ) - Real.pi*r^2| ≤
      10*r := by
  classical
  let s := (disk_finite (r := r)).toFinset
  let U := ⋃ u ∈ s, cell u
  have hs (u : ℤ × ℤ) : u ∈ s ↔ ‖lattice u‖ ≤ r := Set.Finite.mem_toFinset _
  have vol : volume U = s.card := by
    rw [show volume U = _ from measure_biUnion_finset (f := cell) (s := s) (by
      intro i _ j _ h; apply Set.disjoint_left.mpr; intro z zi zj
      exact h (((cell_iff _ _).mp zi).symm.trans ((cell_iff _ _).mp zj))) (fun u _ ↦ cell_meas u)]
    simp [cell_vol]
  have outer : U ⊆ Metric.closedBall (0:ℂ) (r+1) := by
    intro z hz; obtain ⟨u,hu,hz⟩ := Set.mem_iUnion₂.mp hz
    rw [Metric.mem_closedBall,dist_zero_right]
    have h := norm_add_le (z-lattice u) (lattice u); rw [sub_add_cancel] at h
    linarith [near_dist hz,(hs u).mp hu]
  have inner : Metric.closedBall (0:ℂ) (r-1) ⊆ U := by
    intro z hz; rw [Metric.mem_closedBall,dist_zero_right] at hz
    have hc := (cell_iff (nearest z) z).mpr rfl
    apply Set.mem_iUnion₂.mpr; refine ⟨nearest z,(hs _).mpr ?_,hc⟩
    have h := norm_sub_le z (z-lattice (nearest z)); rw [sub_sub_cancel] at h
    linarith [near_dist hc]
  have hi := ENNReal.toReal_mono (show volume U ≠ ⊤ by rw [vol]; simp) (measure_mono inner)
  have ho := ENNReal.toReal_mono (measure_closedBall_lt_top (μ := volume)).ne (measure_mono outer)
  rw [vol,ENNReal.toReal_natCast,ball_real (by linarith)] at hi ho
  have E : {u : ℤ × ℤ | (u.1:ℝ)^2+(u.2:ℝ)^2 ≤ r^2} = (s : Set _) := by
    ext u; rw [Finset.mem_coe,hs]; change _ ≤ _ ↔ _
    have h := Complex.sq_norm (lattice u); simp only [normSq_apply] at h
    change ‖lattice u‖^2 = (u.1:ℝ)*u.1+(u.2:ℝ)*u.2 at h
    constructor <;> intro H <;> nlinarith [norm_nonneg (lattice u)]
  rw [E,Set.ncard_coe_finset,abs_le]; have hp := Real.pi_lt_four
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hp.le (show 0 ≤ r by linarith),Real.pi_pos]

end MetaMathlibExt
