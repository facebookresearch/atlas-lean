/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A two-point integral mean value theorem in the complex plane

A continuous complex curve need not attain its average. The chords of a compact connected
planar set fill its closed convex hull, so two values of a curve on a compact interval are
enough to represent its average.
-/

public section

open Set Complex MeasureTheory
open scoped Real Topology

namespace MathlibExt.ComplexMeans

private lemma rotated_re (z : ℂ) (t : ℝ) :
    (z * Complex.exp (-(t : ℂ) * I)).re = ‖z‖ * Real.cos (z.arg - t) := by
  calc (z * Complex.exp (-(t : ℂ) * I)).re =
        ((‖z‖ : ℂ) * Complex.exp (((z.arg - t : ℝ) : ℂ) * I)).re := by
          rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, ← neg_mul, ← mul_assoc,
            Complex.norm_mul_exp_arg_mul_I]
       _ = _ := by simp [Complex.mul_re, Complex.exp_re]

/-- **Every point of the closed convex hull of a compact connected planar set lies on a chord.**
For a compact connected set $S$ in the complex plane, a point $p$ belongs to its closed real
convex hull if and only if there are $u,v\in S$ with $p$ on the closed segment from $u$ to $v$.
The endpoints may coincide.

Source: proved here. For the related question of representing a complex integral by one value,
see Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.9, p. 143,
https://www.jirka.org/ra/. The chord characterization is separate from the exercise. -/
theorem mem_closedConvexHull_iff_mem_chord {S : Set ℂ} (hc : IsCompact S) (hs : IsConnected S)
    (p : ℂ) : p ∈ closedConvexHull ℝ S ↔ ∃ u ∈ S, ∃ v ∈ S, p ∈ segment ℝ u v := by
  constructor
  · intro hp
    by_contra! miss
    obtain ⟨b, hb⟩ := hs.nonempty
    have nz {x : ℂ} (hx : x ∈ S) : x - p ≠ 0 := by
      intro H; obtain rfl := sub_eq_zero.mp H
      exact miss x hx x hx (left_mem_segment ℝ x x)
    have slit {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : (x - p) / (y - p) ∈ slitPlane := by
      by_contra bad
      rw [Complex.mem_slitPlane_iff] at bad
      push Not at bad
      apply miss x hx y hy
      rw [mem_segment_iff_sameRay, Complex.sameRay_iff_arg_div_eq_zero,
        show p - x = -(x - p) by ring, neg_div, Complex.arg_eq_zero_iff]
      simpa only [Complex.neg_re, Complex.neg_im, neg_nonneg, neg_eq_zero] using bad
    let q (x : ℂ) := (x - p) / (b - p)
    let θ (x : ℂ) := (q x).arg
    have hq : Continuous q := (continuous_id.sub continuous_const).div_const _
    have hθ : ContinuousOn θ S :=
      Complex.continuousOn_arg.comp hq.continuousOn (fun _ hx ↦ slit hx hb)
    obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn hs.nonempty hθ
    obtain ⟨v, hv, hmax⟩ := hc.exists_isMaxOn hs.nonempty hθ
    have span : θ v - θ u < Real.pi := by
      by_contra! H
      obtain ⟨w, hw, he⟩ := hs.isPreconnected.intermediate_value hu hv hθ
        (show θ u + Real.pi ∈ Icc (θ u) (θ v) from ⟨by linarith [Real.pi_pos], by linarith⟩)
      have qr : q w / q u = (w - p) / (u - p) := by dsimp [q]; field_simp [nz hb, nz hu]
      have argpi : ((q w / q u).arg : Real.Angle) = (Real.pi : Real.Angle) := by
        rw [Complex.arg_div_coe_angle (div_ne_zero (nz hw) (nz hb)) (div_ne_zero (nz hu) (nz hb)),
          ← Real.Angle.coe_sub]
        exact congrArg (fun t : ℝ ↦ (t : Real.Angle)) (show θ w - θ u = Real.pi by linarith)
      have equal := congrArg Real.Angle.toReal argpi
      rw [Complex.arg_coe_angle_toReal_eq_arg, Real.Angle.toReal_pi, qr] at equal
      exact (Complex.mem_slitPlane_iff_arg.mp (slit hw hu)).1 equal
    let mid := (θ u + θ v) / 2
    let rot := Complex.exp (-(mid : ℂ) * I)
    let L (x : ℂ) : ℝ := (q x * rot).re
    have pos {x : ℂ} (hx : x ∈ S) : 0 < L x := by
      change 0 < (q x * Complex.exp (-(mid : ℂ) * I)).re
      rw [rotated_re]
      apply mul_pos (norm_pos_iff.mpr (div_ne_zero (nz hx) (nz hb)))
      apply Real.cos_pos_of_mem_Ioo
      change -(Real.pi / 2) < θ x - mid ∧ θ x - mid < Real.pi / 2
      have lo : θ u ≤ θ x := hmin hx
      have hi : θ x ≤ θ v := hmax hx
      dsimp [mid]; constructor <;> linarith
    have hL : Continuous L := Complex.continuous_re.comp (hq.mul continuous_const)
    obtain ⟨z, hz, hleast⟩ := hc.exists_isMinOn hs.nonempty hL.continuousOn
    have contains : S ⊆ {x | L z ≤ L x} := fun _ hx ↦ hleast hx
    have hhalf : Convex ℝ {x | L z ≤ L x} := by
      intro x hx y hy a b' ha hb' hab
      change L z ≤ L (a • x + b' • y)
      have mix : L (a • x + b' • y) = a * L x + b' * L y := by
        have iden : q (a • x + b' • y) * rot = a • (q x * rot) + b' • (q y * rot) := by
          have hc' : (a : ℂ) + (b' : ℂ) = 1 := by exact_mod_cast hab
          simp only [q, Complex.real_smul, div_eq_mul_inv]
          linear_combination (p * (b - p)⁻¹ * rot) * hc'
        change (q (a • x + b' • y) * rot).re = _
        rw [iden, Complex.add_re, Complex.smul_re, Complex.smul_re]; rfl
      rw [mix]
      have le := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb')
      calc L z = (a+b') * L z := by rw [hab, one_mul]
           _ = a * L z + b' * L z := add_mul _ _ _
           _ ≤ _ := le
    have H := closedConvexHull_min contains hhalf (isClosed_le continuous_const hL) hp
    change L z ≤ L p at H
    have Lp : L p = 0 := by simp [L, q]
    exact (pos hz).not_ge (Lp ▸ H)
  · rintro ⟨u, hu, v, hv, hseg⟩
    exact (convex_closedConvexHull : Convex ℝ (closedConvexHull ℝ S)).segment_subset
      (subset_closedConvexHull hu) (subset_closedConvexHull hv) hseg

/-- **The average of a continuous complex curve on an interval lies between two curve values.**
For real $a<b$ and a continuous complex-valued function on $[a,b]$, there are two points of
$[a,b]$ such that the interval integral divided by the interval length belongs to the closed
real segment joining their function values.

Source: proved here. The counterexample to a single-value formula is posed as an exercise in
Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.9, p. 143, https://www.jirka.org/ra/.
The positive two-value formula is derived here. -/
theorem interval_average_mem_chord {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      (b - a)⁻¹ • (∫ t in a..b, f t) ∈ segment ℝ (f x) (f y) := by
  let S := f '' Icc a b
  have hs : IsConnected S := (isConnected_Icc hab.le).image _ hf
  have hc : IsCompact S := isCompact_Icc.image_of_continuousOn hf
  have hint : (⨍ t in Ioc a b, f t) ∈ closedConvexHull ℝ S :=
    convex_closedConvexHull.set_average_mem isClosed_closedConvexHull
      (by simp [Real.volume_Ioc, hab]) (by simp [Real.volume_Ioc])
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ subset_closedConvexHull
        (mem_image_of_mem f (Ioc_subset_Icc_self ht)))
      (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [setAverage_eq, Real.volume_real_Ioc_of_le hab.le,
    ← intervalIntegral.integral_of_le hab.le] at hint
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ :=
    (mem_closedConvexHull_iff_mem_chord hc hs _).mp hint
  exact ⟨x, hx, y, hy, h⟩

end MathlibExt.ComplexMeans
