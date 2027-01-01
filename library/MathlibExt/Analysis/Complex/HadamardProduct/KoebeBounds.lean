/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HadamardProduct.NormalizedJets
public import MathlibExt.Analysis.Complex.HadamardProduct.ConformalRadius
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import MathlibExt.Analysis.Complex.KoebeQuarter
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Uniform control near zero

For a disk map, apply the quarter theorem on each concentric subdisk. The reciprocal of the
normalized divided difference is bounded by four, so Schwarz's lemma puts it
close to one on a fixed small disk. This bounds each Taylor coefficient of
the half logarithm independently of the positive derivative at zero.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "𝔻" => Metric.ball (0 : ℂ) 1
local notation "J" => Complex.wimanTaylorCoefficient

variable {d : ℝ} {f : ℂ → ℂ}

private lemma disk_growth (hf : DiskMap f d) {u : ℂ} (hu : u ∈ 𝔻) (hn : u ≠ 0) :
    1 / 4 ≤ ‖f u / (d * u)‖ := by
  let φ := fun z : ℂ => u * z
  have hm : Set.MapsTo φ 𝔻 𝔻 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hu hz ⊢
    rw [show φ z = u * z from rfl, norm_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hz.le (norm_nonneg u) :
      ‖u‖ * ‖z‖ ≤ ‖u‖) hu
  have hdu : (d : ℂ) * u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hf.pos.ne') hn
  let F := fun z => f (φ z) / (d * u)
  have hd : DifferentiableOn ℂ F 𝔻 :=
    (hf.holo.comp (by unfold φ; fun_prop) hm).div_const _
  have hi : Set.InjOn F 𝔻 := fun _ hx _ hy h =>
    mul_left_cancel₀ hn (hf.inj (hm hx) (hm hy) ((div_left_inj₀ hdu).mp h))
  have h₀ : F 0 = 0 := by simp [F, φ, hf.zero]
  have h' : deriv F 0 = 1 := by
    have hh : HasDerivAt f (d : ℂ) (φ 0) := by simpa [φ] using hf.deriv
    have hp : HasDerivAt φ u 0 := by simpa [φ] using (hasDerivAt_id' (𝕜 := ℂ) 0).const_mul u
    simpa [F, Function.comp_def, div_self hdu] using ((hh.comp 0 hp).div_const (d * u)).deriv
  by_contra! h
  obtain ⟨z, hz, he⟩ := KoebeQuarterWanted.koebe_quarter F hd hi h₀ h'
    (mem_ball_zero_iff.mpr h)
  have he' : u * z = u * 1 := by
    rw [mul_one]
    exact hf.inj (hm hz) hu ((div_left_inj₀ hdu).mp he)
  have := mul_left_cancel₀ hn he'
  simp [this] at hz

private def reciprocalSlope (f : ℂ → ℂ) (d : ℝ) (z : ℂ) : ℂ := d / dslope f 0 z

private lemma slope_ne (hf : DiskMap f d) {z : ℂ} (hz : z ∈ 𝔻) : dslope f 0 z ≠ 0 := by
  by_cases hn : z = 0
  · rw [hn, dslope_same, hf.deriv.deriv]
    exact Complex.ofReal_ne_zero.mpr hf.pos.ne'
  have he := sub_smul_dslope f 0 z
  simp only [sub_zero, smul_eq_mul, hf.zero] at he
  intro h
  exact hn (hf.inj hz (Metric.mem_ball_self zero_lt_one) (by rw [← he, h, mul_zero, hf.zero]))

private lemma reciprocal_holo (hf : DiskMap f d) : DifferentiableOn ℂ (reciprocalSlope f d) 𝔻 :=
  DifferentiableOn.div (by fun_prop)
    ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ zero_lt_one)).mpr hf.holo)
    (fun _ hz => slope_ne hf hz)

private lemma reciprocal_zero (hf : DiskMap f d) : reciprocalSlope f d 0 = 1 := by
  rw [reciprocalSlope, dslope_same, hf.deriv.deriv,
    div_self (Complex.ofReal_ne_zero.mpr hf.pos.ne')]

private lemma reciprocal_bound (hf : DiskMap f d) {z : ℂ} (hz : z ∈ 𝔻) :
    ‖reciprocalSlope f d z‖ ≤ 4 := by
  by_cases hn : z = 0
  · rw [hn, reciprocal_zero hf, norm_one]
    norm_num
  have he : reciprocalSlope f d z = (f z / (d * z))⁻¹ := by
    rw [reciprocalSlope, dslope_of_ne _ hn, slope_def_field, hf.zero, sub_zero, sub_zero,
      inv_div, div_div_eq_mul_div]
  have h := disk_growth hf hz hn
  rw [he, norm_inv, inv_le_comm₀ (by linarith) (by norm_num), ← one_div]
  exact h

private lemma reciprocal_close (hf : DiskMap f d) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 10)) : ‖reciprocalSlope f d z - 1‖ ≤ 1 / 2 := by
  have hm : Set.MapsTo (reciprocalSlope f d) 𝔻 (Metric.closedBall (reciprocalSlope f d 0) 5) := by
    intro w hw
    rw [Metric.mem_closedBall, reciprocal_zero hf, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [reciprocal_bound hf hw])
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (reciprocal_holo hf) hm
    (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) / 10 < 1) hz)
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [reciprocal_zero hf, dist_zero_right, dist_eq_norm] at h
  linarith

/-- The negative half of the principal logarithm of `d / dslope f 0 z`, using the
derivative for the divided difference at zero. -/
@[expose] public def halfLog (f : ℂ → ℂ) (d : ℝ) (z : ℂ) : ℂ :=
  -Complex.log ((d : ℂ) / dslope f 0 z) / 2

private lemma log_holo (hf : DiskMap f d) :
    DifferentiableOn ℂ (halfLog f d) (Metric.closedBall 0 (1 / 10)) := by
  intro z hz
  have hc := Complex.mem_slitPlane_of_norm_lt_one
    ((reciprocal_close hf hz).trans_lt (by norm_num))
  rw [add_sub_cancel] at hc
  have hz' := Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) / 10 < 1) hz
  have h := (Complex.differentiableAt_log hc).comp z
    ((reciprocal_holo hf).differentiableAt (Metric.isOpen_ball.mem_nhds hz'))
  exact (h.neg.div_const 2).differentiableWithinAt

/-- The half logarithm of a disk map with its specified derivative is analytic at zero. -/
public lemma DiskMap.analytic_halfLog (hf : DiskMap f d) : AnalyticAt ℂ (halfLog f d) 0 :=
  (log_holo hf).analyticAt (Metric.closedBall_mem_nhds _ (by norm_num))

/-- The half logarithm of a disk map with its specified derivative vanishes at zero. -/
public lemma DiskMap.halfLog_zero (hf : DiskMap f d) : halfLog f d 0 = 0 := by
  change -Complex.log (reciprocalSlope f d 0) / 2 = 0
  rw [reciprocal_zero hf, Complex.log_one, neg_zero, zero_div]

/-- On the open unit disk, exponentiating twice the half logarithm of a disk map
gives the divided difference at zero divided by the specified derivative. -/
public lemma DiskMap.exp_halfLog (hf : DiskMap f d) {z : ℂ} (hz : z ∈ 𝔻) :
    Complex.exp (2 * halfLog f d z) = dslope f 0 z / d := by
  rw [halfLog, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.exp_neg, Complex.exp_log
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hf.pos.ne') (slope_ne hf hz)), inv_div]

/-- For every order `k`, the Taylor coefficient at zero of the half logarithm of
a disk map with its specified derivative has norm at most `10^k`. -/
public lemma DiskMap.halfLog_bound (hf : DiskMap f d) (k : ℕ) :
    ‖J (halfLog f d) k‖ ≤ 10 ^ k := by
  have h (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) (1 / 10)) : ‖halfLog f d z‖ ≤ 1 := by
    have he := reciprocal_close hf (Metric.sphere_subset_closedBall hz)
    have hlog := Complex.norm_log_one_add_half_le_self he
    rw [add_sub_cancel] at hlog
    change ‖-Complex.log (reciprocalSlope f d z) / 2‖ ≤ 1
    rw [norm_div, norm_neg, Complex.norm_ofNat]
    linarith
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0 : ℝ) < 1 / 10) ((log_holo hf).diffContOnCl_ball Set.Subset.rfl) h
  rw [Complex.wimanTaylorCoefficient, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa [div_pow, div_eq_mul_inv, mul_comm] using hC

end MathlibExt.Analysis.Complex.HadamardProduct
