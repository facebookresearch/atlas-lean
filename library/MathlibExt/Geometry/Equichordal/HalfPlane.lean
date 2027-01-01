/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
import MathlibExt.Analysis.Complex.SchwarzPick
import MathlibExt.Analysis.Complex.SchwarzRigidity
import Mathlib.Tactic

/-!
# Schwarz estimates for the implicit change of slope

Use disk coordinates centered at the two points being compared. For a self-map fixing an
interior point, derivative one forces the identity. This also handles real translations,
where strict decrease of the two-point distance is no longer available.
-/

open Complex Filter Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate

namespace MathlibExt.Geometry.Equichordal

noncomputable section

local notation "U" => upperHalfPlaneSet
local notation "D" => ball (0 : ℂ) 1

private def disk (a z : ℂ) := (z - a) / (z - conj a)
private def up (a t : ℂ) := (a - t * conj a) / (1 - t)

variable {a z w : ℂ}

private lemma cross (a z : ℂ) : ‖z - conj a‖ ^ 2 = ‖z - a‖ ^ 2 + 4 * z.im * a.im := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im]
  ring

private lemma denom (ha : a ∈ U) (hz : z ∈ U) : z - conj a ≠ 0 := by
  intro h
  have e := congrArg im h
  simp only [sub_im, conj_im, zero_im] at e
  exact (sub_pos.mpr (lt_trans (neg_neg_of_pos ha) hz)).ne' e

private lemma disk_mem (ha : a ∈ U) : MapsTo (disk a) U D := by
  intro z hz
  rw [mem_ball_zero_iff, disk, norm_div, div_lt_one (norm_pos_iff.mpr (denom ha hz))]
  have hp : 0 < 4 * z.im * a.im := mul_pos (mul_pos (by norm_num) hz) ha
  nlinarith [cross a z, norm_nonneg (z - conj a)]

private lemma up_disk (ha : a ∈ U) (hz : z ∈ U) : up a (disk a z) = z := by
  have h := mem_ball_zero_iff.mp (disk_mem ha hz)
  have ht : 1 - disk a z ≠ 0 := sub_ne_zero.mpr fun e => by simp [← e] at h
  unfold up
  rw [div_eq_iff ht]
  unfold disk
  have hn := denom ha hz
  field_simp
  ring

private lemma disk_up (ha : a ∈ U) (hz : z ∈ D) : disk a (up a z) = z := by
  have h : 1 - z ≠ 0 := sub_ne_zero.mpr fun e => by simp [← e] at hz
  have hn : up a z - conj a ≠ 0 := by
    rw [up, div_sub' h]
    exact div_ne_zero (by convert denom ha ha using 1; ring) h
  rw [disk, div_eq_iff hn]
  unfold up
  field_simp
  ring

private lemma up_mem (ha : a ∈ U) : MapsTo (up a) D U := by
  intro z hz
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr fun e => by simp [← e] at hz
  change 0 < (up a z).im
  rw [up, div_im, ← sub_div]
  apply div_pos _ (normSq_pos.mpr hn)
  have h := mem_ball_zero_iff.mp hz
  have hlt : 0 < (1 - ‖z‖ ^ 2) * a.im := mul_pos (by nlinarith [norm_nonneg z]) ha
  rw [Complex.sq_norm, normSq_apply] at hlt
  simp only [sub_im, sub_re, mul_im, mul_re, one_re, one_im, conj_im, conj_re]
  linarith only [hlt]

private lemma disk_diff (ha : a ∈ U) : DifferentiableOn ℂ (disk a) U := by
  exact (differentiableOn_id.sub_const _).div (differentiableOn_id.sub_const _)
    fun _ hz => denom ha hz

private lemma up_diff (a : ℂ) : DifferentiableOn ℂ (up a) D := by
  exact ((differentiableOn_const a).sub (differentiableOn_id.mul_const _)).div
    ((differentiableOn_const 1).sub differentiableOn_id)
    fun _ hz => sub_ne_zero.mpr fun e => by simp [← e] at hz

variable {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f U) (hm : MapsTo f U U)

include hd hm

private lemma transport (ha : a ∈ U) :
    let g := disk (f a) ∘ f ∘ up a
    DifferentiableOn ℂ g D ∧ MapsTo g D D ∧ g 0 = 0 := by
  refine ⟨(disk_diff (hm ha)).comp (hd.comp (up_diff a) (up_mem ha))
    (hm.comp (up_mem ha)), (disk_mem (hm ha)).comp (hm.comp (up_mem ha)), ?_⟩
  simp [disk, up]

/-- For any two upper-half-plane arguments `z,w`, a holomorphic self-map `f` satisfies
`‖f z - f w‖² Im z Im w ≤ ‖z - w‖² Im(f z) Im(f w)`. This is the disk estimate
`MathlibExt.Analysis.Complex.SchwarzPick.schwarzPick` in centered half-plane coordinates. -/
public theorem halfPlane_pick (hz : z ∈ U) (hw : w ∈ U) :
    ‖f z - f w‖ ^ 2 * (z.im * w.im) ≤ ‖z - w‖ ^ 2 * ((f z).im * (f w).im) := by
  obtain ⟨dg, mg, gz⟩ := transport hd hm hw
  have h := MathlibExt.Analysis.Complex.SchwarzPick.schwarzPick dg mg _ (disk_mem hw hz) 0
    (mem_ball_self one_pos)
  rw [gz] at h
  simp only [Function.comp_apply, up_disk hw hz, star_zero, zero_mul, sub_zero, div_one] at h
  simp only [disk, norm_div] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow, div_pow, div_le_div_iff₀
    (pow_pos (norm_pos_iff.mpr (denom (hm hw) (hm hz))) _)
    (pow_pos (norm_pos_iff.mpr (denom hw hz)) _), cross, cross] at hs
  linarith only [hs]

private lemma rigid (ha : a ∈ U) (hf : f a = a) (h : deriv f a = 1) : EqOn f id U := by
  obtain ⟨dg, mg, gz⟩ := transport hd hm ha
  rw [hf] at dg mg gz
  let g := disk a ∘ f ∘ up a
  have h0 : D ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hu := ((up_diff a).differentiableAt h0).hasDerivAt
  have hdisk := ((disk_diff ha).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds ha)).hasDerivAt
  have hf' := (hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds ha)).hasDerivAt
  have e : up a 0 = a := by simp [up]
  have e' : (f ∘ up a) 0 = a := by simp [e, hf]
  have cancel := (show HasDerivAt (disk a) (deriv (disk a) a) (up a 0) by
    rw [e]; exact hdisk).comp 0 hu
  have hc : deriv (disk a) a * deriv (up a) 0 = 1 := by
    apply cancel.unique
    exact (hasDerivAt_id _).congr_of_eventuallyEq
      (eventually_of_mem h0 fun _ hz => disk_up ha hz)
  have hg : HasDerivAt g 1 0 := by
    have hcomp := (show HasDerivAt (disk a) (deriv (disk a) a) ((f ∘ up a) 0) by
      rw [e']; exact hdisk).comp 0 ((show HasDerivAt f (deriv f a) (up a 0) by
        rw [e]; exact hf').comp 0 hu)
    rw [h, one_mul, hc] at hcomp
    exact hcomp
  obtain ⟨c, _, he⟩ := MathlibExt.Analysis.Complex.SchwarzRigidity.schwarz_rigidity dg mg gz
    (.inl ⟨_, hg.hasFDerivAt, by simp⟩)
  have hc1 : c = 1 := by
    have hmul : HasDerivAt g c 0 := by
      have hh : HasDerivAt (fun z : ℂ => c * z) c 0 := by
        simpa using (hasDerivAt_id' (0 : ℂ)).const_mul c
      exact hh.congr_of_eventuallyEq (eventually_of_mem h0 he)
    exact hmul.unique hg
  intro z hz
  have hdk := he _ (disk_mem ha hz)
  simp only [Function.comp_apply, up_disk ha hz, hc1, one_mul] at hdk
  simpa only [up_disk ha (hm hz), up_disk ha hz, id_eq] using congrArg (up a) hdk

/-- For a holomorphic upper-half-plane self-map `f` and a shift `z` with nonnegative
imaginary part, if `Im z + Im(f a) < Im a` at some point `a` in the upper half-plane,
then `w ↦ w - f w` has nonzero derivative at every preimage of `z` in the upper half-plane. -/
public theorem shift_regular (hz : 0 ≤ z.im) (hw : w ∈ U) (he : w - f w = z)
    (h : ∃ a ∈ U, z.im + (f a).im < a.im) : deriv (fun v => v - f v) w ≠ 0 := by
  intro hn
  obtain ⟨a, ha, hlt⟩ := h
  have hdf := (hd.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt
  have hd1 : deriv f w = 1 := by
    exact (sub_eq_zero.mp (((hasDerivAt_id' w).sub hdf).deriv.symm.trans hn)).symm
  have hfix : z + f w = w := by rw [← he, sub_add_cancel]
  have heq := rigid ((differentiableOn_const z).add hd)
    (fun v hv => show 0 < (z + f v).im from add_pos_of_nonneg_of_pos hz (hm hv)) hw hfix
    ((hdf.const_add z).deriv.trans hd1) ha
  exact hlt.ne (congrArg im heq)

/-- For a holomorphic upper-half-plane self-map `f` and a shift `z` of positive imaginary
part, there is at most one upper-half-plane solution of `w - f w = z`. -/
public theorem shift_unique (hz : z ∈ U) (ha : a ∈ U) (hw : w ∈ U)
    (ea : a - f a = z) (ew : w - f w = z) : a = w := by
  by_contra ne
  have pick := halfPlane_pick hd hm ha hw
  have e : f a - f w = a - w := (sub_eq_sub_iff_sub_eq_sub.mp (ea.trans ew.symm)).symm
  rw [e] at pick
  have h₁ : (f a).im < a.im := sub_pos.mp (by rw [← sub_im, ea]; exact hz)
  have h₂ : (f w).im < w.im := sub_pos.mp (by rw [← sub_im, ew]; exact hz)
  exact not_lt_of_ge pick (mul_lt_mul_of_pos_left (mul_lt_mul h₁ h₂.le (hm hw) ha.le)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))))

end

end MathlibExt.Geometry.Equichordal
