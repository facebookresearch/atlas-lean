/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Lens
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.Ordered

/-!
# Rounding the lens to an ellipse

Interpolate the common height to a half-cosine and the width to a
half-sine. A fixed projection kills the diameter vector and distinguishes
the two transverse directions near the ends.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace
open Real

variable {r d : ℝ} {x y z : R3} {H : R3 →L[ℝ] ℝ}

private def height (r t : ℝ) := (1 - r) * t + r * ((1 - cos (π * t)) / 2)

private def thickness (d r t : ℝ) := (1 - r) * width d t + r * sin (π * t)

private def bow (d : ℝ) (x y z : R3) (r t : ℝ) :=
  x + height r t • y + thickness d r t • z

private theorem bow_cont (d : ℝ) (x y z : R3) :
    Continuous (Function.uncurry (bow d x y z)) := by
  have := width_cont d
  unfold Function.uncurry bow height thickness
  fun_prop

private theorem height_strict (hr : r ∈ Icc (0 : ℝ) 1) : StrictMonoOn (height r) (Icc 0 1) := by
  have h : MapsTo (fun t => π * t) (Icc (0 : ℝ) 1) (Icc 0 π) := by
    intro t ht
    exact ⟨mul_nonneg pi_pos.le ht.1, mul_le_of_le_one_right pi_pos.le ht.2⟩
  intro a ha b hb e
  have k := strictAntiOn_cos (h ha) (h hb) (mul_lt_mul_of_pos_left e pi_pos)
  have v := div_lt_div_of_pos_right (sub_lt_sub_left k (1 : ℝ)) (by norm_num : (0 : ℝ) < 2)
  simpa only [height, AffineMap.lineMap_apply_ring] using
    lineMap_strict_mono_endpoints e v hr.1 hr.2

private theorem thickness_pos (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (hr : r ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < thickness d r t :=
  convex_Ioi (𝕜 := ℝ) (0 : ℝ) (width_pos hd.1 ht)
    (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1) (mul_lt_of_lt_one_right pi_pos ht.2))
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

private theorem thickness_left (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (thickness d r) (Icc 0 d) := by
  have h : MapsTo (fun t => π * t) (Icc (0 : ℝ) d) (Icc (-(π / 2)) (π / 2)) := by
    intro t ht
    have he := mul_lt_mul_of_pos_left (ht.2.trans_lt hd.2) pi_pos
    constructor <;> dsimp <;> linarith [pi_pos, mul_nonneg pi_pos.le ht.1]
  intro a ha b hb e
  have k := strictMonoOn_sin (h ha) (h hb) (mul_lt_mul_of_pos_left e pi_pos)
  have v : width d a < width d b := by
    rw [width_left hd ha.2, width_left hd hb.2]
    exact div_lt_div_of_pos_right e hd.1
  simpa only [thickness, AffineMap.lineMap_apply_ring] using
    lineMap_strict_mono_endpoints v k hr.1 hr.2

private theorem thickness_right (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (thickness d r) (Icc (1 - d) 1) := by
  have refl (t) (ht : t ∈ Icc (1 - d) 1) : thickness d r t = thickness d r (1 - t) := by
    rw [thickness, thickness, width_right hd ht.1, width_left hd (by linarith [ht.1]),
      mul_sub, mul_one, sin_pi_sub]
  intro a ha b hb e
  rw [refl a ha, refl b hb]
  exact thickness_left hd hr ⟨sub_nonneg.mpr hb.2, by linarith [hb.1]⟩
    ⟨sub_nonneg.mpr ha.2, by linarith [ha.1]⟩ (sub_lt_sub_left e _)

private theorem bow_rise {L : R3 →L[ℝ] ℝ} (hy : L y = 0) (hz : 0 < L z) (x : R3)
    {I : Set ℝ} (hm : StrictMonoOn (thickness d r) I) :
    StrictMonoOn (L ∘ bow d x y z r) I := by
  intro a ha b hb e
  simp only [Function.comp_apply, bow, map_add, map_smul, smul_eq_mul, hy, mul_zero]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (hm ha hb e) hz) _

private theorem bow_fall {L : R3 →L[ℝ] ℝ} (hy : L y = 0) (hz : L z < 0) (x : R3)
    {I : Set ℝ} (hm : StrictAntiOn (thickness d r) I) :
    StrictMonoOn (L ∘ bow d x y z r) I := by
  intro a ha b hb e
  simp only [Function.comp_apply, bow, map_add, map_smul, smul_eq_mul, hy, mul_zero]
  exact add_lt_add_right (mul_lt_mul_of_neg_right (hm ha hb e) hz) _

private theorem bow_tour (d : ℝ) (x y z : R3) :
    tour (bow d x y z 1) (bow d x y (-z) 1) =
      (fun t : ℝ => x + ((1 - cos (2 * π * t)) / 2) • y + sin (2 * π * t) • z) := by
  ext1 t
  have e : 2 * π * Int.fract t = 2 * π * t - ⌊t⌋ * (2 * π) := by unfold Int.fract; ring
  simp only [tour, bow, height, thickness, sub_self, zero_mul, zero_add, one_mul]
  split
  · rw [show π * (2 * Int.fract t) = 2 * π * Int.fract t by ring, e,
      cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  · rw [show π * (2 - 2 * Int.fract t) = 2 * π - 2 * π * Int.fract t by ring,
      cos_two_pi_sub, sin_two_pi_sub, e, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi,
      neg_smul, smul_neg, neg_neg]

/-- For `0 < d < 1/2`, suppose `H` takes the diameter vector to one and
the nonzero transverse vector to zero. Rounding the planar lens to the
corresponding ellipse preserves eventual rounded comparison with `g`. -/
theorem lens_iff (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (hy : H y = 1) (hz : H z = 0) (hn : z ≠ 0)
    (x : R3) (g : ℝ → R3) :
    RoundedTo (tour (side d x y z) (side d x y (-z))) g ↔
      RoundedTo (fun t : ℝ => x + ((1 - cos (2 * π * t)) / 2) • y + sin (2 * π * t) • z) g := by
  let P := innerSL ℝ z
  let L := P - (P y) • H
  have ey : L y = 0 := by simp [L, hy]
  have ez : 0 < L z := by simpa [L, hz, P] using real_inner_self_pos.mpr hn
  have e₀ (w : R3) : bow d x y w 0 = side d x y w := by
    ext1 t
    simp [bow, height, thickness, side]
  rw [← e₀, ← e₀, ← bow_tour d]
  refine compare_graphs H (bow_cont _ _ _ _).continuousOn (bow_cont _ _ _ _).continuousOn
    ?_ ?_ ?_ ?_ ?_ g
  · intro r _
    simp [bow, thickness, width_zero hd, width_one hd]
  · intro r hr a ha b hb e
    simpa [bow, hy, hz] using height_strict hr ha hb e
  · intro r _ t _
    simp [bow, hz]
  · intro r hr t ht e
    have k : z = -z := smul_right_injective _ (thickness_pos hd hr ht).ne' (add_left_cancel e)
    have h : L z = -L z := (congrArg L k).trans (map_neg L z)
    linarith
  intro r _ e he
  rcases he with rfl | rfl
  · refine ⟨L, Iio d, Iio_mem_nhds hd.1, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    have hm := (thickness_left hd hq).mono (show Icc (0 : ℝ) 1 ∩ Iio d ⊆ Icc 0 d from
      fun _ h => ⟨h.1.1, le_of_lt h.2⟩)
    exact ⟨bow_rise ey ez x hm, bow_rise (by simp [ey]) (by simpa using ez) x hm⟩
  · refine ⟨-L, Ioi (1 - d), Ioi_mem_nhds (by linarith [hd.1]), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    have hm := (thickness_right hd hq).mono
      (show Icc (0 : ℝ) 1 ∩ Ioi (1 - d) ⊆ Icc (1 - d) 1 from fun _ h => ⟨le_of_lt h.2, h.1.2⟩)
    rw [neg_neg]
    exact ⟨bow_fall (by simp [ey]) (by simpa using ez) x hm,
      bow_fall ey (by simpa using ez) x hm⟩

end MathlibExt.Topology.Knot.CappedArc
