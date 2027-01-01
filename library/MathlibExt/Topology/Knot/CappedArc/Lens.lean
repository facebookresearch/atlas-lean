/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.Taper
import Mathlib.Tactic.Module

/-!
# Deforming two graphs to a planar lens

After straightening the ends, sample both transverse parts at the same
parameter, moving the upper bound for this parameter down to the left
cut. Subtract a common transverse translation inside the width factor.
At each height, the two points on the final graphs have their midpoint
on the common chord.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff RealInnerProductSpace
open AffineMap

variable {d : ℝ} {x y m : R3} {u v : ℝ → R3} {H : R3 →L[ℝ] ℝ}

private def sample (d r t : ℝ) := clip d (min t (1 - r))

private def sweep (d : ℝ) (m : R3) (u : ℝ → R3) (r t : ℝ) :=
  deviation u (sample d r t) - r • m

private def path (d : ℝ) (x y m : R3) (u : ℝ → R3) (r t : ℝ) :=
  x + t • y + width d t • sweep d m u r t

private theorem sweep_cont (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (m : R3)
    (hu : ContinuousOn u (Icc 0 1)) : Continuous (Function.uncurry (sweep d m u)) := by
  have h : Continuous (clip d) := continuous_subtype_val.comp
    (continuous_projIcc (h := show d ≤ 1 - d by linarith [hd.2]))
  have hc : Continuous (fun z : ℝ × ℝ => sample d z.1 z.2) :=
    h.comp (continuous_snd.min (continuous_const.sub continuous_fst))
  exact ((deviation_cont hu).comp_continuous hc (fun _ => Ioo_subset_Icc_self
    (clip_inside hd _))).sub (continuous_fst.smul continuous_const)

private theorem path_cont (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (x y m : R3)
    (hu : ContinuousOn u (Icc 0 1)) : Continuous (Function.uncurry (path d x y m u)) :=
  (continuous_const.add (continuous_snd.smul continuous_const)).add
    (((width_cont d).comp continuous_snd).smul (sweep_cont hd m hu))

private theorem path_height (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (hy : H y = 1) (hm : H m = 0)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, H (u t) = H (u 0) + t) (x : R3) (r t : ℝ) :
    H (path d x y m u r t) = H x + t := by
  simp [path, sweep, sample, deviation_zero hu (Ioo_subset_Icc_self (clip_inside hd _)), hy, hm]

private theorem Graphs.sweep_ne (h : Graphs H u v) (hd : d ∈ Ioo (0 : ℝ) (1 / 2))
    (m : R3) (r t : ℝ) : sweep d m u r t ≠ sweep d m v r t := by
  simpa [sweep, deviation, h.start, h.finish, sample] using
    h.separate _ (clip_inside hd (min t (1 - r)))

private theorem split_slopes {a b : R3} (ha : H a = 1) (hb : H b = 1) (hne : a ≠ b) :
    ∃ L : R3 →L[ℝ] ℝ, 0 < L a ∧ 0 < (-L) b := by
  let P := innerSL ℝ (a - b)
  have hp : P b < P a := by
    rw [← sub_pos, ← map_sub]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  refine ⟨P - ((P a + P b) / 2) • H, ?_⟩
  simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul, ha, hb]
  constructor <;> linarith

private theorem width_end (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {e : ℝ} (he : e = 0 ∨ e = 1) :
    ∃ c : ℝ, c ≠ 0 ∧ ∃ U ∈ 𝓝 e, ∀ t ∈ U, width d t = (t - e) * c ∧
      ∀ r, sample d r t = sample d r e := by
  rcases he with rfl | rfl
  · refine ⟨d⁻¹, inv_ne_zero hd.1.ne', Iio d, Iio_mem_nhds hd.1, fun t ht => ?_⟩
    have h : t < d := ht
    rw [width_left hd h.le, sub_zero, div_eq_mul_inv]
    exact ⟨rfl, fun r => (clip_left hd ((min_le_left t (1 - r)).trans h.le)).trans
      (clip_left hd ((min_le_left 0 (1 - r)).trans hd.1.le)).symm⟩
  · refine ⟨-d⁻¹, neg_ne_zero.mpr (inv_ne_zero hd.1.ne'), Ioi (1 - d),
      Ioi_mem_nhds (by linarith [hd.1]), fun t ht => ?_⟩
    have h : 1 - d < t := ht
    rw [width_right hd h.le]
    refine ⟨by ring, fun r => ?_⟩
    simp only [sample, clip, ← min_assoc, min_eq_left h.le,
      min_eq_left (show 1 - d ≤ 1 by linarith [hd.1])]

private theorem path_strict {e c : ℝ} {U : Set ℝ}
    (he : ∀ t ∈ U, width d t = (t - e) * c ∧ ∀ r, sample d r t = sample d r e)
    (x : R3) {r : ℝ} (hp : 0 < H (y + c • sweep d m u r e)) :
    StrictMonoOn (H ∘ path d x y m u r) (Icc 0 1 ∩ U) := by
  intro s hs t ht hst
  have h := mul_pos (sub_pos.mpr hst) hp
  have es : sweep d m u r s = sweep d m u r e := by rw [sweep, (he s hs.2).2]; rfl
  have et : sweep d m u r t = sweep d m u r e := by rw [sweep, (he t ht.2).2]; rfl
  simp only [Function.comp_apply, path, es, et, (he s hs.2).1, (he t ht.2).1, map_add,
    map_smul, smul_eq_mul] at *
  linarith

private theorem Graphs.path_compare (h : Graphs H u v) (hd : d ∈ Ioo (0 : ℝ) (1 / 2))
    (hy : H y = 1) (hm : H m = 0) (x : R3) (g : ℝ → R3) :
    RoundedTo (tour (path d x y m u 0) (path d x y m v 0)) g ↔
      RoundedTo (tour (path d x y m u 1) (path d x y m v 1)) g := by
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, H (u t) = H (u 0) + t := fun t ht => (h.height t ht).1
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, H (v t) = H (v 0) + t :=
    fun t ht => by rw [← h.start]; exact (h.height t ht).2
  refine compare_graphs H (path_cont hd x y m h.first).continuousOn
    (path_cont hd x y m h.second).continuousOn ?_ ?_ ?_ ?_ ?_ g
  · intro r _
    simp [path, width_zero hd, width_one hd]
  · intro r _ s _ t _ e
    simpa only [Function.comp_apply, path_height hd hy hm hu, add_lt_add_iff_left] using e
  · intro r _ t _
    exact (path_height hd hy hm hu x r t).trans (path_height hd hy hm hv x r t).symm
  · intro r _ t ht e
    exact h.sweep_ne hd m r t (smul_right_injective _ (width_pos hd.1 ht).ne'
      (add_left_cancel e))
  intro r _ e he
  obtain ⟨c, hc, U, hU, hs⟩ := width_end hd he
  let S := fun w q => y + c • sweep d m w q e
  have ht (w) (hw : ∀ t ∈ Icc (0 : ℝ) 1, H (w t) = H (w 0) + t) :
      H (S w r) = 1 := by
    simp [S, sweep, hy, hm, sample, deviation_zero hw (Ioo_subset_Icc_self (clip_inside hd _))]
  have hn : S u r ≠ S v r :=
    fun eq => h.sweep_ne hd m r e (smul_right_injective _ hc (add_left_cancel eq))
  obtain ⟨L, h₁, h₂⟩ := split_slopes (ht _ hu) (ht _ hv) hn
  have cont (w) (hw : ContinuousOn w (Icc 0 1)) : Continuous (S w) :=
    continuous_const.add ((continuous_const (y := c)).smul
      ((sweep_cont hd m hw).comp (continuous_id.prodMk (continuous_const (y := e)))))
  refine ⟨L, U, hU, ?_⟩
  filter_upwards [((L.continuous.comp (cont u h.first)).continuousWithinAt
    (x := r)).eventually (lt_mem_nhds h₁),
    (((-L).continuous.comp (cont v h.second)).continuousWithinAt
      (x := r)).eventually (lt_mem_nhds h₂)] with q hq hq'
  exact ⟨path_strict hs x hq, path_strict hs x hq'⟩

/-- Add `z` scaled by the piecewise linear width to the path
`t ↦ x + t • y`. -/
def side (d : ℝ) (x y z : R3) (t : ℝ) := x + t • y + width d t • z

private theorem path_start (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (u : ℝ → R3) (m : R3) :
    path d (u 0) (u 1 - u 0) m u 0 = taper d u := by
  ext1 t
  have e : sample d 0 t = clip d t := by
    simp only [sample, clip, sub_zero, min_comm t (1 : ℝ), ← min_assoc,
      min_eq_left (show 1 - d ≤ 1 by linarith [hd.1])]
  simp [path, sweep, e, taper, lineMap_apply_module', add_comm]

private theorem path_finish (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (u : ℝ → R3) (x y m : R3) :
    path d x y m u 1 = side d x y (deviation u d - m) := by
  ext1 t
  have e : sample d 1 t = d :=
    clip_left hd ((min_le_right t (1 - 1)).trans (by linarith [hd.1]))
  simp [path, sweep, e, side]

/-- Two graphs satisfying `Graphs` have the same eventual rounded comparison
with any fixed parametrization as a planar lens with the same endpoints.
At each `t ∈ [0, 1]`, the two sides have midpoint `u 0 + t • (u 1 - u 0)`
and opposite offsets `±(width d t • z)`, where `H z = 0`, `z ≠ 0`, and
`0 < d < 1/2`. -/
theorem Graphs.lens (h : Graphs H u v) :
    ∃ d ∈ Ioo (0 : ℝ) (1 / 2), ∃ z : R3, H z = 0 ∧ z ≠ 0 ∧
      ∀ g, RoundedTo (tour u v) g ↔ RoundedTo (tour (side d (u 0) (u 1 - u 0) z)
        (side d (u 0) (u 1 - u 0) (-z))) g := by
  obtain ⟨d, hd, he⟩ := h.straighten
  have hi : d ∈ Ioo (0 : ℝ) 1 := ⟨hd.1, by linarith [hd.2]⟩
  let m := (2 : ℝ)⁻¹ • (deviation u d + deviation v d)
  have hu := deviation_zero (u := u) (H := H) (fun t ht => (h.height t ht).1)
    (Ioo_subset_Icc_self hi)
  have hv := deviation_zero (u := v) (H := H) (fun t ht => by
    rw [← h.start]; exact (h.height t ht).2) (Ioo_subset_Icc_self hi)
  have hm : H m = 0 := by simp [m, hu, hv]
  have hy : H (u 1 - u 0) = 1 := by rw [map_sub, (h.height 1 (by simp)).1]; ring
  have hv' : deviation v d - m = -(deviation u d - m) := by unfold m; module
  refine ⟨d, hd, deviation u d - m, by simp [hu, hm], ?_, fun g => (he g).trans ?_⟩
  · intro hz
    rw [hz, neg_zero] at hv'
    apply h.separate d hi
    have e := (sub_eq_zero.mp hz).trans (sub_eq_zero.mp hv').symm
    simpa [deviation, h.start, h.finish] using e
  · have e := h.path_compare hd hy hm (u 0) g
    have k := path_start hd v m
    rw [← h.start, ← h.finish] at k
    rwa [path_start hd, k, path_finish hd, path_finish hd, hv'] at e

end MathlibExt.Topology.Knot.CappedArc
