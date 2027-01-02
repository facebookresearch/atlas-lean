/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.CappedArc.ShortGraphs
public import MathlibExt.Topology.Knot.CappedArc.LongEdge
import Mathlib.Tactic.Module

/-!
# Straightening the ends of two graphs

Replace small pieces at either end of each graph by straight segments
of the same height. The opposite endpoint projections separate the arcs
during the interpolation. The resulting transverse parts are a common
piecewise linear factor times two functions constant near the ends.
-/

@[expose] public noncomputable section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff
open AffineMap

variable {F G : ℝ → ℝ → R3} {H : R3 →L[ℝ] ℝ} {u v : ℝ → R3} {d : ℝ}

/-- In a jointly continuous family of pairs of arcs on the unit interval,
suppose each pair has common endpoints, equal strictly increasing heights,
distinct points at interior heights, and locally uniform opposite strict
projections at the two ends. The traversals at family parameters zero and
one have the same eventual rounded comparison with `g`. -/
theorem compare_graphs (H : R3 →L[ℝ] ℝ)
    (cu : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 1))
    (cv : ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ Icc 0 1))
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, F r 0 = G r 0 ∧ F r 1 = G r 1)
    (hm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMonoOn (H ∘ F r) (Icc 0 1))
    (he : ∀ r ∈ Icc (0 : ℝ) 1, EqOn (H ∘ F r) (H ∘ G r) (Icc 0 1))
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, F r t ≠ G r t)
    (hl : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, x = 0 ∨ x = 1 →
      ∃ L : R3 →L[ℝ] ℝ, ∃ U ∈ 𝓝 x, ∀ᶠ q in 𝓝[Icc 0 1] r,
        StrictMonoOn (L ∘ F q) (Icc 0 1 ∩ U) ∧ StrictMonoOn ((-L) ∘ G q) (Icc 0 1 ∩ U))
    (g : ℝ → R3) : RoundedTo (tour (F 0) (G 0)) g ↔ RoundedTo (tour (F 1) (G 1)) g := by
  have hv (r) (hr : r ∈ Icc (0 : ℝ) 1) := (hm r hr).congr (he r hr)
  have hf : ArcFamily (Icc 0 1) F G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      refine ⟨(hs r hr).1, (hs r hr).2, ?_, ?_, ?_⟩
      · exact fun _ hx _ hy e => (hm r hr).injOn hx hy (congrArg H e)
      · exact fun _ hx _ hy e => (hv r hr).injOn hx hy (congrArg H e)
      intro x hx y hy e
      have h : x = y := (hm r hr).injOn hx hy ((congrArg H e).trans (he r hr hy).symm)
      subst y
      rcases hx.1.eq_or_lt with rfl | h₀
      · exact Or.inl ⟨rfl, rfl⟩
      rcases hx.2.eq_or_lt with rfl | h₁
      · exact Or.inr ⟨rfl, rfl⟩
      exact (hne r hr x ⟨h₀, h₁⟩ e).elim
    · exact fun r hr t ht => ⟨H, Rising.of_strictMono (cu _ ⟨hr, Ioo_subset_Icc_self ht⟩) hm⟩
    · exact fun r hr t ht => ⟨H, Rising.of_strictMono (cv _ ⟨hr, Ioo_subset_Icc_self ht⟩) hv⟩
    · intro r hr x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
      obtain ⟨L, U, hU, hu⟩ := hl r hr x hx
      exact ⟨L, ⟨cu _ ⟨hr, hx'⟩, U, hU, hu.mono fun _ h => h.1⟩,
        cv _ ⟨hr, hx'⟩, U, hU, hu.mono fun _ h => h.2⟩
  exact hf.compare isPreconnected_Icc (by simp) (by simp) g

/-- Piecewise linear function rising from zero to one on `[0,d]` and
falling back to zero on `[1-d,1]` when `0 < d < 1/2`. -/
def width (d t : ℝ) := min (t / d) (min 1 ((1 - t) / d))

/-- The formula for `Set.projIcc` on `[d,1-d]`, extended to all real `d`. -/
def clip (d t : ℝ) := max d (min (1 - d) t)

/-- For every real `d`, the taper width `width d` is continuous on the real line. -/
theorem width_cont (d : ℝ) : Continuous (width d) := by unfold width; fun_prop

/-- When `0 < d < 1/2`, the clipped value lies strictly between zero and
one by the range of `Set.projIcc`. -/
theorem clip_inside (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (t : ℝ) :
    clip d t ∈ Ioo (0 : ℝ) 1 :=
  by
    have h := (projIcc d (1 - d) (by linarith [hd.2]) t).property
    exact ⟨hd.1.trans_le h.1, h.2.trans_lt (by linarith [hd.1])⟩

/-- For `d > 0` and `0 < t < 1`, the taper width at `t` is positive. -/
theorem width_pos (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < width d t :=
  lt_min (div_pos ht.1 hd) (lt_min zero_lt_one (div_pos (sub_pos.mpr ht.2) hd))

/-- For `0 < d < 1/2` and `t ≤ d`, the taper width at `t` is `t / d`. -/
theorem width_left (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {t} (ht : t ≤ d) :
    width d t = t / d := by
  exact min_eq_left (le_min ((div_le_one hd.1).mpr ht)
    (div_le_div_of_nonneg_right (by linarith [hd.2]) hd.1.le))

/-- For `0 < d < 1/2` and `1 - d ≤ t`, the taper width at `t` is `(1 - t) / d`. -/
theorem width_right (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {t} (ht : 1 - d ≤ t) :
    width d t = (1 - t) / d := by
  rw [width, min_eq_right ((div_le_one hd.1).mpr (by linarith)),
    min_eq_right (div_le_div_of_nonneg_right (by linarith [hd.2]) hd.1.le)]

/-- For `0 < d < 1/2`, the taper width vanishes at time zero. -/
theorem width_zero (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) : width d 0 = 0 := by
  rw [width_left hd hd.1.le, zero_div]

/-- For `0 < d < 1/2`, the taper width vanishes at time one. -/
theorem width_one (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) : width d 1 = 0 := by
  rw [width_right hd (by linarith [hd.1]), sub_self, zero_div]

/-- For `0 < d < 1/2`, clip `t ≤ d` to `d` by `Set.projIcc_of_le_left`. -/
theorem clip_left (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {t} (ht : t ≤ d) : clip d t = d :=
  congrArg Subtype.val (projIcc_of_le_left (show d ≤ 1 - d by linarith [hd.2]) ht)

/-- For `0 < d < 1/2`, clip `t ≥ 1-d` to `1-d` by `Set.projIcc_of_right_le`. -/
theorem clip_right (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {t} (ht : 1 - d ≤ t) :
    clip d t = 1 - d := by
  exact congrArg Subtype.val (projIcc_of_right_le (show d ≤ 1 - d by linarith [hd.2]) ht)

/-- Subtract the affine path between the endpoints of an arc. -/
def deviation (u : ℝ → R3) (t : ℝ) : R3 := u t - lineMap (u 0) (u 1) t

/-- Replace both ends by affine paths, leaving the middle unchanged when
`0 < d < 1/2`. -/
def taper (d : ℝ) (u : ℝ → R3) (t : ℝ) :=
  lineMap (u 0) (u 1) t + width d t • deviation u (clip d t)

private theorem taper_left (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {t} (ht : t ≤ d) :
    taper d u t = lineMap (u 0) (u d) (t / d) := by
  rw [taper, width_left hd ht, clip_left hd ht, deviation]
  simp only [lineMap_apply_module', smul_sub, smul_add, smul_smul, div_mul_cancel₀ _ hd.1.ne']
  abel

private theorem taper_right (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {t} (ht : 1 - d ≤ t) :
    taper d u t = lineMap (u 1) (u (1 - d)) ((1 - t) / d) := by
  rw [taper, width_right hd ht, clip_right hd ht, deviation]
  simp only [lineMap_apply_module', smul_sub, smul_add, smul_smul,
    div_mul_cancel₀ _ hd.1.ne', sub_smul, one_smul]
  abel

private theorem taper_mid (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {t} (ht : t ∈ Icc d (1 - d)) :
    taper d u t = u t := by
  have h : width d t = 1 := by
    rw [width, min_eq_left ((one_le_div hd.1).mpr (by linarith [ht.2])),
      min_eq_right ((one_le_div hd.1).mpr ht.1)]
  rw [taper, h, one_smul, clip, min_eq_right ht.2, max_eq_right ht.1, deviation]
  abel

/-- If `u` is continuous on `[0, 1]`, its deviation from the chord joining its endpoints is
continuous there. -/
theorem deviation_cont (hu : ContinuousOn u (Icc 0 1)) :
    ContinuousOn (deviation u) (Icc 0 1) := by
  unfold deviation
  simp only [lineMap_apply_module']
  fun_prop

/-- If `H (u r) = H (u 0) + r` for all `0 ≤ r ≤ 1`, then `H` vanishes on the deviation of `u`
from its chord at every `0 ≤ t ≤ 1`. -/
theorem deviation_zero (hu : ∀ t ∈ Icc (0 : ℝ) 1, H (u t) = H (u 0) + t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : H (deviation u t) = 0 := by
  simp only [deviation, lineMap_apply_module', map_sub, map_add, map_smul, smul_eq_mul,
    hu t ht, hu 1 (by simp)]
  ring

private def straighten (d : ℝ) (u : ℝ → R3) (r t : ℝ) := lineMap (u t) (taper d u t) r

private theorem straight_cont (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (hu : ContinuousOn u (Icc 0 1)) :
    ContinuousOn (Function.uncurry (straighten d u)) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hc : ContinuousOn (taper d u) (Icc 0 1) := by
    have hc : Continuous (clip d) := continuous_subtype_val.comp
      (continuous_projIcc (h := show d ≤ 1 - d by linarith [hd.2]))
    have h := (deviation_cont hu).comp (s := Icc 0 1) hc.continuousOn fun x _ =>
      Ioo_subset_Icc_self (clip_inside hd x)
    unfold taper
    apply ContinuousOn.add _ ((width_cont d).continuousOn.smul h)
    change ContinuousOn (fun t : ℝ => lineMap (u 0) (u 1) t) (Icc 0 1)
    simp only [lineMap_apply_module']
    fun_prop
  unfold Function.uncurry straighten
  simp only [lineMap_apply_module]
  have hs : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun _ h => h.2
  exact ((continuousOn_const.sub continuousOn_fst).smul (hu.comp continuousOn_snd hs)).add
    (continuousOn_fst.smul (hc.comp continuousOn_snd hs))

private theorem straight_height (hd : d ∈ Ioo (0 : ℝ) (1 / 2))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, H (u t) = H (u 0) + t)
    (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    H (straighten d u r t) = H (u 0) + t := by
  simp only [straighten, taper, lineMap_apply_module', map_add, map_sub, map_smul, smul_eq_mul,
    deviation_zero hu (Ioo_subset_Icc_self (clip_inside hd t)), hu t ht, hu 1 (by simp)]
  ring

private theorem straight_left (hd : d ∈ Ioo (0 : ℝ) (1 / 2))
    (hu : StrictMonoOn (H ∘ u) (Icc 0 d)) {r} (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (H ∘ straighten d u r) (Icc 0 d) := by
  apply interpolate_strict hu _ hr
  intro x hx y hy e
  have hv : H (u 0) < H (u d) := hu (left_mem_Icc.mpr hd.1.le)
    (right_mem_Icc.mpr hd.1.le) hd.1
  simp only [Function.comp_apply, taper_left hd hx.2, taper_left hd hy.2,
    lineMap_apply_module', map_add, map_smul, smul_eq_mul, map_sub]
  exact add_lt_add_left (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right e hd.1)
    (sub_pos.mpr hv)) _

private theorem straight_right (hd : d ∈ Ioo (0 : ℝ) (1 / 2))
    (hu : StrictMonoOn (H ∘ u) (Icc (1 - d) 1)) {r} (hr : r ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (H ∘ straighten d u r) (Icc (1 - d) 1) := by
  apply interpolate_strict hu _ hr
  intro x hx y hy e
  have he : 1 - d < 1 := by linarith [hd.1]
  have hv : H (u (1 - d)) < H (u 1) := hu (left_mem_Icc.mpr he.le)
    (right_mem_Icc.mpr he.le) he
  simp only [Function.comp_apply, taper_right hd hx.1, taper_right hd hy.1,
    lineMap_apply_module', map_add, map_smul, smul_eq_mul, map_sub]
  exact add_lt_add_left (mul_lt_mul_of_neg_right (div_lt_div_of_pos_right
    (sub_lt_sub_left e _) hd.1) (sub_neg.mpr hv)) _

private theorem straight_zero (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (u : ℝ → R3) (r : ℝ) :
    straighten d u r 0 = u 0 := by simp [straighten, taper, width_zero hd]

private theorem straight_one (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) (u : ℝ → R3) (r : ℝ) :
    straighten d u r 1 = u 1 := by simp [straighten, taper, width_one hd]

/-- Simultaneously straighten short end intervals of two graphs while
preserving eventual rounded comparison with any fixed parametrization. -/
theorem Graphs.straighten (h : Graphs H u v) :
    ∃ d ∈ Ioo (0 : ℝ) (1 / 2), ∀ g, RoundedTo (tour u v) g ↔
      RoundedTo (tour (taper d u) (taper d v)) g := by
  obtain ⟨P, U, hu, h₁, h₂⟩ := h.ends 0 (Or.inl rfl)
  obtain ⟨Q, V, hv, k₁, k₂⟩ := h.ends 1 (Or.inr rfl)
  obtain ⟨a, ha, hu⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨b, hb, hv⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨d, hd₀, hd⟩ := exists_between
    (lt_min (lt_min ha hb) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨⟨hda, hdb⟩, hd₁⟩ := (lt_min_iff.mp hd).imp_left lt_min_iff.mp
  have hl : Icc 0 d ⊆ Icc (0 : ℝ) 1 ∩ U := by
    intro x hx
    refine ⟨⟨hx.1, by linarith [hx.2]⟩, hu ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hda
  have hr : Icc (1 - d) 1 ⊆ Icc (0 : ℝ) 1 ∩ V := by
    intro x hx
    refine ⟨⟨by linarith [hx.1], hx.2⟩, hv ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith [hx.1]
  have hd' : d ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hd₀, hd₁⟩
  have l₁ := fun r hr => straight_left hd' (h₁.mono hl) (r := r) hr
  have l₂ := fun r hr => straight_left hd' (h₂.mono hl) (r := r) hr
  have r₁ := fun r hq => straight_right hd' (k₁.mono hr) (r := r) hq
  have r₂ := fun r hq => straight_right hd' (k₂.mono hr) (r := r) hq
  have eu := straight_height hd' (H := H) (u := u) (fun t ht => (h.height t ht).1)
  have ev := straight_height hd' (H := H) (u := v)
    (fun t ht => by rw [← h.start]; exact (h.height t ht).2)
  refine ⟨d, hd', fun g => ?_⟩
  have e : RoundedTo (tour (CappedArc.straighten d u 0) (CappedArc.straighten d v 0)) g ↔
      RoundedTo (tour (CappedArc.straighten d u 1) (CappedArc.straighten d v 1)) g := by
    refine compare_graphs H (straight_cont hd' h.first) (straight_cont hd' h.second)
      (fun r _ => by simp [straight_zero hd', straight_one hd', h.start, h.finish]) ?_ ?_ ?_ ?_ g
    · intro r _ x hx y hy e
      rw [Function.comp_apply, Function.comp_apply, eu r hx, eu r hy]
      exact add_lt_add_right e _
    · intro r _ t ht
      rw [Function.comp_apply, Function.comp_apply, eu r ht, ev r ht, h.start]
    · intro r hrt t ht e
      rcases le_or_gt t d with ha | ha
      · have a := l₁ r hrt (left_mem_Icc.mpr hd₀.le) ⟨ht.1.le, ha⟩ ht.1
        have b := l₂ r hrt (left_mem_Icc.mpr hd₀.le) ⟨ht.1.le, ha⟩ ht.1
        simp only [Function.comp_apply, neg_apply, neg_lt_neg_iff, straight_zero hd',
          h.start, e] at a b
        exact a.not_ge b.le
      rcases le_or_gt (1 - d) t with hb | hb
      · have hd'' : 1 - d ≤ 1 := by linarith
        have a := r₁ r hrt ⟨hb, ht.2.le⟩ (right_mem_Icc.mpr hd'') ht.2
        have b := r₂ r hrt ⟨hb, ht.2.le⟩ (right_mem_Icc.mpr hd'') ht.2
        simp only [Function.comp_apply, neg_apply, neg_lt_neg_iff, straight_one hd',
          h.finish, e] at a b
        exact a.not_ge b.le
      apply h.separate t ht
      simpa [CappedArc.straighten, taper_mid hd' (show t ∈ Icc d (1-d) from ⟨ha.le,hb.le⟩)]
        using e
    · intro r _ x hx
      rcases hx with rfl | rfl
      · refine ⟨P, Iio d, Iio_mem_nhds hd₀, ?_⟩
        filter_upwards [eventually_mem_nhdsWithin] with q hq
        have hs : Icc (0 : ℝ) 1 ∩ Iio d ⊆ Icc 0 d := fun _ h => ⟨h.1.1, le_of_lt h.2⟩
        exact ⟨(l₁ q hq).mono hs, (l₂ q hq).mono hs⟩
      · refine ⟨Q, Ioi (1 - d), Ioi_mem_nhds (by linarith), ?_⟩
        filter_upwards [eventually_mem_nhdsWithin] with q hq
        have hs : Icc (0 : ℝ) 1 ∩ Ioi (1 - d) ⊆ Icc (1 - d) 1 :=
          fun _ h => ⟨le_of_lt h.2, h.1.2⟩
        exact ⟨(r₁ q hq).mono hs, (r₂ q hq).mono hs⟩
  have l (w) : CappedArc.straighten d w 0 = w := by ext1 t; simp [CappedArc.straighten]
  have r (w) : CappedArc.straighten d w 1 = taper d w := by ext1 t; simp [CappedArc.straighten]
  rwa [l, l, r, r] at e

end MathlibExt.Topology.Knot.CappedArc
