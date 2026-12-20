/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.MeasureTheory.Measure.Hausdorff.Circle
import Mathlib.Topology.Connected.HausdorffMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The planar isoperimetric inequality

Use the two coordinate projections simultaneously. For a coordinate `x` of the boundary,
centred so that its range is `[-r,r]`, sweep each point horizontally back to the axis.
The sweep covers the region and costs at most `|x|` times the vertical variation. At the
same time sweep a disk of radius `r`: half the area to the left of `x` varies at rate
`sqrt (r² - x²)` and goes from zero to half the disk area and back. Interchange `x` and `y`
and add. The resulting pair of coefficients has norm at most the sum of the two radii;
equality for equal radii forces the boundary onto a circle.

We implement these estimates on short arcs using just rectangles and Hausdorff measure,
without differentiating a parametrisation or assuming a regular boundary.
-/

namespace MetaMathlibExt
namespace Isoperimetry

open Set MeasureTheory Metric Filter Real
open scoped ENNReal Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### Two simultaneous variation bounds -/

/-- A superadditive allowance for changes in two real functions on subintervals. -/
private structure Controls (S : ℝ → ℝ → ℝ) (a b : ℝ) (f g : ℝ → ℝ) : Prop where
  add : ∀ {u v w}, a ≤ u → u ≤ v → v ≤ w → w ≤ b → S u v + S v w ≤ S u w
  bound : ∀ {u v}, a ≤ u → u ≤ v → v ≤ b → |f v - f u| + |g v - g u| ≤ S u v

variable {S : ℝ → ℝ → ℝ} {a b : ℝ} {f h k : ℝ → ℝ}

private theorem Controls.swap (H : Controls S a b f h) : Controls S a b h f :=
  ⟨H.add, fun ha huv hb ↦ by rw [add_comm]; exact H.bound ha huv hb⟩

/-- One may change the first function at a cut, translating to preserve continuity. -/
private theorem Controls.splice (H : Controls S a b f h) (K : Controls S a b k h) (p : ℝ) :
    Controls S a b (fun t ↦ if t ≤ p then f t else f p + (k t - k p)) h := by
  refine ⟨H.add, ?_⟩
  intro u v ha huv hb
  by_cases hv : v ≤ p
  · rw [ite_eq_left hv, ite_eq_left (huv.trans hv)]
    exact H.bound ha huv hb
  rw [ite_eq_right hv]
  by_cases hu : u ≤ p
  · rw [ite_eq_left hu, show f p + (k v - k p) - f u = (k v - k p) + (f p - f u) by ring]
    have hpv := le_of_not_ge hv
    linarith only [abs_add_le (k v - k p) (f p - f u), abs_sub_le (h v) (h p) (h u),
      H.bound ha hu (hpv.trans hb), K.bound (ha.trans hu) hpv hb, H.add ha hu hpv hb]
  · rw [ite_eq_right hu, show f p + (k v - k p) - (f p + (k u - k p)) = k v - k u by ring]
    exact K.bound ha huv hb

/-- Extrema in the two coordinates need not occur at the same times. -/
private theorem Controls.osc (H : Controls S a b f h) (p q : ℝ) (hp : p ∈ Icc a b)
    (hq : q ∈ Icc a b) : ∃ F, Controls S a b F h ∧ |F b - F a| = |f q - f p| := by
  wlog hpq : p ≤ q generalizing p q
  · rw [abs_sub_comm]
    exact this q p hq hp (le_of_not_ge hpq)
  -- Freeze the first coordinate before `p` and after `q`.
  have z (x : ℝ) : Controls S a b (fun _ ↦ x) h := by
    refine ⟨H.add, ?_⟩
    intro u v ha huv hb
    simpa using (le_add_of_nonneg_left (abs_nonneg (f v - f u))).trans (H.bound ha huv hb)
  have stop : Controls S a b (fun t ↦ f (min t q)) h := by
    convert H.splice (z 0) q using 1
    funext t
    split
    · exact congrArg f (min_eq_left ‹_›)
    · rw [min_eq_right (le_of_not_ge ‹_›), sub_self, add_zero]
  refine ⟨_, (z (f p)).splice stop p, ?_⟩
  simp only [ite_eq_left hp.1, min_eq_right hq.2, min_eq_left hpq]
  split
  · have : p = q := by grind
    rw [this]
  · ring_nf

private theorem Controls.flip (H : Controls S a b f h) (p : ℝ) :
    Controls S a b (fun t ↦ if t ≤ p then f t else f p + (-f t - -f p)) h := by
  refine H.splice (k := fun t ↦ -f t) ⟨H.add, ?_⟩ p
  intro u v ha huv hb
  rw [neg_sub_neg, abs_sub_comm (f u)]
  exact H.bound ha huv hb

/-- A closed curve pays twice for an excursion between two values. -/
private theorem Controls.excursion (H : Controls S a b f h) (he : f b = f a)
    (p q : ℝ) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) :
    ∃ F, Controls S a b F h ∧ |F b - F a| = 2 * |f q - f p| := by
  wlog hpq : p ≤ q generalizing p q
  · rw [abs_sub_comm]
    exact this q p hq hp (le_of_not_ge hpq)
  refine ⟨_, (H.flip p).flip q, ?_⟩
  have hflip (l : ℝ → ℝ) {t z : ℝ} (ht : z ≤ t) :
      (if t ≤ z then l t else l z + (-l t - -l z)) = 2 * l z - l t := by
    split
    · have : z = t := by order
      rw [this]; ring
    · ring
  rw [hflip (fun t ↦ if t ≤ p then f t else f p + (-f t - -f p)) hq.2,
    hflip f hpq, hflip f hp.2, ite_eq_left hq.1, ite_eq_left hp.1, he,
    show 2 * (2 * f p - f q) - (2 * f p - f a) - f a = -(2 * (f q - f p)) by ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem dot_le {x y u v r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : x ^ 2 + y ^ 2 = r ^ 2) (hu : u ^ 2 + v ^ 2 = s ^ 2) : x*u + y*v ≤ r*s := by
  have he : (x*u + y*v)^2 + (x*v - y*u)^2 = (r*s)^2 := by
    rw [mul_pow, ← hx, ← hu]; ring
  nlinarith [sq_nonneg (x*v - y*u), mul_nonneg hr hs]

private theorem dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private structure Trace (g : ℝ → Plane) : Prop where
  cont : Continuous g
  simple : InjOn g (Ico 0 1)
  finite : μH[1] (range g) ≠ ∞

variable {g : ℝ → Plane}

private theorem Trace.finiteOn (H : Trace g) (a b : ℝ) : μH[1] (g '' Icc a b) ≠ ∞ :=
  ne_top_of_le_ne_top H.finite (measure_mono (image_subset_range _ _))

private theorem Trace.disj (H : Trace g) {u v w : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hvw : v ≤ w) (hw : w ≤ 1) : AEDisjoint μH[1] (g '' Icc u v) (g '' Icc v w) := by
  change μH[1] (g '' Icc u v ∩ g '' Icc v w) = 0
  refine measure_mono_null (t := {g v, g 1}) ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    rcases (hy.2.trans hw).eq_or_lt with rfl | hy'
    · exact Or.inr he.symm
    have hxy := hx.2.trans hy.1
    have e := H.simple ⟨hu.trans hx.1, hxy.trans_lt hy'⟩ ⟨hu.trans huv |>.trans hy.1, hy'⟩ he.symm
    exact Or.inl (congrArg g (le_antisymm hx.2 (e.symm ▸ hy.1)))
  · have := Measure.nullSingletonClass_hausdorff Plane one_pos
    exact ((Set.finite_singleton (g 1)).insert (g v)).measure_zero _

private theorem Trace.length_add (H : Trace g) {u v w : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hvw : v ≤ w) (hw : w ≤ 1) :
    μH[1].real (g '' Icc u w) = μH[1].real (g '' Icc u v) + μH[1].real (g '' Icc v w) := by
  rw [← Icc_union_Icc_eq_Icc huv hvw, image_union]
  exact measureReal_union₀ (isCompact_Icc.image H.cont).measurableSet.nullMeasurableSet
    (H.disj hu huv hvw hw) (H.finiteOn _ _) (H.finiteOn _ _)

private theorem Trace.control (H : Trace g) (ha : 0 ≤ a) (hb : b ≤ 1)
    {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (he : x ^ 2 + y ^ 2 = r ^ 2) :
    Controls (fun u v ↦ r * μH[1].real (g '' Icc u v)) a b
      (fun t ↦ x * g t 0) (fun t ↦ y * g t 1) := by
  refine ⟨?_, ?_⟩
  · intro u v w hu huv hvw hw
    rw [H.length_add (ha.trans hu) huv hvw (hw.trans hb), mul_add]
  intro u v _ huv _
  have hdist := (isPreconnected_Icc.image g H.cont.continuousOn).edist_le_hausdorffMeasure
    (mem_image_of_mem g (right_mem_Icc.mpr huv)) (mem_image_of_mem g (left_mem_Icc.mpr huv))
  have hd : dist (g v) (g u) ≤ μH[1].real (g '' Icc u v) := by
    simpa [edist_dist, Measure.real] using ENNReal.toReal_mono (H.finiteOn u v) hdist
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
  refine (dot_le hr dist_nonneg he ?_).trans (mul_le_mul_of_nonneg_left hd hr)
  rw [sq_abs, sq_abs, dist_sq]

end
end Isoperimetry
end MetaMathlibExt
