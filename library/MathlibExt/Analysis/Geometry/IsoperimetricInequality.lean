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

private theorem dot_le {x y u v r s : ℝ} (hrs : 0 ≤ r * s)
    (hx : x ^ 2 + y ^ 2 = r ^ 2) (hu : u ^ 2 + v ^ 2 = s ^ 2) : x*u + y*v ≤ r*s := by
  have he : (x*u + y*v)^2 + (x*v - y*u)^2 = (r*s)^2 := by
    rw [mul_pow, ← hx, ← hu]; ring
  by_contra hlt
  have := mul_self_lt_mul_self hrs (not_le.mp hlt)
  nlinarith [sq_nonneg (x*v - y*u)]

private theorem dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private structure Trace (g : ℝ → Plane) : Prop where
  cont : Continuous g
  simple : InjOn g (Ico 0 1)
  finiteOn : ∀ a b, μH[1] (g '' Icc a b) ≠ ∞

variable {g : ℝ → Plane}

private theorem Trace.disj (H : Trace g) {u v w : ℝ} (hu : 0 ≤ u)
    (hw : w ≤ 1) : AEDisjoint μH[1] (g '' Icc u v) (g '' Icc v w) := by
  change μH[1] (g '' Icc u v ∩ g '' Icc v w) = 0
  refine measure_mono_null (t := {g v, g 1}) ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    rcases (hy.2.trans hw).eq_or_lt with rfl | hy'
    · exact Or.inr he.symm
    have hxy := hx.2.trans hy.1
    have e := H.simple ⟨hu.trans hx.1, hxy.trans_lt hy'⟩
      ⟨(hu.trans (hx.1.trans hx.2)).trans hy.1, hy'⟩ he.symm
    exact Or.inl (congrArg g (le_antisymm hx.2 (e.symm ▸ hy.1)))
  · have := Measure.nullSingletonClass_hausdorff Plane one_pos
    exact ((Set.finite_singleton (g 1)).insert (g v)).measure_zero _

private theorem Trace.length_add (H : Trace g) {u v w : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hvw : v ≤ w) (hw : w ≤ 1) :
    μH[1].real (g '' Icc u w) = μH[1].real (g '' Icc u v) + μH[1].real (g '' Icc v w) := by
  rw [← Icc_union_Icc_eq_Icc huv hvw, image_union]
  exact measureReal_union₀ (isCompact_Icc.image H.cont).measurableSet.nullMeasurableSet
    (H.disj hu hw) (H.finiteOn _ _) (H.finiteOn _ _)

private theorem Trace.control (H : Trace g) (ha : 0 ≤ a) (hb : b ≤ 1)
    {x y r : ℝ} (hr : 0 ≤ r) (he : x ^ 2 + y ^ 2 = r ^ 2) :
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
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul]
  refine (dot_le (x := |x|) (y := |y|) (mul_nonneg hr dist_nonneg)
    (by rw [sq_abs, sq_abs]; exact he) ?_).trans (mul_le_mul_of_nonneg_left hd hr)
  rw [sq_abs, sq_abs, dist_sq]

/-! ### Rectangular estimates for the two sweeps -/

private theorem rectangle {i j : Fin 2} (hij : i ≠ j) {l u v w : ℝ} (hl : l ≤ u) (hv : v ≤ w)
    {T : Set Plane} (hT : ∀ p ∈ T, p i ∈ Icc l u ∧ p j ∈ Icc v w) :
    volume T ≠ ∞ ∧ volume.real T ≤ (u - l) * (w - v) := by
  have hp : MeasurePreserving (fun p : Plane ↦ (p i, p j)) volume
      ((volume : Measure ℝ).prod volume) := by
    have h := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
    rw [Measure.volume_eq_prod] at h
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h
    · exact Measure.measurePreserving_swap.comp h
    · exact (hij rfl).elim
  have hm := (measurableSet_Icc (a := l) (b := u)).prod
    (measurableSet_Icc (a := v) (b := w))
  have hle : volume T ≤ ((volume : Measure ℝ).prod volume) (Icc l u ×ˢ Icc v w) := by
    rw [← hp.measure_preimage hm.nullMeasurableSet]
    exact measure_mono fun p hp ↦ hT p hp
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc] at hle
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := u - l))
    (ENNReal.ofReal_ne_top (r := w - v))
  exact ⟨ne_top_of_le_ne_top hf hle, by
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hl),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hv)] using ENNReal.toReal_mono hf hle⟩

private def shadow (i j : Fin 2) (c : ℝ) (T : Set Plane) : Set Plane :=
  {p | ∃ q ∈ T, p i ∈ uIcc c (q i) ∧ p j = q j}

private theorem shadow_union (i j : Fin 2) (c : ℝ) (T U : Set Plane) :
    shadow i j c (T ∪ U) = shadow i j c T ∪ shadow i j c U := by
  ext p
  simp only [shadow, mem_ofPred_eq, mem_union]
  aesop

private theorem shadow_le {i j : Fin 2} (hij : i ≠ j) {c z ε l u : ℝ}
    (hε : 0 ≤ ε) (hl : l ≤ u) {T : Set Plane}
    (hi : ∀ p ∈ T, |p i - z| ≤ ε) (hj : ∀ p ∈ T, p j ∈ Icc l u) :
    volume (shadow i j c T) ≠ ∞ ∧ volume.real (shadow i j c T) ≤ (|z - c| + 2 * ε) * (u - l) := by
  have h := rectangle hij (show min c z - ε ≤ max c z + ε by
    linarith [min_le_max (a := c) (b := z)]) hl (T := shadow i j c T) (by
      rintro p ⟨q, hq, hp, he⟩
      refine ⟨uIcc_subset_Icc ?_ ?_ hp, he.symm ▸ hj q hq⟩
      · constructor <;> linarith [min_le_left c z, le_max_left c z]
      · have := abs_le.mp (hi q hq)
        constructor <;> linarith [min_le_right c z, le_max_right c z])
  rwa [show max c z + ε - (min c z - ε) = |z - c| + 2 * ε by
    rw [← max_sub_min_eq_abs]; ring] at h

private def height (r x : ℝ) := √(r ^ 2 - x ^ 2)

private def cap (r x : ℝ) := volume.real (ball (0 : Plane) r ∩ {p | p 0 < x}) / 2

private theorem in_disk {p : Plane} {r : ℝ} (hp : p ∈ ball (0 : Plane) r) :
    p 0 ^ 2 + p 1 ^ 2 < r ^ 2 := by
  have h := sq_lt_sq' (by linarith [dist_nonneg (x := p) (y := (0 : Plane)), mem_ball.mp hp] :
    -r < dist p 0) (mem_ball.mp hp)
  rw [dist_sq] at h
  simpa using h

private theorem disk_area (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball c r) = π * r ^ 2 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le, mul_comm]

private theorem cap_range {r : ℝ} (hr : 0 ≤ r) : 2 * |cap r r - cap r (-r)| = π * r ^ 2 := by
  have h (p : Plane) (hp : p ∈ ball (0 : Plane) r) : |p 0| < r := by
    apply abs_lt.mpr
    exact abs_lt_of_sq_lt_sq' (by linarith [in_disk hp, sq_nonneg (p 1)]) hr
  have hi : ball (0 : Plane) r ∩ {p | p 0 < r} = ball (0 : Plane) r :=
    inter_eq_self_of_subset_left fun p hp ↦ (abs_lt.mp (h p hp)).2
  have lo : ball (0 : Plane) r ∩ {p | p 0 < -r} = ∅ := by
    ext p
    exact iff_of_false (fun hp ↦ (abs_lt.mp (h p hp.1)).1.not_ge (le_of_lt hp.2)) (by simp)
  rw [cap, cap, hi, lo, measureReal_empty, disk_area _ hr, zero_div, sub_zero,
    abs_of_nonneg (by positivity)]
  ring

private theorem cap_le {r l u M : ℝ} (hl : l ≤ u)
    (h : ∀ x ∈ Icc l u, height r x ≤ M) : |cap r u - cap r l| ≤ M * (u - l) := by
  have hM : 0 ≤ M := (sqrt_nonneg _).trans (h l ⟨le_rfl, hl⟩)
  let D := ball (0 : Plane) r
  let A (x : ℝ) := D ∩ {p | p 0 < x}
  have hf (x) : volume (A x) ≠ ∞ :=
    (isBounded_ball.subset (show A x ⊆ D from inter_subset_left)).measure_lt_top.ne
  have hsub : A l ⊆ A u := fun p hp ↦ ⟨hp.1, lt_of_lt_of_le hp.2 hl⟩
  have hrect := rectangle (show (0 : Fin 2) ≠ 1 by decide) hl (neg_le_self hM)
    (T := A u \ A l) (by
      rintro p ⟨⟨hp, hpu⟩, hn⟩
      have hpl : l ≤ p 0 := le_of_not_gt fun he ↦ hn ⟨hp, he⟩
      have hmem : p 0 ∈ Icc l u := ⟨hpl, le_of_lt hpu⟩
      refine ⟨hmem, abs_le.mp (le_trans ?_ (h _ hmem))⟩
      rw [height, ← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by linarith [in_disk hp]))
  have hvol := le_measureReal_sdiff (s₁ := A u) (hf l)
  change |volume.real (A u) / 2 - volume.real (A l) / 2| ≤ _
  rw [abs_of_nonneg (by linarith [measureReal_mono hsub (hf u)])]
  linarith only [hrect.2, hvol]

/-- The two extrema, recorded as times on a compact subarc. -/
private structure Span (g : ℝ → Plane) (a b : ℝ) (i : Fin 2) where
  lo : ℝ
  hi : ℝ
  left : lo ∈ Icc a b
  right : hi ∈ Icc a b
  bounds : ∀ p ∈ g '' Icc a b, p i ∈ Icc (g lo i) (g hi i)

private def Span.width {i : Fin 2} (X : Span g a b i) := g X.hi i - g X.lo i

private theorem Span.nonneg {i : Fin 2} (X : Span g a b i) : 0 ≤ X.width :=
  sub_nonneg.mpr (X.bounds _ (mem_image_of_mem _ X.left)).2

private theorem Trace.span (H : Trace g) (hab : a ≤ b) (i : Fin 2) : Nonempty (Span g a b i) := by
  have h : Continuous (fun t ↦ g t i) := (PiLp.continuous_apply _ _ i).comp H.cont
  obtain ⟨l, hl, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) h.continuousOn
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) h.continuousOn
  exact ⟨⟨l, u, hl, hu, by rintro _ ⟨t, ht, rfl⟩; exact ⟨hmin ht, hmax ht⟩⟩⟩

private theorem Span.cap_bound {i : Fin 2} (X : Span g a b i) (H : Trace g) {r c M : ℝ}
    (hh : ∀ p ∈ g '' Icc a b, height r (p i - c) ≤ M) :
    |cap r (g b i - c) - cap r (g a i - c)| ≤ M * X.width := by
  have hab := X.left.1.trans X.left.2
  have hb := mem_image_of_mem g (right_mem_Icc.mpr hab)
  have ha := mem_image_of_mem g (left_mem_Icc.mpr hab)
  have hM : 0 ≤ M := (sqrt_nonneg _).trans (hh _ ha)
  have hc : Continuous (fun p : Plane ↦ p i - c) :=
    (PiLp.continuous_apply _ _ i).sub continuous_const
  have hcon := (isPreconnected_Icc.image g H.cont.continuousOn).image _ hc.continuousOn
    (s := g '' Icc a b)
  have aux (p q : Plane) (hp : p ∈ g '' Icc a b) (hq : q ∈ g '' Icc a b)
      (hle : p i - c ≤ q i - c) : |cap r (q i - c) - cap r (p i - c)| ≤ M * X.width := by
    apply (cap_le hle ?_).trans
    · exact mul_le_mul_of_nonneg_left (by
        unfold width; linarith [(X.bounds p hp).1, (X.bounds q hq).2]) hM
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hcon.Icc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) hx
    exact hh z hz
  rcases le_total (g a i - c) (g b i - c) with h | h
  · exact aux _ _ ha hb h
  · rw [abs_sub_comm]; exact aux _ _ hb ha h

private theorem Span.weighted (X : Span g a b 0) (Y : Span g a b 1) (H : Trace g)
    (ha : 0 ≤ a) (hb : b ≤ 1) {x y : ℝ} :
    x * X.width + y * Y.width ≤ √(x ^ 2 + y ^ 2) * μH[1].real (g '' Icc a b) := by
  have hc := H.control ha hb (x := x) (y := y) (sqrt_nonneg _) (sq_sqrt (by positivity)).symm
  obtain ⟨F, hF, heF⟩ := hc.osc _ _ X.left X.right
  obtain ⟨G, hG, heG⟩ := hF.swap.osc _ _ Y.left Y.right
  have h := hG.swap.bound le_rfl (X.left.1.trans X.left.2) le_rfl
  rw [heF, heG, ← mul_sub, ← mul_sub] at h
  change |x * X.width| + |y * Y.width| ≤ _ at h
  linarith [le_abs_self (x * X.width), le_abs_self (y * Y.width)]

private def rate (c : Plane) (r s : ℝ) (p : Plane) : ℝ :=
  √((height r (p 0 - c 0) + |p 1 - c 1|) ^ 2 + (height s (p 1 - c 1) + |p 0 - c 0|) ^ 2)

private theorem rate_cont (c : Plane) (r s : ℝ) : Continuous (rate c r s) := by
  unfold rate height
  fun_prop

private def sweeps (c : Plane) (T : Set Plane) :=
  volume.real (shadow 0 1 (c 0) T) + volume.real (shadow 1 0 (c 1) T)

private theorem sweeps_union (c : Plane) (T U : Set Plane) :
    sweeps c (T ∪ U) ≤ sweeps c T + sweeps c U := by
  simp only [sweeps, shadow_union]
  linarith only [measureReal_union_le (μ := volume) (shadow 0 1 (c 0) T) (shadow 0 1 (c 0) U),
    measureReal_union_le (μ := volume) (shadow 1 0 (c 1) T) (shadow 1 0 (c 1) U)]

/-- If the two coordinates and the heights vary little, one pair of coefficients
suffices for both sweeps throughout the arc. -/
private theorem Trace.local_bound (H : Trace g) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (c z : Plane) (r s : ℝ) {ε : ℝ}
    (h : ∀ p ∈ g '' Icc a b, |p 0 - z 0| ≤ ε ∧ |p 1 - z 1| ≤ ε ∧
      height r (p 0 - c 0) ≤ height r (z 0 - c 0) + ε ∧
      height s (p 1 - c 1) ≤ height s (z 1 - c 1) + ε) :
    sweeps c (g '' Icc a b) + |cap r (g b 0 - c 0) - cap r (g a 0 - c 0)| +
      |cap s (g b 1 - c 1) - cap s (g a 1 - c 1)| ≤
        (rate c r s z + 6 * ε) * μH[1].real (g '' Icc a b) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h _ (mem_image_of_mem g (left_mem_Icc.mpr hab))).1
  obtain ⟨X⟩ := H.span hab 0
  obtain ⟨Y⟩ := H.span hab 1
  have hX := (shadow_le (show (0 : Fin 2) ≠ 1 by decide) (c := c 0) hε
    (sub_nonneg.mp Y.nonneg) (fun p hp ↦ (h p hp).1) Y.bounds).2
  have hY := (shadow_le (show (1 : Fin 2) ≠ 0 by decide) (c := c 1) hε
    (sub_nonneg.mp X.nonneg) (fun p hp ↦ (h p hp).2.1) X.bounds).2
  have hR := X.cap_bound H (r := r) (c := c 0) (fun p hp ↦ (h p hp).2.2.1)
  have hS := Y.cap_bound H (r := s) (c := c 1) (fun p hp ↦ (h p hp).2.2.2)
  have hW := X.weighted Y H ha hb
    (x := height r (z 0 - c 0) + |z 1 - c 1|) (y := height s (z 1 - c 1) + |z 0 - c 0|)
  have hx : X.width ≤ μH[1].real (g '' Icc a b) := by
    simpa using X.weighted Y H ha hb (x := 1) (y := 0)
  have hy : Y.width ≤ μH[1].real (g '' Icc a b) := by
    simpa using X.weighted Y H ha hb (x := 0) (y := 1)
  unfold sweeps rate
  unfold Span.width height at *
  linarith only [hX, hY, hR, hS, hW, mul_le_mul_of_nonneg_left hx hε,
    mul_le_mul_of_nonneg_left hy hε]

/-! ### From small arcs to the closed curve -/

private theorem chain {P : ℝ → ℝ → Prop} (hab : a ≤ b)
    (join : ∀ {u v w}, a ≤ u → u ≤ v → v ≤ w → w ≤ b → P u v → P v w → P u w)
    (loc : ∀ x ∈ Icc a b, ∃ V ∈ 𝓝 x, ∀ u v, a ≤ u → u ≤ v → v ≤ b → Icc u v ⊆ V → P u v) :
    P a b := by
  choose V hV h using loc
  let U (x : Icc a b) := (Subtype.val : Icc a b → ℝ) ⁻¹' interior (V x x.2)
  have hc : univ ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr
    (hV x x.2)⟩
  obtain ⟨t, ht, hm, ⟨N, hN⟩, hs⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (fun _ ↦ isOpen_interior.preimage continuous_subtype_val) hc
  have step (n : ℕ) : P (t n) (t (n + 1)) := by
    obtain ⟨x, hx⟩ := hs n
    refine h x x.2 _ _ (t n).2.1 (hm n.le_succ) (t (n + 1)).2.2 ?_
    intro y hy
    have hy' : y ∈ Icc a b := ⟨(t n).2.1.trans hy.1, hy.2.trans (t (n + 1)).2.2⟩
    exact interior_subset (hx (a := ⟨y, hy'⟩) ⟨hy.1, hy.2⟩)
  have upto (n : ℕ) : P a (t (n + 1)) := by
    induction n with
    | zero => simpa only [ht] using step 0
    | succ n ih =>
      exact join le_rfl (t (n + 1)).2.1 (hm (Nat.le_succ _)) (t _).2.2 ih (step _)
  simpa only [hN _ N.le_succ] using upto N

private theorem Trace.integrable (H : Trace g) (c : Plane) (r s a b : ℝ) :
    IntegrableOn (rate c r s) (g '' Icc a b) μH[1] := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image H.cont).exists_bound_of_continuousOn
    (s := g '' Icc a b) (rate_cont c r s).continuousOn
  exact IntegrableOn.of_bound (H.finiteOn a b).lt_top (rate_cont c r s).aestronglyMeasurable M
    ((ae_restrict_mem (isCompact_Icc.image H.cont).measurableSet).mono hM)

private def allowance (g : ℝ → Plane) (c : Plane) (r s ε a b : ℝ) :=
  (∫ p in g '' Icc a b, rate c r s p ∂μH[1]) + 7 * ε * μH[1].real (g '' Icc a b) -
    sweeps c (g '' Icc a b)

private theorem Trace.allowance_add (H : Trace g) (c : Plane) (r s ε : ℝ) {u v w : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ 1) :
    allowance g c r s ε u v + allowance g c r s ε v w ≤ allowance g c r s ε u w := by
  unfold allowance
  rw [H.length_add hu huv hvw hw, ← Icc_union_Icc_eq_Icc huv hvw, image_union,
    setIntegral_union₀ (H.disj hu hw)
      (isCompact_Icc.image H.cont).measurableSet.nullMeasurableSet
      (H.integrable c r s u v) (H.integrable c r s v w)]
  linarith only [sweeps_union c (g '' Icc u v) (g '' Icc v w)]

private theorem Trace.caps (H : Trace g) (c : Plane) (r s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Controls (allowance g c r s ε) 0 1 (fun t ↦ cap r (g t 0 - c 0))
      (fun t ↦ cap s (g t 1 - c 1)) := by
  refine ⟨H.allowance_add c r s ε, ?_⟩
  intro a b ha hab hb
  let P (u v : ℝ) := |cap r (g v 0 - c 0) - cap r (g u 0 - c 0)| +
    |cap s (g v 1 - c 1) - cap s (g u 1 - c 1)| ≤ allowance g c r s ε u v
  apply chain (P := P) hab
  · intro u v w hu huv hvw hw h₁ h₂
    unfold P at *
    linarith only [h₁, h₂, H.allowance_add c r s ε (ha.trans hu) huv hvw (hw.trans hb),
      abs_sub_le (cap r (g w 0 - c 0)) (cap r (g v 0 - c 0)) (cap r (g u 0 - c 0)),
      abs_sub_le (cap s (g w 1 - c 1)) (cap s (g v 1 - c 1)) (cap s (g u 1 - c 1))]
  intro x _
  let V := {t | |g t 0 - g x 0| ≤ ε ∧ |g t 1 - g x 1| ≤ ε ∧
    height r (g t 0 - c 0) ≤ height r (g x 0 - c 0) + ε ∧
    height s (g t 1 - c 1) ≤ height s (g x 1 - c 1) + ε ∧
    rate c r s (g x) - ε ≤ rate c r s (g t)}
  have hV : V ∈ 𝓝 x := by
    have hx (i : Fin 2) : Continuous (fun t ↦ g t i) := (PiLp.continuous_apply _ _ i).comp H.cont
    have hh (i : Fin 2) (d : ℝ) : Continuous (fun t ↦ height d (g t i - c i)) :=
      (continuous_const.sub (((hx i).sub continuous_const).pow 2)).sqrt
    change ∀ᶠ t in 𝓝 x, t ∈ V
    filter_upwards [((hx 0).continuousAt (x := x)).eventually (ball_mem_nhds _ hε),
      ((hx 1).continuousAt (x := x)).eventually (ball_mem_nhds _ hε),
      ((hh 0 r).continuousAt (x := x)).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      ((hh 1 s).continuousAt (x := x)).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
      (((rate_cont c r s).comp H.cont).continuousAt (x := x)).eventually
        (lt_mem_nhds (sub_lt_self _ hε))] with t h0 h1 h2 h3 h4
    exact ⟨by simpa [mem_ball, Real.dist_eq] using (mem_ball.mp h0).le,
      by simpa [Real.dist_eq] using (mem_ball.mp h1).le, h2.le, h3.le, h4.le⟩
  refine ⟨V, hV, ?_⟩
  intro u v hu huv hv hsub
  have hd := H.local_bound (ha.trans hu) huv (hv.trans hb) c (g x) r s (by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h0, h1, h2, h3, _⟩ := hsub ht
    exact ⟨h0, h1, h2, h3⟩)
  have hint := setIntegral_mono_on (integrableOn_const (C := rate c r s (g x) - ε)
    (H.finiteOn u v)) (H.integrable c r s u v) (isCompact_Icc.image H.cont).measurableSet
    (by rintro _ ⟨t, ht, rfl⟩; exact (hsub ht).2.2.2.2)
  rw [setIntegral_const, smul_eq_mul] at hint
  unfold P allowance
  linarith only [hint, hd]

private theorem Trace.total (H : Trace g) (he : g 1 = g 0) (c : Plane) (r s : ℝ)
    (X : Span g 0 1 0) (Y : Span g 0 1 1)
    (xl : g X.lo 0 - c 0 = -r) (xu : g X.hi 0 - c 0 = r)
    (yl : g Y.lo 1 - c 1 = -s) (yu : g Y.hi 1 - c 1 = s) :
    sweeps c (g '' Icc 0 1) + π * (r ^ 2 + s ^ 2) ≤
      ∫ p in g '' Icc 0 1, rate c r s p ∂μH[1] := by
  have hr : 0 ≤ r := by have := X.nonneg; unfold Span.width at this; linarith
  have hs : 0 ≤ s := by have := Y.nonneg; unfold Span.width at this; linarith
  suffices h : ∀ ε : ℝ, 0 < ε → π * (r ^ 2 + s ^ 2) ≤ allowance g c r s ε 0 1 by
    have ht : Continuous (fun ε ↦ allowance g c r s ε 0 1) := by unfold allowance; fun_prop
    have hh := ge_of_tendsto (ht.continuousWithinAt (s := Ioi 0) (x := 0))
      (eventually_mem_nhdsWithin.mono h)
    unfold allowance at hh
    linarith only [hh]
  intro ε hε
  obtain ⟨F, hF, eF⟩ := (H.caps c r s hε).excursion (by rw [he]) _ _ X.left X.right
  obtain ⟨G, hG, eG⟩ := hF.swap.excursion (by rw [he]) _ _ Y.left Y.right
  have h := hG.swap.bound le_rfl zero_le_one le_rfl
  rw [eF, eG, xl, xu, yl, yu, cap_range hr, cap_range hs] at h
  rwa [mul_add]

/-! ### Bounded open regions and their shadows -/

variable {U : Set Plane}

private theorem stays_in (ho : IsOpen U) {V : Set Plane} (hc : IsPreconnected V)
    (hd : Disjoint (frontier U) V) {x : Plane} (hx : x ∈ U) (hv : x ∈ V) : V ⊆ U := by
  have := Subtype.preconnectedSpace hc
  have he := (isClopen_preimage_val ho hd).eq_univ ⟨⟨x, hv⟩, hx⟩
  intro p hp
  change (⟨p, hp⟩ : V) ∈ (Subtype.val : V → Plane) ⁻¹' U
  rw [he]
  exact mem_univ _

/-- Every ray starting inside the region meets the frontier. -/
private theorem ray (hb : Bornology.IsBounded U) {x v : Plane} (hx : x ∈ U)
    (hv : v ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ x + t • v ∈ frontier U := by
  by_cases hfx : x ∈ frontier U
  · exact ⟨0, le_rfl, by simpa using hfx⟩
  have hxi : x ∈ interior U := by
    by_contra hni
    exact hfx ⟨subset_closure hx, hni⟩
  suffices key : ∀ {V : Set Plane}, IsOpen V → Bornology.IsBounded V → x ∈ V →
      ∃ t : ℝ, 0 ≤ t ∧ x + t • v ∈ frontier V by
    obtain ⟨t, ht, hf⟩ := key isOpen_interior (hb.subset interior_subset) hxi
    exact ⟨t, ht, frontier_interior_subset hf⟩
  intro U ho hb hx
  by_contra! hn
  let f (t : ℝ) := x + t • v
  have hc : IsPreconnected (f '' Ici 0) := isPreconnected_Ici.image f (by unfold f; fun_prop)
  have hd : Disjoint (frontier U) (f '' Ici 0) := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨t, ht, rfl⟩
    exact hn t ht hp
  have sub := stays_in ho hc hd hx ⟨0, le_rfl, by simp [f]⟩
  obtain ⟨R, hR⟩ := hb.subset_ball x
  have hpos := norm_pos_iff.mpr hv
  have hRpos : 0 < R := by simpa using mem_ball.mp (hR hx)
  have hnon := (div_pos hRpos hpos).le
  have h := mem_ball.mp (hR (sub (mem_image_of_mem f hnon)))
  simp [f, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos,
    div_mul_cancel₀ _ hpos.ne'] at h

private theorem covered (hb : Bornology.IsBounded U) {i j : Fin 2}
    (hij : i ≠ j) (c : ℝ) : U ⊆ shadow i j c (frontier U) := by
  intro x hx
  let d : ℝ := if c ≤ x i then 1 else -1
  let v : Plane := WithLp.toLp 2 fun k ↦ if k = i then d else 0
  have vi : v i = d := by simp [v]
  have vj : v j = 0 := by simp [v, hij.symm]
  have hv : v ≠ 0 := by
    intro he
    rw [he] at vi
    have : d ≠ 0 := by unfold d; split <;> norm_num
    exact this vi.symm
  obtain ⟨t, ht, hfront⟩ := ray hb hx hv
  refine ⟨_, hfront, mem_uIcc.mpr ?_, ?_⟩
  · change c ≤ x i ∧ x i ≤ x i + t * v i ∨ x i + t * v i ≤ x i ∧ x i ≤ c
    rw [vi]
    unfold d
    split
    · exact Or.inl ⟨‹_›, by linarith⟩
    · exact Or.inr ⟨by linarith, le_of_not_ge ‹_›⟩
  · change x j = x j + t * v j
    rw [vj, mul_zero, add_zero]

private theorem region_disk (ho : IsOpen U) (hb : Bornology.IsBounded U) (hne : U.Nonempty)
    {c : Plane} {r : ℝ} (hR : 0 < r) (hf : frontier U ⊆ sphere c r) : U = ball c r := by
  have hsub : U ⊆ ball c r := by
    intro x hx
    by_contra h
    have hle : r ≤ dist x c := le_of_not_gt h
    have hv : x - c ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hR.trans_le hle))
    obtain ⟨t, ht, hp⟩ := ray hb hx hv
    have hne : x + t • (x - c) ≠ x := by
      intro he
      rw [he] at hp
      exact hp.2 (ho.interior_eq.symm ▸ hx)
    have ht' : 0 < t := lt_of_le_of_ne ht (by rintro rfl; simp at hne)
    have he := mem_sphere.mp (hf hp)
    rw [dist_eq_norm, show x + t • (x - c) - c = (1 + t) • (x - c) by
      rw [add_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), ← dist_eq_norm] at he
    nlinarith
  obtain ⟨x, hx⟩ := hne
  exact Subset.antisymm hsub (stays_in ho (convex_ball c r).isPreconnected
    (disjoint_left.mpr fun p hp hpb ↦ (mem_ball.mp hpb).ne (mem_sphere.mp (hf hp))) hx (hsub hx))

/-! ### Equality in the pointwise estimate -/

private theorem height_sq {r x : ℝ} (hx : |x| ≤ r) : height r x ^ 2 + |x| ^ 2 = r ^ 2 := by
  have hs : x ^ 2 ≤ r ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  rw [height, sq_sqrt (sub_nonneg.mpr hs), sq_abs, sub_add_cancel]

private theorem rate_le {r s : ℝ} {p c : Plane} (hx : |p 0 - c 0| ≤ r) (hy : |p 1 - c 1| ≤ s) :
    rate c r s p ≤ r + s := by
  have hr := (abs_nonneg _).trans hx
  have hs := (abs_nonneg _).trans hy
  have hR := height_sq hx
  have hS := height_sq hy
  rw [rate, sqrt_le_iff]
  exact ⟨add_nonneg hr hs, by
    linarith only [hR, hS, dot_le (mul_nonneg hr hs) hR (by rw [add_comm]; exact hS :
      |p 1 - c 1| ^ 2 + height s (p 1 - c 1) ^ 2 = s ^ 2)]⟩

private theorem rate_eq {r : ℝ} {p c : Plane} (hx : |p 0 - c 0| ≤ r) (hy : |p 1 - c 1| ≤ r)
    (he : rate c r r p = r + r) : p ∈ sphere c r := by
  have hR := height_sq hx
  have hS := height_sq hy
  have hs := congrArg (fun t : ℝ ↦ t ^ 2) he
  simp only [rate, sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hs
  have hz : (height r (p 0 - c 0) - |p 1 - c 1|) ^ 2 = 0 := by
    linarith only [hs, hR, hS, sq_nonneg (height r (p 1 - c 1) - |p 0 - c 0|),
      sq_nonneg (height r (p 0 - c 0) - |p 1 - c 1|)]
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hz), sq_abs, sq_abs, add_comm] at hR
  have h := congrArg Real.sqrt ((dist_sq p c).trans hR)
  rwa [sqrt_sq dist_nonneg, sqrt_sq ((abs_nonneg _).trans hx), ← mem_sphere] at h

private theorem Trace.nontrivial (H : Trace g) (p : Plane) : ∃ q ∈ range g, p ≠ q := by
  by_contra! hn
  have h := H.simple (show (0 : ℝ) ∈ Ico 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Ico 0 1 by norm_num)
    ((hn _ (mem_range_self 0)).symm.trans (hn _ (mem_range_self _)))
  norm_num at h

/-- Every relative neighbourhood on a nonconstant connected curve has positive length. -/
private theorem Trace.everywhere (H : Trace g) {F : Plane → ℝ} (hc : Continuous F)
    (hae : F =ᵐ[μH[1].restrict (range g)] 0) {p : Plane} (hp : p ∈ range g) : F p = 0 := by
  by_contra h
  obtain ⟨q, hq, hpq⟩ := H.nontrivial p
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually_ne h)
  let d := min δ (dist p q)
  have hpos : 0 < d := lt_min hδ (dist_pos.mpr hpq)
  have hmeas := (isPreconnected_range H.cont).le_hausdorffMeasure_of_le_edist hp hq
    (r := ENNReal.ofReal d) (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hn : (μH[1].restrict (range g)) (ball p δ) = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    exact measure_mono_null hd hae
  rw [Measure.restrict_apply measurableSet_ball, inter_comm] at hn
  have hsub : eball p (ENNReal.ofReal d) ⊆ ball p δ := by
    intro x hx
    rw [mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hpos] at hx
    exact mem_ball.mpr (hx.trans_le (min_le_left _ _))
  exact (ENNReal.ofReal_pos.mpr hpos).not_ge (hmeas.trans (by
    rw [measure_mono_null (inter_subset_inter_right _ hsub) hn]))

private theorem optimise {A L r s I : ℝ} (h₁ : 2 * A + π * (r ^ 2 + s ^ 2) ≤ I)
    (h₂ : I ≤ L * (r + s)) :
    4 * π * A ≤ L ^ 2 ∧ (4 * π * A = L ^ 2 → r = s ∧ I = L * (r + s)) := by
  have h := mul_le_mul_of_nonneg_left (h₁.trans h₂) pi_pos.le
  have hr := sq_nonneg (2 * π * r - L)
  have hs := sq_nonneg (2 * π * s - L)
  refine ⟨by linarith only [h, hr, hs], ?_⟩
  intro he
  have hR : (2 * π * r - L) ^ 2 = 0 := by linarith only [he, h, hr, hs]
  have hS : (2 * π * s - L) ^ 2 = 0 := by linarith only [he, h, hr, hs]
  have hrs : 2 * π * r = 2 * π * s := by
    linarith only [sq_eq_zero_iff.mp hR, sq_eq_zero_iff.mp hS]
  refine ⟨mul_left_cancel₀ (by positivity : 2 * π ≠ 0) hrs, le_antisymm h₂ ?_⟩
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [he, hr, hs, mul_le_mul_of_nonneg_left h₁ pi_pos.le]

private theorem Trace.estimate (H : Trace g) (hc : Function.Periodic g 1) (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hf : frontier U = range g) :
    4 * π * volume.real U ≤ μH[1].real (range g) ^ 2 ∧
      (4 * π * volume.real U = μH[1].real (range g) ^ 2 →
        ∃ c : Plane, ∃ r : ℝ, 0 < r ∧ range g = sphere c r) := by
  have he : g 1 = g 0 := by simpa using hc 0
  have him : g '' Icc 0 1 = range g := by simpa using hc.image_Icc one_pos 0
  have hfin : μH[1] (range g) ≠ ∞ := him ▸ H.finiteOn 0 1
  have hne : U.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, frontier_empty] at hf
    exact (range_nonempty g).ne_empty hf.symm
  have hm : MeasurableSet (range g) := him ▸ (isCompact_Icc.image H.cont).measurableSet
  obtain ⟨X⟩ := H.span zero_le_one 0
  obtain ⟨Y⟩ := H.span zero_le_one 1
  let c : Plane := WithLp.toLp 2 ![(g X.lo 0 + g X.hi 0) / 2, (g Y.lo 1 + g Y.hi 1) / 2]
  let r := X.width / 2
  let s := Y.width / 2
  have hr : 0 ≤ r := div_nonneg X.nonneg (by norm_num)
  have hs : 0 ≤ s := div_nonneg Y.nonneg (by norm_num)
  have xl : g X.lo 0 - c 0 = -r := by simp [c, r, Span.width]; ring
  have xu : g X.hi 0 - c 0 = r := by simp [c, r, Span.width]; ring
  have yl : g Y.lo 1 - c 1 = -s := by simp [c, s, Span.width]; ring
  have yu : g Y.hi 1 - c 1 = s := by simp [c, s, Span.width]; ring
  have hx (p) (hp : p ∈ range g) : |p 0 - c 0| ≤ r := by
    have hd := X.bounds p (him.symm ▸ hp)
    exact abs_le.mpr ⟨by linarith only [xl, hd.1], by linarith only [xu, hd.2]⟩
  have hy (p) (hp : p ∈ range g) : |p 1 - c 1| ≤ s := by
    have hd := Y.bounds p (him.symm ▸ hp)
    exact abs_le.mpr ⟨by linarith only [yl, hd.1], by linarith only [yu, hd.2]⟩
  have hcov : 2 * volume.real U ≤ sweeps c (range g) := by
    rw [two_mul, sweeps, ← hf]
    apply add_le_add
    · refine measureReal_mono (covered hb (show (0 : Fin 2) ≠ 1 by decide) _) ?_
      rw [hf]
      exact (shadow_le (by decide : (0 : Fin 2) ≠ 1) hr (sub_nonneg.mp Y.nonneg) hx
        (fun p hp ↦ Y.bounds p (him.symm ▸ hp))).1
    · refine measureReal_mono (covered hb (show (1 : Fin 2) ≠ 0 by decide) _) ?_
      rw [hf]
      exact (shadow_le (by decide : (1 : Fin 2) ≠ 0) hs (sub_nonneg.mp X.nonneg) hy
        (fun p hp ↦ X.bounds p (him.symm ▸ hp))).1
  have htot := H.total he c r s X Y xl xu yl yu
  have hi := H.integrable c r s 0 1
  rw [him] at htot hi
  have hupper (p) (hp : p ∈ range g) := rate_le (hx p hp) (hy p hp)
  have hconst := integrableOn_const (C := r + s) hfin
  have hi' := setIntegral_mono_on hi hconst hm hupper
  rw [setIntegral_const, smul_eq_mul] at hi'
  obtain ⟨hle, heq⟩ := optimise ((add_le_add_left hcov _).trans htot) hi'
  refine ⟨hle, ?_⟩
  intro heL
  obtain ⟨hrs, hiEq⟩ := heq heL
  have hnn : 0 ≤ᵐ[μH[1].restrict (range g)] fun p ↦ r + s - rate c r s p :=
    (ae_restrict_mem hm).mono fun p hp ↦ sub_nonneg.mpr (hupper p hp)
  have hae : (fun p ↦ r + s - rate c r s p) =ᵐ[μH[1].restrict (range g)] 0 := by
    apply (setIntegral_eq_zero_iff_of_nonneg_ae hnn (hconst.sub hi)).mp
    rw [integral_sub hconst hi, setIntegral_const, smul_eq_mul, hiEq, sub_self]
  have hsub : range g ⊆ sphere c r := by
    intro p hp
    have hp' : r + s - rate c r s p = 0 :=
      H.everywhere (continuous_const.sub (rate_cont c r s)) hae hp
    have he' := (sub_eq_zero.mp hp').symm
    rw [← hrs] at he'
    exact rate_eq (hx p hp) ((hy p hp).trans_eq hrs.symm) he'
  have hr' : 0 < r := by
    refine hr.lt_of_ne ?_
    intro hz
    rw [← hz, sphere_zero] at hsub
    obtain ⟨q, hq, hne'⟩ := H.nontrivial c
    exact hne' (mem_singleton_iff.mp (hsub hq)).symm
  refine ⟨c, r, hr', ?_⟩
  have hU := region_disk ho hb hne hr' (hf.symm ▸ hsub)
  rw [← hf, hU, frontier_ball _ hr'.ne']

end
end Isoperimetry

open Isoperimetry

@[expose] public section

/-- **Isoperimetric inequality.** Let $g$ be a continuous, $1$-periodic map from
$\mathbb{R}$ to the Euclidean plane $\mathbb{R}^2$ that is injective on $[0, 1)$, so that its
image $C = g(\mathbb{R})$ is a simple closed curve, and suppose $C$ has finite
one-dimensional Hausdorff measure. Let $U \subseteq \mathbb{R}^2$ be a bounded open
set whose boundary is $C$. Let $L$ be the one-dimensional Hausdorff measure of $C$ (its
length) and $A$ the Lebesgue measure of $U$ (its area). Then $4 \pi A \le L^2$, and
$4 \pi A = L^2$ if and only if $C$ is a circle, that is, $C = \{x : \lVert x - c \rVert = r\}$
for some point $c \in \mathbb{R}^2$ and some real $r > 0$.

The usual setting, with a Lipschitz parametrisation and a connected region $U$, is a special
case: neither assumption is needed. $U$ is nonempty because its boundary $C$ is.

Source: https://en.wikipedia.org/wiki/Isoperimetric_inequality (isoperimetric-s1). -/
theorem isoperimetric_inequality
    {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    {L A : ℝ}
    (hg_cont : Continuous g)
    (hg_closed : Function.Periodic g 1)
    (hg_rect : MeasureTheory.Measure.hausdorffMeasure 1 (Set.range g) ≠ ⊤)
    (hg_simple : Set.InjOn g (Set.Ico (0 : ℝ) 1))
    (hL : L = (MeasureTheory.Measure.hausdorffMeasure 1 (Set.range g)).toReal)
    (hA : A = (MeasureTheory.volume U).toReal)
    (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U)
    (hU_front : frontier U = Set.range g) :
    4 * Real.pi * A ≤ L ^ 2 ∧
      (4 * Real.pi * A = L ^ 2 ↔
        ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, 0 < r ∧
          Set.range g = Metric.sphere c r) := by
  have H : Trace g := ⟨hg_cont, hg_simple, fun a b ↦
    ne_top_of_le_ne_top hg_rect (MeasureTheory.measure_mono (Set.image_subset_range g _))⟩
  have hne : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, frontier_empty] at hU_front
    exact (Set.range_nonempty g).ne_empty hU_front.symm
  obtain ⟨hle, heq⟩ := H.estimate hg_closed hU_open hU_bdd hU_front
  rw [hA, hL]
  refine ⟨hle, heq, ?_⟩
  rintro ⟨c, r, hr, he⟩
  have hU := region_disk hU_open hU_bdd hne hr (hU_front.trans he).subset
  rw [hU, he, MeasureTheory.hausdorffMeasure_sphere_of_finrank_eq_two
    (V := EuclideanSpace ℝ (Fin 2)) (by simp), ENNReal.toReal_ofReal (by positivity),
    ← MeasureTheory.Measure.real, disk_area c hr.le]
  ring

end
end MetaMathlibExt
