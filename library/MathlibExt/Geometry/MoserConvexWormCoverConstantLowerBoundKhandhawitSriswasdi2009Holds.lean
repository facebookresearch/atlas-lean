/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
public import MathlibExt.Geometry.MoserWormCover.HalfDisk
public import MathlibExt.Geometry.MoserWormCover.HalfSemidisk
public import MathlibExt.Geometry.MoserWormCover.MinimalConvexCover
public import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour
public import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundWetzel1973Holds

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea

/-!
# Khandhawit–Sriswasdi's lower bound for Moser's worm problem

A straight arc and two polygonal arcs force a convex universal cover to contain a unit
segment, a square of side one third, and an equilateral triangle of side one half.
Triangle areas bound projections of the square and equilateral triangle perpendicular to the
unit segment. The square and four triangles on its sides give a second area estimate.
Rational bounds for these projections yield the lower bound 0.227498.

Source: Tirasan Khandhawit and Sira Sriswasdi, *An Improved Lower Bound for Moser's Worm
Problem*, arXiv:math/0701391v2, §2, Theorems 1–2.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MoserConvexWormCoverConstant

/-- **Khandhawit–Sriswasdi 2009 lower bound for the convex worm cover constant (claim).** This
proposition asserts that $0.227498 \le \mu$, where $\mu$ is the convex worm cover constant: the
infimum of the areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$ such that every
continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$ can be moved into $\Omega$
by a rotation followed by a translation.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def lowerBoundKhandhawitSriswasdi2009 : Prop :=
  (227498 : ℝ) / 1000000 ≤ convexWormCoverConstant

private noncomputable def polygon (a b : ℝ) (u v w : ℂ) (t : ℝ) : ℂ :=
  min t a • u + min (max 0 (t - a)) b • v + max 0 (t - a - b) • w

private lemma polygon_time {a b t : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (_ht : 0 ≤ t) :
    min t a + min (max 0 (t - a)) b + max 0 (t - a - b) = t := by
  rcases le_total t a with h | h
  · rw [min_eq_left h, max_eq_left (by linarith), min_eq_left hb, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    rcases le_total (t - a) b with h' | h'
    · rw [min_eq_left h', max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h', max_eq_right (by linarith)]
      ring

private lemma polygon_dist_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hxy : x ≤ y) {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    dist (polygon a b u v w x) (polygon a b u v w y) ≤ y - x := by
  have h₁ := min_le_min hxy (le_refl a)
  have h₂ := min_le_min (max_le_max (le_refl (0 : ℝ)) (sub_le_sub_right hxy a)) (le_refl b)
  have h₃ := max_le_max (le_refl (0 : ℝ)) (sub_le_sub_right (sub_le_sub_right hxy a) b)
  rw [dist_comm, dist_eq_norm, polygon, polygon, add_sub_add_comm, add_sub_add_comm,
    ← sub_smul, ← sub_smul, ← sub_smul]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr h₃), hu, hv, hw, mul_one]
  linarith [polygon_time ha hb hx, polygon_time ha hb (hx.trans hxy)]

private noncomputable def polygonPath (a b : ℝ) (u v w : ℂ) : C(ArcParameter, ℂ) :=
  ⟨fun t => polygon a b u v w t.1, by unfold polygon; fun_prop⟩

private lemma polygon_length {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    eVariationOn (polygonPath a b u v w) univ = 1 := by
  let f := polygonPath a b u v w
  let x : ArcParameter := ⟨a, ha, by linarith⟩
  let y : ArcParameter := ⟨a + b, by positivity, hab⟩
  have h0 : 0 ≤ x := ha
  have hxy : x ≤ y := by change a ≤ a + b; linarith
  have h1 : y ≤ 1 := hab
  apply le_antisymm
  · have hf : LipschitzOnWith 1 (polygon a b u v w) (Ici 0) := by
      apply LipschitzOnWith.mk_one
      intro i hi j hj
      rcases le_total i j with hij | hji
      · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hij), neg_sub] using
          polygon_dist_le ha hb hi hij hu hv hw
      · rw [dist_comm (polygon a b u v w i), dist_comm i]
        simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hji), neg_sub] using
          polygon_dist_le ha hb hj hji hu hv hw
    change eVariationOn (polygon a b u v w ∘ Subtype.val) univ ≤ 1
    simpa [parameter_variation] using hf.comp_eVariationOn_le
      (g := (Subtype.val : ArcParameter → ℝ)) (s := univ) (fun t _ => t.2.1)
  · have hstart : f 0 = 0 := by
      change polygon a b u v w 0 = 0
      simp [polygon, min_eq_left ha, max_eq_left (show -a ≤ 0 by linarith),
        min_eq_left hb, max_eq_left (show -a - b ≤ 0 by linarith)]
    have hfirst : f x = a • u := by
      change polygon a b u v w a = a • u
      simp [polygon, min_eq_left hb, max_eq_left (show -b ≤ 0 by linarith)]
    have hsecond : f y = a • u + b • v := by
      change polygon a b u v w (a + b) = a • u + b • v
      simp [polygon, min_eq_right (show a ≤ a + b by linarith), max_eq_right hb]
    have hend : f 1 = a • u + b • v + (1 - a - b) • w := by
      change polygon a b u v w 1 = _
      simp [polygon, min_eq_right (show a ≤ 1 by linarith),
        max_eq_right (show 0 ≤ 1 - a by linarith),
        min_eq_right (show b ≤ 1 - a by linarith),
        max_eq_right (show 0 ≤ 1 - a - b by linarith)]
    have chord (i j : ArcParameter) (hij : i ≤ j) :=
      eVariationOn.edist_le f (s := univ ∩ Icc i j) (x := j) (y := i)
        (by simp [hij]) (by simp [hij])
    have hsum := add_le_add (add_le_add (chord 0 x h0) (chord x y hxy)) (chord y 1 h1)
    rw [eVariationOn.Icc_add_Icc f h0 hxy (mem_univ _),
      eVariationOn.Icc_add_Icc f (h0.trans hxy) h1 (mem_univ _)] at hsum
    have hle := hsum.trans (eVariationOn.mono f (subset_univ _))
    rw [hstart, hfirst, hsecond, hend, edist_dist, edist_dist, edist_dist,
      dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero, add_sub_cancel_left, add_sub_cancel_left,
      norm_smul, norm_smul, norm_smul, hu, hv, hw, mul_one, mul_one, mul_one,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Real.norm_of_nonneg (by linarith),
      ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by positivity) (by linarith)] at hle
    have htime : a + b + (1 - a - b) = 1 := by ring
    simpa [htime, f] using hle

private lemma chord_disk {x l r a b y : ℝ} (hlx : l ≤ x) (hxr : x ≤ r) (hlr : l < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (hl : l ^ 2 + a ^ 2 ≤ 1) (hr : r ^ 2 + b ^ 2 ≤ 1) (hxy : x ^ 2 + y ^ 2 = 1) :
    ((r - x) * a + (x - l) * b) / (r - l) ≤ y := by
  let t := (x - l) / (r - l)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := (div_le_one (by linarith : 0 < r - l)).mpr (by linarith)
  have hx : x = (1 - t) * l + t * r := by
    dsimp [t]
    field_simp
    ring
  have he : ((r - x) * a + (x - l) * b) / (r - l) = (1 - t) * a + t * b := by
    dsimp [t]
    field_simp
    ring
  rw [he]
  have hsq : ((1 - t) * a + t * b) ^ 2 ≤ y ^ 2 := by
    have htprod : 0 ≤ t * (1 - t) := mul_nonneg ht (sub_nonneg.mpr ht')
    have hgap := mul_nonneg htprod (show 0 ≤ (l - r) ^ 2 + (a - b) ^ 2 by positivity)
    rw [hx] at hxy
    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hr ht]
  exact (sq_le_sq₀ (by positivity) hy).mp hsq

private lemma round_angle_bound {c s a b : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c)
    (hcs : c ^ 2 + s ^ 2 = 1) (hsum : c + s ≤ 1.364988) (ha : 1 / 2 ≤ a)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hlim : a ≤ 0.909992)
    (hlim' : a + Real.sqrt 3 * b ≤ 2 * 0.909992) :
    6 * (227498 / 1000000 : ℝ) ≤ c + (a * c + b * s) / 2 := by
  have hc : 0 ≤ c := hs.trans hsc
  have hsmax : s ≤ 0.49755634 := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ 1.364988 - s - 0.49755634 by linarith)
    have hsq := (sq_le_sq₀ hc (by linarith : 0 ≤ 1.364988 - s)).mpr
      (show c ≤ 1.364988 - s by linarith)
    nlinarith
  have hr3 : (1.7320508075 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hq : a + 1.7320508075 * b ≤ 2 * 0.909992 :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hr3 hb) a).trans hlim'
  have hamin : (0.81407248 : ℝ) ≤ a := by
    by_contra! h
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 1.7320508075 * b)
      (by linarith : 0 ≤ 2 * 0.909992 - a)).mpr
      (show 1.7320508075 * b ≤ 2 * 0.909992 - a by linarith)
    have hprod := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h.le)
    nlinarith
  have hcline := chord_disk hs hsmax (by norm_num) (a := 1) (b := 0.86743166) (by norm_num)
    (by norm_num) hc (by norm_num) (by norm_num) (by linarith [hcs])
  have hbline := chord_disk hamin hlim (by norm_num) (a := 0.58076328) (b := 0.41462580)
    (by norm_num) (by norm_num) hb (by norm_num) (by norm_num) hab
  have endpoint (A B : ℝ) (hA : 0 ≤ A)
      (hleft : 6 * (227498 / 1000000 : ℝ) ≤ 1 + A / 2)
      (hright : 6 * (227498 / 1000000 : ℝ) ≤ 0.86743166 + (A * 0.86743166 + B * 0.49755634) / 2) :
      6 * (227498 / 1000000 : ℝ) ≤ c + (A * c + B * s) / 2 := by
    have hline := mul_le_mul_of_nonneg_left hcline (show 0 ≤ 1 + A / 2 by positivity)
    have hl := mul_le_mul_of_nonneg_right hleft (show 0 ≤ 0.49755634 - s by linarith)
    have hr := mul_le_mul_of_nonneg_right hright hs
    nlinarith
  have hleft := endpoint 0.81407248 0.58076328 (by norm_num) (by norm_num) (by norm_num)
  have hright := endpoint 0.909992 0.41462580 (by norm_num) (by norm_num) (by norm_num)
  have hl := mul_le_mul_of_nonneg_right hleft (show 0 ≤ 0.909992 - a by linarith)
  have hr := mul_le_mul_of_nonneg_right hright (show 0 ≤ a - 0.81407248 by linarith)
  have hline := mul_le_mul_of_nonneg_right hbline hs
  nlinarith

private noncomputable def triangle (a b c : ℂ) : Set ℂ := convexHull ℝ {a, b, c}

private lemma triangle_subset {K : Set ℂ} (hK : Convex ℝ K) {a b c : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : triangle a b c ⊆ K :=
  convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption) hK

private lemma triangle_compact (a b c : ℂ) : IsCompact (triangle a b c) :=
  (by simp : ({a, b, c} : Set ℂ).Finite).isCompact_convexHull ℝ

private lemma area_interior_triangle (a b c : ℂ) :
    (volume : Measure ℂ).real (interior (triangle a b c)) = volume.real (triangle a b c) := by
  apply congrArg ENNReal.toReal
  apply measure_eq_measure_of_null_sdiff interior_subset
  rw [← (triangle_compact a b c).isClosed.frontier_eq]
  exact (convex_convexHull ℝ _).addHaar_frontier volume

private noncomputable def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private noncomputable def crossLinear (u : ℂ) : ℂ →ₗ[ℝ] ℝ :=
  u.re • Complex.imLm - u.im • Complex.reLm

private lemma crossLinear_apply (u v : ℂ) : crossLinear u v = cross u v := rfl

private lemma triangle_area (a b c : ℂ) :
    (volume : Measure ℂ).real (triangle a b c) = |cross (b - a) (c - a)| / 2 := by
  let e := Complex.orthonormalBasisOneI.repr
  have hmap : e '' triangle a b c = convexHull ℝ {e a, e b, e c} := by
    change e.toLinearEquiv.toLinearMap '' convexHull ℝ {a, b, c} = _
    rw [LinearMap.image_convexHull]
    simp
  have hf : ({e a, e b, e c} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
  have hm := e.measurePreserving.measure_preimage
    (hf.isCompact_convexHull ℝ).isClosed.measurableSet.nullMeasurableSet
  rw [← hmap, e.injective.preimage_image] at hm
  change (volume (triangle a b c)).toReal = _
  rw [hm, hmap, toReal_volume_convexHull_triangle, ← map_sub, ← map_sub]
  simp [e, cross, Complex.orthonormalBasisOneI_repr_apply]

private lemma linear_le_on_triangle {f : ℂ →ₗ[ℝ] ℝ} {k : ℝ} {a b c : ℂ}
    (ha : f a ≤ k) (hb : f b ≤ k) (hc : f c ≤ k) {z : ℂ} (hz : z ∈ triangle a b c) :
    f z ≤ k :=
  triangle_subset ((convex_Iic k).linear_preimage f) ha hb hc hz

private lemma strict_of_interior {K : Set ℂ} {f : ℂ →ₗ[ℝ] ℝ} {k : ℝ} {z w : ℂ}
    (h : ∀ x ∈ K, f x ≤ k) (hw : f w < k) (hz : z ∈ interior K) : f z < k := by
  by_contra! hn
  have he := le_antisymm (h z (interior_subset hz)) hn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let t := ε / (‖z - w‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hnear : z + t • (z - w) ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hp := h _ (hball hnear)
  simp only [map_add, map_smul, map_sub, smul_eq_mul, he] at hp
  linarith [mul_pos ht (sub_pos.mpr hw)]

private lemma area_cross_le {K : Set ℂ} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤)
    {e f p q : ℂ} (he : e ∈ K) (hf : f ∈ K) (hp : p ∈ K) (hq : q ∈ K) :
    |cross (f - e) (q - p)| / 2 ≤ (volume : Measure ℂ).real K := by
  let L := crossLinear (f - e)
  have heq : L f = L e := by
    rw [← sub_eq_zero, ← map_sub, crossLinear_apply, cross]
    ring
  have hsub (z w : ℂ) : cross (f - e) (z - w) = L z - L w := by
    rw [← map_sub, crossLinear_apply]
  have hone (z : ℂ) (hz : z ∈ K) : |L z - L e| / 2 ≤ volume.real K := by
    rw [← hsub, ← triangle_area]
    exact measureReal_mono (triangle_subset hK he hf hz) hfin
  have hboth (z w : ℂ) (hz : z ∈ K) (hw : w ∈ K) (hz' : L z < L e) (hw' : L e < L w) :
      |L z - L e| / 2 + |L w - L e| / 2 ≤ volume.real K := by
    let U := interior (triangle e f z)
    let V := interior (triangle e f w)
    have hU : U ⊆ K := interior_subset.trans (triangle_subset hK he hf hz)
    have hV : V ⊆ K := interior_subset.trans (triangle_subset hK he hf hw)
    have hdis : Disjoint U V := by
      rw [Set.disjoint_left]
      intro x hx hy
      have hlo := strict_of_interior
        (fun _ hx => linear_le_on_triangle le_rfl heq.le hz'.le hx) hz' hx
      have hhi := linear_le_on_triangle (f := -L) le_rfl
        (by simp [heq]) (by simpa using hw'.le) (interior_subset hy)
      exact (not_le_of_gt hlo) (by simpa using hhi)
    have hle := measureReal_mono (union_subset hU hV) hfin
    rw [measureReal_union hdis isOpen_interior.measurableSet
      (measure_ne_top_of_subset hU hfin) (measure_ne_top_of_subset hV hfin),
      area_interior_triangle, area_interior_triangle, triangle_area, triangle_area,
      hsub, hsub] at hle
    exact hle
  rw [hsub]
  rcases le_total (L p) (L q) with hpq | hqp
  · rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
    by_cases hpe : L e ≤ L p
    · linarith [hone q hq, le_abs_self (L q - L e)]
    by_cases hqe : L q ≤ L e
    · linarith [hone p hp, neg_le_abs (L p - L e)]
    linarith [hboth p q hp hq (lt_of_not_ge hpe) (lt_of_not_ge hqe),
      abs_of_neg (sub_neg.mpr (lt_of_not_ge hpe)),
      abs_of_pos (sub_pos.mpr (lt_of_not_ge hqe))]
  · rw [abs_of_nonpos (sub_nonpos.mpr hqp)]
    by_cases hqe : L e ≤ L q
    · linarith [hone p hp, le_abs_self (L p - L e)]
    by_cases hpe : L p ≤ L e
    · linarith [hone q hq, neg_le_abs (L q - L e)]
    linarith [hboth q p hq hp (lt_of_not_ge hqe) (lt_of_not_ge hpe),
      abs_of_neg (sub_neg.mpr (lt_of_not_ge hqe)),
      abs_of_pos (sub_pos.mpr (lt_of_not_ge hpe))]

private noncomputable def square (r : ℝ) : Set ℂ := {z | z.re ∈ Icc (-r) r ∧ z.im ∈ Icc (-r) r}

private noncomputable def corner (r : ℝ) : Fin 4 → ℂ :=
  ![⟨r, -r⟩, ⟨r, r⟩, ⟨-r, r⟩, ⟨-r, -r⟩]

private noncomputable def face : Fin 4 → ℂ →ₗ[ℝ] ℝ :=
  ![Complex.reLm, Complex.imLm, -Complex.reLm, -Complex.imLm]

private lemma square_subset {K : Set ℂ} (hK : Convex ℝ K) {r : ℝ} (hr : 0 < r)
    (hx : ∀ i, corner r i ∈ K) : square r ⊆ K := by
  intro z hz
  obtain ⟨⟨hxl, hxr⟩, ⟨hyl, hyr⟩⟩ := hz
  let x := (z.re + r) / (2 * r)
  let y := (z.im + r) / (2 * r)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by positivity)
  have hy1 : y ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hx' : x * (2 * r) = z.re + r := div_mul_cancel₀ _ (by positivity)
  have hy' : y * (2 * r) = z.im + r := div_mul_cancel₀ _ (by positivity)
  have hlow := hK (hx 3) (hx 0) (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  have hhigh := hK (hx 2) (hx 1) (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  have hlo : (⟨z.re, -r⟩ : ℂ) ∈ K := by
    convert hlow using 1
    apply Complex.ext <;> simp [corner, Complex.add_re, Complex.add_im] <;> linarith [hx']
  have hhi : (⟨z.re, r⟩ : ℂ) ∈ K := by
    convert hhigh using 1
    apply Complex.ext <;> simp [corner, Complex.add_re, Complex.add_im] <;> linarith [hx']
  convert hK hlo hhi (sub_nonneg.mpr hy1) hy0 (sub_add_cancel 1 y) using 1
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im] <;> linarith [hy']

private lemma square_area {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℂ).real (square r) = 4 * r ^ 2 := by
  let S : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
  have hm : volume (square r) = volume S :=
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  change (volume (square r)).toReal = _
  rw [hm, Measure.volume_eq_prod]
  simp only [S, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ r - -r)]
  ring

private lemma face_corner_bound (r : ℝ) (hr : 0 < r) (i j : Fin 4) :
    face i (corner r j) ≤ r := by
  fin_cases i <;> fin_cases j <;>
    simp [face, corner, Complex.reLm, Complex.imLm] <;> linarith

private lemma face_corner_self (r : ℝ) (i : Fin 4) :
    face i (corner r i) = r ∧ face i (corner r (i + 1)) = r := by
  fin_cases i <;> norm_num [face, corner, Complex.reLm, Complex.imLm]

private lemma face_mid_bound (r : ℝ) (hr : 0 < r) {i j : Fin 4} (hij : i ≠ j) :
    face j ((1 / 2 : ℝ) • (corner r i + corner r (i + 1))) < r := by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [face, corner, Complex.reLm, Complex.imLm, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> linarith

private lemma square_face_le {r : ℝ} {z : ℂ} (hz : z ∈ square r) (i : Fin 4) :
    face i z ≤ r := by
  obtain ⟨⟨hxl, hxr⟩, ⟨hyl, hyr⟩⟩ := hz
  fin_cases i <;> simp [face, Complex.reLm, Complex.imLm] <;> linarith

private lemma square_face_triangle_area {r : ℝ} (hr : 0 < r) (i : Fin 4) (z : ℂ)
    (hz : r ≤ face i z) :
    (volume : Measure ℂ).real (triangle (corner r i) (corner r (i + 1)) z) =
      r * (face i z - r) := by
  rw [triangle_area, abs_of_nonpos]
  · fin_cases i <;> norm_num [face, corner, cross, Complex.reLm, Complex.imLm,
      Complex.sub_re, Complex.sub_im] <;> ring
  · fin_cases i <;> norm_num [face, corner, cross, Complex.reLm, Complex.imLm,
      Complex.sub_re, Complex.sub_im] at hz ⊢ <;>
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hz)]

-- Each face triangle lies where its normalized displacement is largest.
private lemma square_width_area {K : Set ℂ} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤)
    {r : ℝ} (hr : 0 < r) (hcorner : ∀ i, corner r i ∈ K) (p : Fin 4 → ℂ)
    (hp : ∀ i, p i ∈ K) (hmax : ∀ i z, z ∈ K → face i z ≤ face i (p i)) :
    r * ∑ i, face i (p i) ≤ (volume : Measure ℂ).real K := by
  classical
  let gap (i : Fin 4) := face i (p i) - r
  have hgap (i : Fin 4) : 0 ≤ gap i := by
    simpa [gap, (face_corner_self r i).1] using sub_nonneg.mpr (hmax i _ (hcorner i))
  let den (i : Fin 4) := if 0 < gap i then gap i else 1
  have hden (i : Fin 4) : 0 < den i := by dsimp [den]; split <;> positivity
  let score (i : Fin 4) (z : ℂ) := (face i z - r) / den i
  let B (i : Fin 4) := triangle (corner r i) (corner r (i + 1)) (p i)
  let A (i : Fin 4) := if 0 < gap i then interior (B i) else ∅
  have hscore_pt (i : Fin 4) (z : ℂ) (hz : z ∈ K) : score i z ≤ 1 := by
    apply (div_le_one (hden i)).mpr
    have h := hmax i z hz
    dsimp [den, gap] at *
    split <;> linarith
  have hscore (i j : Fin 4) (hi : 0 < gap i) {z : ℂ} (hz : z ∈ interior (B i))
      (hij : i ≠ j) : score j z < score i z := by
    let L := (den j)⁻¹ • face j - (den i)⁻¹ • face i
    let k := r / den j - r / den i
    have he (w : ℂ) : L w - k = score j w - score i w := by
      simp [L, k, score, div_eq_mul_inv]
      ring
    have hle {w : ℂ} (hw : w ∈ B i) : L w ≤ k := by
      apply linear_le_on_triangle (z := w) ?_ ?_ ?_ hw
      · rw [← sub_nonpos, he]
        apply sub_nonpos.mpr
        have := face_corner_bound r hr j i
        simp [score, (face_corner_self r i).1, div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr this) (hden j).le]
      · rw [← sub_nonpos, he]
        apply sub_nonpos.mpr
        have := face_corner_bound r hr j (i + 1)
        simp [score, (face_corner_self r i).2, div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr this) (hden j).le]
      · rw [← sub_nonpos, he]
        apply sub_nonpos.mpr
        have hp' : score i (p i) = 1 := by
          change gap i / den i = 1
          simp [den, hi, ne_of_gt hi]
        rw [hp']
        exact hscore_pt j _ (hp i)
    let w := (1 / 2 : ℝ) • (corner r i + corner r (i + 1))
    have hw : L w < k := by
      rw [← sub_neg, he]
      apply sub_neg.mpr
      have hh : face i w = r := by
        dsimp only [w]
        rw [map_smul, map_add, (face_corner_self r i).1, (face_corner_self r i).2, smul_eq_mul]
        ring
      simp only [score, hh, sub_self, zero_div]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (face_mid_bound r hr hij)) (hden j)
    have hs := strict_of_interior (fun _ hx => hle hx) hw hz
    rw [← sub_neg, he, sub_neg] at hs
    exact hs
  have hA (i : Fin 4) : A i ⊆ K := by
    dsimp [A]
    split
    · exact interior_subset.trans (triangle_subset hK (hcorner i) (hcorner (i + 1)) (hp i))
    · exact empty_subset K
  have ho (i : Fin 4) : IsOpen (A i) := by
    dsimp [A]
    split
    · exact isOpen_interior
    · exact isOpen_empty
  have ha (i : Fin 4) : volume.real (A i) = r * gap i := by
    by_cases hi : 0 < gap i
    · simp only [A, ite_eq_left hi, B, area_interior_triangle]
      exact square_face_triangle_area hr i _ (sub_nonneg.mp (hgap i))
    · simp [A, le_antisymm (le_of_not_gt hi) (hgap i)]
  have hdis : Set.PairwiseDisjoint (univ : Set (Fin 4)) A := by
    intro i _ j _ hij
    change Disjoint (A i) (A j)
    rw [Set.disjoint_left]
    intro z hx hy
    by_cases hi : 0 < gap i
    · by_cases hj : 0 < gap j
      · simp only [A, ite_eq_left hi] at hx
        simp only [A, ite_eq_left hj] at hy
        exact (hscore i j hi hx hij).not_ge (hscore j i hj hy hij.symm).le
      · simp [A, hj] at hy
    · simp [A, hi] at hx
  have hsdis : Disjoint (square r) (⋃ i, A i) := by
    rw [Set.disjoint_left]
    intro z hs hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    by_cases hpos : 0 < gap i
    · simp only [A, ite_eq_left hpos] at hi
      have hlo (x : ℂ) (hx : x ∈ B i) : (-face i) x ≤ -r := by
        apply linear_le_on_triangle _ _ _ hx
        · simp [(face_corner_self r i).1]
        · simp [(face_corner_self r i).2]
        · simpa using neg_le_neg (sub_nonneg.mp (hgap i))
      have hp' : (-face i) (p i) < -r := by
        simpa using neg_lt_neg (sub_pos.mp hpos)
      have hz' := strict_of_interior hlo hp' hi
      exact (not_lt_of_ge (neg_le_neg (square_face_le hs i))) hz'
    · simp [A, hpos] at hi
  have hUnion : (⋃ i, A i) ⊆ K := iUnion_subset hA
  have hVol := measureReal_mono (union_subset (square_subset hK hr hcorner) hUnion) hfin
  rw [measureReal_union hsdis (MeasurableSet.iUnion fun i => (ho i).measurableSet)
    (measure_ne_top_of_subset (square_subset hK hr hcorner) hfin)
    (measure_ne_top_of_subset hUnion hfin), square_area hr.le] at hVol
  have hun : (⋃ i ∈ (Finset.univ : Finset (Fin 4)), A i) = ⋃ i, A i := by simp
  rw [← hun, measureReal_biUnion_finset (by simpa using hdis)
    (fun i _ => (ho i).measurableSet) (fun i _ => measure_ne_top_of_subset (hA i) hfin)] at hVol
  simp only [ha, gap, Finset.mul_sum] at hVol ⊢
  norm_num [Fin.sum_univ_four] at hVol ⊢
  linarith

private noncomputable def turn (θ : ℝ) : ℂ := Circle.exp θ

private lemma turn_re (θ : ℝ) : (turn θ).re = Real.cos θ := by
  simp [turn, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma turn_im (θ : ℝ) : (turn θ).im = Real.sin θ := by
  simp [turn, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma turn_add (θ φ : ℝ) : turn (θ + φ) = turn θ * turn φ := by
  simp [turn, Circle.exp_add]

private lemma turn_norm (θ : ℝ) : ‖turn θ‖ = 1 := Circle.norm_coe _

private lemma turn_arg {z : ℂ} (hz : ‖z‖ = 1) : turn z.arg = z := by
  simpa [turn, Circle.coe_exp, hz] using Complex.norm_mul_exp_arg_mul_I z

private lemma turn_third_add :
    1 + turn (2 * (Real.pi / 3)) = turn (Real.pi / 3) := by
  have hh : 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
  apply Complex.ext
  · simp [turn_re, hh, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · simp [turn_im, hh, Real.sin_pi_sub]

private noncomputable def triangleVertex (u b : ℂ) : Fin 3 → ℂ :=
  ![b, b + u / 2, b + u * turn (Real.pi / 3) / 2]

private lemma arc_contains_square {K : Set ℂ} (hK : CoversEveryUnitArc K) :
    ∃ u : Circle, ∃ b : ℂ, ∀ i, rotation u (corner (1 / 6) i) + b ∈ K := by
  let f := polygonPath (1 / 3) (1 / 3) 1 Complex.I (-1)
  let c : ℂ := ⟨1 / 6, 1 / 6⟩
  let x : ArcParameter := ⟨1 / 3, by constructor <;> norm_num⟩
  let y : ArcParameter := ⟨2 / 3, by constructor <;> norm_num⟩
  have hlen : eVariationOn f univ = 1 :=
    polygon_length (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp) (by simp)
  obtain ⟨θ, b, h⟩ := hK ⟨f, hlen⟩
  have hv (i : Fin 4) : ∃ t : ArcParameter, f t = corner (1 / 6) i + c := by
    fin_cases i
    · refine ⟨x, ?_⟩
      apply Complex.ext <;>
        norm_num [polygonPath, f, polygon, x, corner, c, Complex.add_re, Complex.add_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul, min_def, max_def]
    · refine ⟨y, ?_⟩
      apply Complex.ext <;>
        norm_num [polygonPath, f, polygon, y, corner, c, Complex.add_re, Complex.add_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul, min_def, max_def]
    · refine ⟨1, ?_⟩
      apply Complex.ext <;>
        norm_num [polygonPath, f, polygon, corner, c, Complex.add_re, Complex.add_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul, min_def, max_def]
    · refine ⟨0, ?_⟩
      apply Complex.ext <;>
        norm_num [polygonPath, f, polygon, corner, c, Complex.add_re, Complex.add_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul, min_def, max_def]
  refine ⟨Circle.exp θ, turn θ * c + b, fun i => ?_⟩
  obtain ⟨t, ht⟩ := hv i
  have hs := h t
  change turn θ * f t + b ∈ K at hs
  rw [ht, mul_add, add_assoc] at hs
  exact hs

private lemma arc_contains_triangle {K : Set ℂ} (hK : CoversEveryUnitArc K) :
    ∃ u b : ℂ, ‖u‖ = 1 ∧ ∀ i, triangleVertex u b i ∈ K := by
  let f := polygonPath (1 / 2) (1 / 2) 1 (turn (2 * (Real.pi / 3))) 1
  let x : ArcParameter := ⟨1 / 2, by constructor <;> norm_num⟩
  have hlen : eVariationOn f univ = 1 :=
    polygon_length (by norm_num) (by norm_num) (by norm_num)
      (by simp) (turn_norm _) (by simp)
  obtain ⟨θ, b, h⟩ := hK ⟨f, hlen⟩
  have hzero : f 0 = 0 := by
    norm_num [polygonPath, f, polygon, min_def, max_def]
  have hmid : f x = 1 / 2 := by
    norm_num [polygonPath, f, polygon, x, min_def, max_def, Complex.real_smul]
  have hone : f 1 = turn (Real.pi / 3) / 2 := by
    have he : f 1 = (1 + turn (2 * (Real.pi / 3))) / 2 := by
      norm_num [polygonPath, f, polygon, min_def, max_def, Complex.real_smul]
      ring
    rw [he, turn_third_add]
  refine ⟨turn θ, b, turn_norm _, fun i => ?_⟩
  fin_cases i
  · have hh := h 0
    change turn θ * f 0 + b ∈ K at hh
    simpa [hzero, triangleVertex] using hh
  · have hh := h x
    change turn θ * f x + b ∈ K at hh
    simpa [hmid, triangleVertex, div_eq_mul_inv, add_comm] using hh
  · have hh := h 1
    change turn θ * f 1 + b ∈ K at hh
    simpa [hone, triangleVertex, mul_div_assoc, add_comm] using hh

private lemma triangle_edges {K : Set ℂ} {u b : ℂ}
    (h : ∀ i, triangleVertex u b i ∈ K) (k : ℤ) :
    ∃ p ∈ K, ∃ q ∈ K, q - p = u * turn (k * (Real.pi / 3)) / 2 := by
  let θ := Real.pi / 3
  have hk : (k : ℝ) * θ = ((k % 6 : ℤ) : ℝ) * θ + ((k / 6 : ℤ) : ℝ) * (2 * Real.pi) := by
    have he : ((k % 6 : ℤ) : ℝ) + 6 * ((k / 6 : ℤ) : ℝ) = k := by
      have hmod : k % 6 + 6 * (k / 6) = k := by omega
      exact_mod_cast hmod
    dsimp [θ]
    linear_combination Real.pi / 3 * he.symm
  have hper : turn (((k / 6 : ℤ) : ℝ) * (2 * Real.pi)) = 1 := by
    simp [turn]
  change ∃ p ∈ K, ∃ q ∈ K, q - p = u * turn (↑k * θ) / 2
  rw [hk, turn_add, hper, mul_one]
  have h0 : 0 ≤ k % 6 := Int.emod_nonneg _ (by decide)
  have h6 : k % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  have hminus (x : ℝ) : turn (x + Real.pi) = -turn x := by
    apply Complex.ext <;> simp [turn_re, turn_im, Real.cos_add_pi, Real.sin_add_pi]
  interval_cases k % 6
  · refine ⟨_, h 0, _, h 1, ?_⟩
    simp [triangleVertex, turn, θ]
  · refine ⟨_, h 0, _, h 2, ?_⟩
    simp [triangleVertex, θ]
  · refine ⟨_, h 1, _, h 2, ?_⟩
    have he := turn_third_add
    simp [triangleVertex, θ]
    linear_combination -u / 2 * he
  · refine ⟨_, h 1, _, h 0, ?_⟩
    have he : (3 : ℝ) * θ = 0 + Real.pi := by dsimp [θ]; ring
    norm_num [triangleVertex, he, hminus, turn, neg_div]
  · refine ⟨_, h 2, _, h 0, ?_⟩
    have he : (4 : ℝ) * θ = θ + Real.pi := by dsimp [θ]; ring
    norm_num [triangleVertex, he, hminus, θ, neg_div]
  · refine ⟨_, h 2, _, h 1, ?_⟩
    have he : (5 : ℝ) * θ = 2 * θ + Real.pi := by dsimp [θ]; ring
    have hh := turn_third_add
    norm_num [triangleVertex, he, hminus, θ, neg_div]
    linear_combination u / 2 * hh

private lemma edge_in_interval {K : Set ℂ} {u b d : ℂ}
    (h : ∀ i, triangleVertex u b i ∈ K) (hu : ‖u‖ = 1) (hd : ‖d‖ = 1) (l : ℝ) :
    ∃ t ∈ Icc l (l + Real.pi / 3), ∀ j : ℤ,
      ∃ p ∈ K, ∃ q ∈ K, q - p = d * turn (t + j * (Real.pi / 3)) / 2 := by
  let θ := Real.pi / 3
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let x := (u.arg - d.arg - l) / θ
  let k := ⌊x⌋
  have hk := Int.floor_le x
  have hk' := Int.lt_floor_add_one x
  let t := u.arg - d.arg - k * θ
  have he : x * θ = u.arg - d.arg - l := div_mul_cancel₀ _ hθ.ne'
  refine ⟨t, ⟨?_, ?_⟩, fun j => ?_⟩
  · dsimp [t]
    linarith [mul_le_mul_of_nonneg_right hk hθ.le]
  · change u.arg - d.arg - ↑k * θ ≤ l + θ
    have hfloor : x ≤ (k : ℝ) + 1 := hk'.le
    nlinarith only [he, mul_le_mul_of_nonneg_right hfloor hθ.le]
  obtain ⟨p, hp, q, hq, hpq⟩ := triangle_edges h (j - k)
  refine ⟨p, hp, q, hq, ?_⟩
  have hturn : d.arg + (t + (j : ℝ) * θ) = u.arg + ((j - k : ℤ) : ℝ) * θ := by
    push_cast
    dsimp [t]
    ring
  rw [hpq, ← turn_arg hu, ← turn_arg hd, ← turn_add, ← turn_add, hturn]

private lemma half_mul (d v : ℂ) : d * v / 2 = (1 / 2 : ℝ) • (d * v) := by
  simp [Complex.real_smul]
  ring

private lemma cross_half_mul {d : ℂ} (hd : ‖d‖ = 1) (v : ℂ) :
    cross d (d * v / 2) = v.im / 2 := by
  have h := Complex.sq_norm d
  rw [hd, Complex.normSq_apply] at h
  rw [half_mul]
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.mul_im]
  linear_combination -v.im / 2 * h

private lemma triangle_projection {K : Set ℂ} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤)
    {u b e f : ℂ} (hu : ‖u‖ = 1) (ht : ∀ i, triangleVertex u b i ∈ K)
    (he : e ∈ K) (hf : f ∈ K) (hd : ‖f - e‖ = 1)
    (hA : (volume : Measure ℂ).real K < 227498 / 1000000)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ a b : ℝ, 1 / 2 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧ a ≤ 0.909992 ∧
      a + Real.sqrt 3 * b ≤ 2 * 0.909992 ∧
      ∃ p ∈ K, ∃ q ∈ K, q - p = (f - e) * (⟨(σ : ℝ) * b, a⟩ : ℂ) / 2 := by
  let l := if σ = 1 then Real.pi / 6 else Real.pi / 2
  obtain ⟨t, ⟨htl, htr⟩, hside⟩ := edge_in_interval ht hu hd l
  let a := Real.sin t
  let b := |Real.cos t|
  have ha : 1 / 2 ≤ a := by
    change 1 / 2 ≤ Real.sin t
    rcases hσ with rfl | rfl
    · rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by dsimp [l] at htr; linarith) (by simpa [l] using htl)
    · rw [← Real.sin_pi_sub t, ← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by dsimp [l] at htl; linarith) (by norm_num [l] at htr; linarith)
  have hb : 0 ≤ b := abs_nonneg _
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    rw [sq_abs]
    exact Real.sin_sq_add_cos_sq t
  have hcos : Real.cos t = (σ : ℝ) * b := by
    rcases hσ with rfl | rfl
    · have hpos := Real.cos_nonneg_of_mem_Icc (x := t)
        ⟨by norm_num [l] at htl; linarith [Real.pi_pos], by dsimp [l] at htr; linarith⟩
      simp [b, abs_of_nonneg hpos]
    · have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le (x := t)
        (by norm_num [l] at htl; exact htl) (by norm_num [l] at htr; linarith [Real.pi_pos])
      simp [b, abs_of_nonpos hneg]
  have hsin : Real.sin (t + (σ : ℝ) * (Real.pi / 3)) = (a + Real.sqrt 3 * b) / 2 := by
    rw [Real.sin_add, hcos]
    rcases hσ with rfl | rfl
    · norm_num [a, Real.sin_pi_div_three, Real.cos_pi_div_three]
      ring
    · norm_num [a, Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_neg, Real.cos_neg]
      ring
  obtain ⟨p, hp, q, hq, hpq⟩ := hside 0
  have hpq' : q - p = (f - e) * turn t / 2 := by simpa using hpq
  obtain ⟨v, hv, w, hw, hvw⟩ := hside σ
  have haArea := area_cross_le hK hfin he hf hp hq
  have hbArea := area_cross_le hK hfin he hf hv hw
  rw [hpq', cross_half_mul hd, turn_im, ← show a = Real.sin t from rfl,
    abs_of_nonneg (by positivity : 0 ≤ a / 2)] at haArea
  rw [hvw, cross_half_mul hd, turn_im, hsin,
    abs_of_nonneg (by positivity : 0 ≤ (a + Real.sqrt 3 * b) / 2 / 2)] at hbArea
  refine ⟨a, b, ha, hb, hab, by linarith, by linarith, p, hp, q, hq, ?_⟩
  have hv' : turn t = ⟨(σ : ℝ) * b, a⟩ := by
    apply Complex.ext
    · exact (turn_re t).trans hcos
    · exact turn_im t
  rw [hpq', hv']

private lemma abs_add_or_sub (x y : ℝ) :
    |x + y| = |x| + |y| ∨ |x - y| = |x| + |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · left
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by linarith)]
  · right
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith)]
    ring
  · right
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by linarith)]
    ring
  · left
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (by linarith)]
    ring

private lemma aligned_sign (x y : ℝ) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      |a * x + (σ : ℝ) * b * y| = a * |x| + b * |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · refine ⟨1, Or.inl rfl, fun {a b} ha hb => ?_⟩
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by positivity)]
    norm_num
  · refine ⟨-1, Or.inr rfl, fun {a b} ha hb => ?_⟩
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by
      push_cast
      nlinarith [mul_nonneg ha hx, mul_nonpos_of_nonneg_of_nonpos hb hy])]
    push_cast
    ring
  · refine ⟨-1, Or.inr rfl, fun {a b} ha hb => ?_⟩
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by
      push_cast
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx, mul_nonneg hb hy])]
    push_cast
    ring
  · refine ⟨1, Or.inl rfl, fun {a b} ha hb => ?_⟩
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (by
      push_cast
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx, mul_nonpos_of_nonneg_of_nonpos hb hy])]
    push_cast
    ring

private lemma square_diagonal {K : Set ℂ} (hK : Convex ℝ K) (hfin : volume K ≠ ⊤)
    (hc : ∀ i, corner (1 / 6) i ∈ K) {e f : ℂ} (he : e ∈ K) (hf : f ∈ K) :
    (|(f - e).re| + |(f - e).im|) / 6 ≤ (volume : Measure ℂ).real K := by
  let d := f - e
  have h₁ := area_cross_le hK hfin he hf (hc 2) (hc 0)
  have h₂ := area_cross_le hK hfin he hf (hc 3) (hc 1)
  have hx : cross d (corner (1 / 6) 0 - corner (1 / 6) 2) = -(d.re + d.im) / 3 := by
    norm_num [cross, corner, Complex.sub_re, Complex.sub_im]
    ring
  have hy : cross d (corner (1 / 6) 1 - corner (1 / 6) 3) = (d.re - d.im) / 3 := by
    norm_num [cross, corner, Complex.sub_re, Complex.sub_im]
    ring
  change (|d.re| + |d.im|) / 6 ≤ _
  change |cross d (corner (1 / 6) 0 - corner (1 / 6) 2)| / 2 ≤ _ at h₁
  change |cross d (corner (1 / 6) 1 - corner (1 / 6) 3)| / 2 ≤ _ at h₂
  rw [hx, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h₁
  rw [hy, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h₂
  rcases abs_add_or_sub d.re d.im with h | h <;> linarith

private lemma configuration_area {K : Set ℂ} (hK : Convex ℝ K) (hcmp : IsCompact K)
    (hc : ∀ i, corner (1 / 6) i ∈ K) {e f u b : ℂ} (he : e ∈ K) (hf : f ∈ K)
    (hd : ‖f - e‖ = 1) (hu : ‖u‖ = 1) (ht : ∀ i, triangleVertex u b i ∈ K) :
    227498 / 1000000 ≤ (volume : Measure ℂ).real K := by
  classical
  by_contra! hA
  have hfin : volume K ≠ ⊤ := hcmp.measure_lt_top.ne
  have hcont (i : Fin 4) : Continuous (face i : ℂ → ℝ) := by
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact Complex.continuous_re.neg
    · exact Complex.continuous_im.neg
  choose p hp hmax using fun i : Fin 4 =>
    hcmp.exists_isMaxOn ⟨e, he⟩ (hcont i).continuousOn
  have hcap := square_width_area hK hfin (by norm_num) hc p hp (fun i _ hz => hmax i hz)
  let W := (p 0).re - (p 2).re
  let H := (p 1).im - (p 3).im
  have hWH : (W + H) / 6 ≤ (volume : Measure ℂ).real K := by
    norm_num [Fin.sum_univ_four, face, Complex.reLm, Complex.imLm] at hcap
    dsimp [W, H]
    linarith
  have hW {v w : ℂ} (hv : v ∈ K) (hw : w ∈ K) : |(w - v).re| ≤ W := by
    have upper (z : ℂ) (hz : z ∈ K) : z.re ≤ (p 0).re := hmax 0 hz
    have lower (z : ℂ) (hz : z ∈ K) : (p 2).re ≤ z.re := by
      simpa [face, Complex.reLm] using hmax 2 hz
    rw [Complex.sub_re, abs_le]
    dsimp [W]
    constructor <;> linarith [upper v hv, lower v hv, upper w hw, lower w hw]
  have hH {v w : ℂ} (hv : v ∈ K) (hw : w ∈ K) : |(w - v).im| ≤ H := by
    have upper (z : ℂ) (hz : z ∈ K) : z.im ≤ (p 1).im := hmax 1 hz
    have lower (z : ℂ) (hz : z ∈ K) : (p 3).im ≤ z.im := by
      simpa [face, Complex.imLm] using hmax 3 hz
    rw [Complex.sub_im, abs_le]
    dsimp [H]
    constructor <;> linarith [upper v hv, lower v hv, upper w hw, lower w hw]
  let d := f - e
  have hsq : |d.re| ^ 2 + |d.im| ^ 2 = 1 := by
    have h := Complex.sq_norm d
    rw [show ‖d‖ = 1 from hd, Complex.normSq_apply] at h
    rw [sq_abs, sq_abs]
    nlinarith
  have hdiag : |d.re| + |d.im| ≤ 1.364988 := by
    have h := square_diagonal hK hfin hc he hf
    linarith
  rcases le_total |d.im| |d.re| with hle | hle
  · obtain ⟨σ, hσ, hs⟩ := aligned_sign d.re d.im
    obtain ⟨a, b, ha, hb, hab, hal, hbl, v, hv, w, hw, heq⟩ :=
      triangle_projection hK hfin hu ht he hf hd hA σ hσ
    have hproj : (a * |d.re| + b * |d.im|) / 2 ≤ H := by
      have h := hH hv hw
      rw [heq, half_mul] at h
      change |((1 / 2 : ℝ) • (d * (⟨(σ : ℝ) * b, a⟩ : ℂ))).im| ≤ H at h
      simp only [Complex.smul_im, smul_eq_mul, Complex.mul_im, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
      rw [show d.re * a + d.im * ((σ : ℝ) * b) = a * d.re + (σ : ℝ) * b * d.im by ring,
        hs (by linarith) hb] at h
      linarith
    have hnum := round_angle_bound (abs_nonneg _) hle hsq hdiag ha hb hab hal hbl
    have hw := hW he hf
    linarith
  · obtain ⟨σ, hσ, hs⟩ := aligned_sign (-d.im) d.re
    obtain ⟨a, b, ha, hb, hab, hal, hbl, v, hv, w, hw, heq⟩ :=
      triangle_projection hK hfin hu ht he hf hd hA σ hσ
    have hproj : (a * |d.im| + b * |d.re|) / 2 ≤ W := by
      have h := hW hv hw
      rw [heq, half_mul] at h
      change |((1 / 2 : ℝ) • (d * (⟨(σ : ℝ) * b, a⟩ : ℂ))).re| ≤ W at h
      simp only [Complex.smul_re, smul_eq_mul, Complex.mul_re, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
      rw [show d.re * ((σ : ℝ) * b) - d.im * a = a * (-d.im) + (σ : ℝ) * b * d.re by ring,
        hs (by linarith) hb, abs_neg] at h
      linarith
    have hnum := round_angle_bound (abs_nonneg _) hle (by linarith [hsq])
      (by linarith [hdiag]) ha hb hab hal hbl
    have hh := hH he hf
    linarith

private lemma covers_preimage_move {Ω : Set ℂ} (hΩ : CoversEveryUnitArc Ω) (θ : ℝ) (b : ℂ) :
    CoversEveryUnitArc (move θ b ⁻¹' Ω) := by
  intro arc
  obtain ⟨φ, c, hc⟩ := hΩ arc
  have hr : turn θ * turn (φ - θ) = turn φ := by
    rw [← turn_add, show θ + (φ - θ) = φ by ring]
  have hi : turn θ * turn (-θ) = 1 := by
    rw [← turn_add, add_neg_cancel]
    simp [turn]
  refine ⟨φ - θ, turn (-θ) * (c - b), fun t => ?_⟩
  change turn θ * (turn (φ - θ) * arc.path t + turn (-θ) * (c - b)) + b ∈ Ω
  rw [mul_add, ← mul_assoc, hr, ← mul_assoc, hi, one_mul, add_assoc, sub_add_cancel]
  exact hc t

private lemma area_ge_of_universal {Ω : Set ℂ} (hΩ : IsConvexUniversalCover Ω) :
    ENNReal.ofReal (227498 / 1000000) ≤ volume Ω := by
  by_cases hfin : volume Ω = ⊤
  · simp [hfin]
  obtain ⟨u, b, hsq⟩ := arc_contains_square hΩ.2.2
  let θ := (u : ℂ).arg
  let R := rotation (Circle.exp θ)
  have hor : turn θ = u := turn_arg (Circle.norm_coe u)
  let A : ℂ →ᵃ[ℝ] ℂ := (AffineEquiv.constVAdd ℝ ℂ b).toAffineMap
  have hA (z : ℂ) : A z = b + z := rfl
  let S := A ⁻¹' Ω
  have hS : Convex ℝ S := Convex.affine_preimage A hΩ.2.1
  let D := move θ b ⁻¹' Ω
  have hD : D = R ⁻¹' S := by
    ext z
    change R z + b ∈ Ω ↔ A (R z) ∈ Ω
    rw [hA, add_comm]
  have hconv : Convex ℝ D := hD ▸ hS.linear_preimage R.toLinearEquiv.toLinearMap
  have hvol : volume D = volume Ω := by
    rw [hD, R.measurePreserving.measure_preimage (hS.nullMeasurableSet volume)]
    exact measure_preimage_add volume b Ω
  have hDsq (i : Fin 4) : corner (1 / 6) i ∈ D := by
    change turn θ * corner (1 / 6) i + b ∈ Ω
    rw [hor]
    exact hsq i
  have hcov : CoversEveryUnitArc D := covers_preimage_move hΩ.2.2 θ b
  obtain ⟨φ, c, hc⟩ := hcov straightUnitArc
  let e := move φ c 0
  let f := move φ c 1
  have he : e ∈ D := hc 0
  have hf : f ∈ D := hc 1
  have hd : ‖f - e‖ = 1 := by
    rw [← dist_eq_norm, (move_isometry φ c).dist_eq]
    simp
  obtain ⟨v, w, hv, ht⟩ := arc_contains_triangle hcov
  let P := ({e, f} : Set ℂ) ∪ range (corner (1 / 6)) ∪ range (triangleVertex v w)
  let K := convexHull ℝ P
  have hpairs : ({e, f} : Set ℂ).Finite := by simp
  have hP : P.Finite := (hpairs.union (finite_range _)).union (finite_range _)
  have hsub : P ⊆ D := by
    rintro z (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact he
    · exact hf
    · exact hDsq i
    · exact ht i
  have hKD : K ⊆ D := convexHull_min hsub hconv
  have hK : 227498 / 1000000 ≤ (volume : Measure ℂ).real K :=
    configuration_area (convex_convexHull ℝ P) (hP.isCompact_convexHull ℝ)
      (fun i => subset_convexHull ℝ P (Or.inl (Or.inr (mem_range_self i))))
      (subset_convexHull ℝ P (by simp [P])) (subset_convexHull ℝ P (by simp [P]))
      hd hv (fun i => subset_convexHull ℝ P (Or.inr (mem_range_self i)))
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (hK.trans
    (ENNReal.toReal_mono hfin ((measure_mono hKD).trans_eq hvol)))

/-- **Khandhawit–Sriswasdi 2009 lower bound for the convex worm cover constant.** Let $\mu$ be
the convex worm cover constant, the infimum of the areas of the nonempty convex sets
$\Omega \subseteq \mathbb{C}$ such that every continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of
length exactly $1$ can be moved into $\Omega$ by a rotation followed by a translation. Then
$0.227498 \le \mu$.

Source: Optimization Problems, constant 13a, closed claim
`lowerBoundKhandhawitSriswasdi2009`.
-/
public theorem lowerBoundKhandhawitSriswasdi2009_holds : lowerBoundKhandhawitSriswasdi2009
 := by
  rw [lowerBoundKhandhawitSriswasdi2009, convexWormCoverConstant,
    ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 227498 / 1000000)]
  apply ENNReal.toReal_mono convexCoverAreaInfimum_ne_top
  apply le_sInf
  rintro _ ⟨Ω, hΩ, rfl⟩
  exact area_ge_of_universal hΩ

end MoserConvexWormCoverConstant
