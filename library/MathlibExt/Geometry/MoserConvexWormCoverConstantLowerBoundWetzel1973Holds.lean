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

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea

/-!
# Wetzel's lower bound for convex worm covers

`MoserConvexWormCoverConstant.lowerBoundWetzel1973_holds` follows by combining the
straight arc with an eight-edge polygonal arc of width at least 0.4388.
-/

@[expose] public section

open MeasureTheory Set

namespace MoserConvexWormCoverConstant

/-- **Wetzel's 1973 lower bound for the convex worm cover constant (claim).** This proposition
asserts that $0.2194 \le \mu$, where $\mu$ is the convex worm cover constant: the infimum of the
areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$ such that every continuous curve
$\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$ can be moved into $\Omega$ by a rotation
followed by a translation.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def lowerBoundWetzel1973 : Prop := (2194 : ℝ) / 10000 ≤ convexWormCoverConstant

section Helpers

-- A walk records a time budget, its last point and points visited along the way.
private def Walk (b : ℝ) (z : ℂ) (S : Set ℂ) : Prop :=
  ∃ (d : ℝ) (f : ℝ → ℂ), 0 ≤ d ∧ d ≤ b ∧ LipschitzWith 1 f ∧ f d = z ∧
    ENNReal.ofReal d ≤ eVariationOn f (Icc 0 d) ∧ S ⊆ f '' Icc 0 d

private lemma start (z : ℂ) : Walk 0 z {z} := by
  refine ⟨0, fun _ => z, le_rfl, le_rfl, LipschitzWith.mk_one (by simp), rfl, by simp, ?_⟩
  exact singleton_subset_iff.mpr ⟨0, by simp, rfl⟩

private lemma appendSegment {d : ℝ} {f : ℝ → ℂ} (hd : 0 ≤ d) (hf : LipschitzWith 1 f)
    (hv : ENNReal.ofReal d ≤ eVariationOn f (Icc 0 d)) (u : ℂ) (hu : ‖u‖ = 1)
    (l : ℝ) (hl : 0 ≤ l) :
    ∃ g : ℝ → ℂ, LipschitzWith 1 g ∧ g (d + l) = f d + l • u ∧
      ENNReal.ofReal (d + l) ≤ eVariationOn g (Icc 0 (d + l)) ∧
      f '' Icc 0 d ⊆ g '' Icc 0 (d + l) := by
  let g := fun t : ℝ => if t ≤ d then f t else f d + (t - d) • u
  have left (t : ℝ) (ht : t ≤ d) : g t = f t := ite_eq_left ht
  have right (t : ℝ) (ht : d ≤ t) : g t = f d + (t - d) • u := by
    rcases ht.eq_or_lt with rfl | h
    · simp [g]
    exact ite_eq_right h.not_ge
  have hdist (x y : ℝ) (hx : d ≤ x) (hy : d ≤ y) : dist (g x) (g y) = dist x y := by
    rw [right x hx, right y hy, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu,
      mul_one, sub_sub_sub_cancel_right, dist_eq_norm]
  have hdl : d ≤ d + l := by linarith
  refine ⟨g, LipschitzWith.mk_one ?_, by rw [right _ hdl, add_sub_cancel_left], ?_, ?_⟩
  · intro x y
    wlog h : x ≤ y generalizing x y
    · simpa only [dist_comm] using this y x (le_of_not_ge h)
    by_cases hy : y ≤ d
    · rw [left x (h.trans hy), left y hy]
      simpa using hf.dist_le_mul x y
    have dy := le_of_not_ge hy
    rcases le_total d x with hx | hx
    · exact (hdist x y hx dy).le
    refine (dist_triangle _ (g d) _).trans ?_
    rw [hdist d y le_rfl dy, left x hx, left d le_rfl]
    have hxd : dist (f x) (f d) ≤ dist x d := by simpa using hf.dist_le_mul x d
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hxd
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h₁ : ENNReal.ofReal d ≤ eVariationOn g (Icc 0 d) := by
      rw [eVariationOn.eq_of_eqOn (show EqOn g f (Icc 0 d) from fun t ht => left t ht.2)]
      exact hv
    have h₂ := eVariationOn.edist_le g (s := Icc d (d + l)) (x := d) (y := d + l)
      (by simp [hdl]) (by simp [hdl])
    rw [edist_dist, hdist _ _ le_rfl hdl, Real.dist_eq, abs_of_nonpos (by linarith),
      show -(d - (d + l)) = l by ring] at h₂
    have he := eVariationOn.Icc_add_Icc (s := (univ : Set ℝ)) g hd hdl (mem_univ _)
    simp only [univ_inter] at he
    rw [ENNReal.ofReal_add hd hl, ← he]
    exact add_le_add h₁ h₂
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1, hx.2.trans hdl⟩, left x hx.2⟩

private lemma step {b : ℝ} {z : ℂ} {S : Set ℂ} (h : Walk b z S) (w : ℂ) (l : ℝ)
    (hl : 0 < l) (hs : 0 < (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 ∧
      (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 ≤ l ^ 2) :
    Walk (b + l) w (insert w S) := by
  obtain ⟨d, f, hd, hb, hf, hz, hv, hS⟩ := h
  have he : ‖w - z‖ ^ 2 = (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hp : 0 < ‖w - z‖ := by nlinarith [hs.1, norm_nonneg (w - z)]
  have hu : ‖‖w - z‖⁻¹ • (w - z)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨g, hg, hend, hlen, hsub⟩ := appendSegment hd hf hv _ hu _ hp.le
  rw [hz, smul_inv_smul₀ hp.ne', add_sub_cancel] at hend
  refine ⟨_, g, by positivity, add_le_add hb (by nlinarith [hs.2]), hg, hend, hlen,
    insert_subset ?_ (hS.trans hsub)⟩
  exact ⟨_, ⟨by positivity, le_rfl⟩, hend⟩

private lemma finish {b : ℝ} {z : ℂ} {S : Set ℂ} (h : Walk b z S) (hb : b ≤ 1) :
    ∃ a : UnitArc, S ⊆ range a.path := by
  obtain ⟨d, f, hd, hdb, hf, _, hv, hS⟩ := h
  obtain ⟨g, hg, _, hlen, hsub⟩ := appendSegment hd hf hv 1 norm_one (1 - d) (by linarith)
  rw [add_sub_cancel] at hlen hsub
  let p : C(ArcParameter, ℂ) := ⟨fun t => g t, hg.continuous.comp continuous_subtype_val⟩
  have hp : eVariationOn p univ = 1 := by
    apply le_antisymm
    · change eVariationOn (g ∘ (Subtype.val : ArcParameter → ℝ)) univ ≤ 1
      simpa [parameter_variation] using hg.lipschitzOnWith.comp_eVariationOn_le
        (g := (Subtype.val : ArcParameter → ℝ)) (s := univ) (Set.mapsTo_univ _ _)
    · have he := eVariationOn.comp_eq_of_monotoneOn g (t := univ)
        (Subtype.val : ArcParameter → ℝ) (fun _ _ _ _ h => h)
      change 1 ≤ eVariationOn (g ∘ (Subtype.val : ArcParameter → ℝ)) univ
      rw [he, image_univ, Subtype.range_val]
      simpa using hlen
  refine ⟨⟨p, hp⟩, fun x hx => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hsub (hS hx)
  exact ⟨⟨t, ht⟩, rfl⟩

-- Coordinates are given in ten-millionths. The two sides are mirror images.
private noncomputable def pt (x y : ℝ) : ℂ := ⟨x / 10000000, y / 10000000⟩

private noncomputable def vertices : Set ℂ :=
  {pt 2290562 0, pt 1845840 1482934, pt 1666203 1911264, pt 1442357 2318239,
    pt 0 4388050, pt (-1442357) 2318239, pt (-1666203) 1911264, pt (-1845840) 1482934,
    pt (-2290562) 0}

private lemma polygon : ∃ a : UnitArc, vertices ⊆ range a.path := by
  have h₀ := start (pt (-2290562) 0)
  have h₁ := step h₀ (pt (-1845840) 1482934) (1548184 / 10000000)
    (by norm_num) (by norm_num [pt])
  have h₂ := step h₁ (pt (-1666203) 1911264) (464474 / 10000000)
    (by norm_num) (by norm_num [pt])
  have h₃ := step h₂ (pt (-1442357) 2318239) (464474 / 10000000)
    (by norm_num) (by norm_num [pt])
  have h₄ := step h₃ (pt 0 4388050) (2522799 / 10000000)
    (by norm_num) (by norm_num [pt])
  have h₅ := step h₄ (pt 1442357 2318239) (2522799 / 10000000)
    (by norm_num) (by norm_num [pt])
  have h₆ := step h₅ (pt 1666203 1911264) (464474 / 10000000)
    (by norm_num) (by norm_num [pt])
  have h₇ := step h₆ (pt 1845840 1482934) (464474 / 10000000)
    (by norm_num) (by norm_num [pt])
  have h₈ := step h₇ (pt 2290562 0) (1548184 / 10000000)
    (by norm_num) (by norm_num [pt])
  exact finish h₈ (by norm_num)

-- The rational parametrization of the quarter circle turns each projection
-- estimate into a concave quadratic on an interval.
private lemma quarter {x y K : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 + y ^ 2 = 1)
    (h₀ : 4581124 * x + 0 * y ≤ K)
    (h₁ : 4136402 * x + 1482934 * y ≤ K)
    (h₂ : 3956765 * x + 1911264 * y ≤ K)
    (h₃ : 3732919 * x + 2318239 * y ≤ K)
    (h₄ : 2290562 * x + 4388050 * y ≤ K) : 4388000 ≤ K := by
  let t := y / (1 + x)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    rw [show t = _ from rfl, div_le_iff₀ (by positivity : 0 < 1 + x)]
    nlinarith
  have he : (1 + x) * t = y := mul_div_cancel₀ _ (by positivity)
  have hf : y * t = 1 - x := by
    apply mul_left_cancel₀ (by positivity : 1 + x ≠ 0)
    rw [mul_left_comm, he]
    nlinarith
  have ex : x * (1 + t ^ 2) = 1 - t ^ 2 := by nlinarith [congrArg (· * t) he]
  have ey : y * (1 + t ^ 2) = 2 * t := by nlinarith [congrArg (· * t) hf]
  have bound (a b : ℝ) (hab : a * x + b * y ≤ K)
      (hp : 4388000 * (1 + t ^ 2) ≤ a * (1 - t ^ 2) + b * (2 * t)) :
      4388000 ≤ K := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + t ^ 2)
    rw [← ex, ← ey, ← mul_assoc, ← mul_assoc, ← add_mul] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hab (by positivity))
  rcases le_total t (146719 / 1000000) with h₁' | h₁'
  · apply bound _ _ h₀
    linarith only [ht, h₁', mul_nonneg ht (sub_nonneg.mpr h₁')]
  rcases le_total t (201206 / 1000000) with h₂' | h₂'
  · apply bound _ _ h₁
    linarith only [h₁', h₂', mul_nonneg (sub_nonneg.mpr h₁') (sub_nonneg.mpr h₂')]
  rcases le_total t (256866 / 1000000) with h₃' | h₃'
  · apply bound _ _ h₂
    linarith only [h₂', h₃', mul_nonneg (sub_nonneg.mpr h₂') (sub_nonneg.mpr h₃')]
  rcases le_total t (314060 / 1000000) with h₄' | h₄'
  · apply bound _ _ h₃
    linarith only [h₃', h₄', mul_nonneg (sub_nonneg.mpr h₃') (sub_nonneg.mpr h₄')]
  apply bound _ _ h₄
  linarith only [h₄', ht', mul_nonneg (sub_nonneg.mpr h₄') (sub_nonneg.mpr ht')]

private lemma width {x y K : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (hk : ∀ z ∈ vertices, ∀ w ∈ vertices,
      x * (z.re - w.re) + y * (z.im - w.im) ≤ K) : 4388 / 10000 ≤ K := by
  have hp (a b : ℝ) (ha : pt a b ∈ vertices) (hb : pt (-a) b ∈ vertices) :
      (a + 2290562) * |x| + b * |y| ≤ 10000000 * K := by
    have hl : pt (-2290562) 0 ∈ vertices := by simp [vertices]
    have hr : pt 2290562 0 ∈ vertices := by simp [vertices]
    have h₁ := hk _ ha _ hl
    have h₂ := hk _ hb _ hr
    have h₃ := hk _ hl _ ha
    have h₄ := hk _ hr _ hb
    simp only [pt] at h₁ h₂ h₃ h₄
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] <;> linarith
  have hq := quarter (abs_nonneg x) (abs_nonneg y) (by simpa only [sq_abs] using h)
    (K := 10000000 * K)
  have hw := hq
    (by linarith only [hp 2290562 0 (by simp [vertices]) (by simp [vertices])])
    (by linarith only [hp 1845840 1482934 (by simp [vertices]) (by simp [vertices])])
    (by linarith only [hp 1666203 1911264 (by simp [vertices]) (by simp [vertices])])
    (by linarith only [hp 1442357 2318239 (by simp [vertices]) (by simp [vertices])])
    (by linarith only [hp 0 4388050 (by simp [vertices]) (by simp [vertices])])
  linarith

private lemma triangle {C : Set ℂ} (hc : Convex ℝ C) (hf : volume C ≠ ⊤)
    (h₀ : 0 ∈ C) (h₁ : 1 ∈ C) {z : ℂ} (hz : z ∈ C) :
    |z.im| / 2 ≤ (volume C).toReal := by
  let e := Complex.orthonormalBasisOneI.repr
  let S := e.symm ⁻¹' C
  have he : volume S = volume C :=
    e.symm.measurePreserving.measure_preimage (hc.nullMeasurableSet volume)
  have hcv : Convex ℝ S := hc.linear_preimage e.symm.toLinearEquiv.toLinearMap
  have coord (w : ℂ) : (e w).ofLp = ![w.re, w.im] :=
    Complex.orthonormalBasisOneI_repr_apply w
  have hT : convexHull ℝ ({0, e 1, e z} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
    apply convexHull_min _ hcv
    rintro y (rfl | rfl | rfl) <;> simp [S, h₀, h₁, hz]
  have ha := ENNReal.toReal_mono hf ((measure_mono hT).trans_eq he)
  rw [toReal_volume_convexHull_triangle] at ha
  simpa [coord] using ha

-- Split along the unit segment. On each side the area pays for half the
-- corresponding signed height, even when the point lies on the other side.
private lemma height {C : Set ℂ} (hc : Convex ℝ C) (hcl : IsClosed C)
    (hf : volume C ≠ ⊤) (h₀ : 0 ∈ C) (h₁ : 1 ∈ C) {z w : ℂ} (hz : z ∈ C) (hw : w ∈ C) :
    z.im - w.im ≤ 2 * (volume C).toReal := by
  let A := C ∩ {p : ℂ | 0 ≤ p.im}
  let B := C ∩ {p : ℂ | p.im ≤ 0}
  have ha : volume A ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have hb : volume B ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have hu : A ∪ B = C := by
    ext p
    simp only [A, B, mem_union, mem_inter_iff, mem_ofPred_eq, ← and_or_left,
      le_total, and_true]
  have hi : volume (A ∩ B) = 0 := by
    have hrect : MeasurableSet ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) :=
      MeasurableSet.univ.prod (measurableSet_singleton 0)
    refine measure_mono_null (t := Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ ({0} : Set ℝ)))
      (fun p hp => ⟨mem_univ _, le_antisymm hp.2.2 hp.1.2⟩) ?_
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hrect.nullMeasurableSet]
    change ((volume : Measure ℝ).prod volume) _ = 0
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  have hm : MeasurableSet B :=
    (hcl.inter (isClosed_le Complex.continuous_im continuous_const)).measurableSet
  have hs := measure_union_add_inter (μ := volume) A hm
  rw [hu, hi, add_zero] at hs
  have htop : z.im / 2 ≤ (volume A).toReal := by
    rcases le_total 0 z.im with h | h
    · have cv : Convex ℝ A := hc.inter (convex_halfSpace_ge Complex.imLm.isLinear 0)
      simpa only [abs_of_nonneg h] using triangle cv ha ⟨h₀, by simp⟩ ⟨h₁, by simp⟩
        (show z ∈ A from ⟨hz, h⟩)
    exact (by linarith : z.im / 2 ≤ 0).trans ENNReal.toReal_nonneg
  have hbot : -w.im / 2 ≤ (volume B).toReal := by
    rcases le_total w.im 0 with h | h
    · have cv : Convex ℝ B := hc.inter (convex_halfSpace_le Complex.imLm.isLinear 0)
      simpa only [abs_of_nonpos h] using triangle cv hb ⟨h₀, by simp⟩ ⟨h₁, by simp⟩
        (show w ∈ B from ⟨hw, h⟩)
    exact (by linarith : -w.im / 2 ≤ 0).trans ENNReal.toReal_nonneg
  rw [hs, ENNReal.toReal_add ha hb]
  linarith

private lemma area {Ω : Set ℂ} (hΩ : IsConvexUniversalCover Ω) (hf : volume Ω ≠ ⊤) :
    2194 / 10000 ≤ (volume Ω).toReal := by
  obtain ⟨θ, v, hs⟩ := hΩ.2.2 straightUnitArc
  let u := Complex.exp (θ * Complex.I)
  have hu : ‖u‖ = 1 := by simp [u]
  have hn : u ≠ 0 := Complex.exp_ne_zero _
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => u * z
      invFun := fun z => z / u
      left_inv := fun z => mul_div_cancel_left₀ z hn
      right_inv := fun z => mul_div_cancel₀ z hn
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun _ _ => by simp [mul_left_comm]
      norm_map' := fun z => by simp [hu] }
  let D := (fun x : ℂ => v + x) ⁻¹' closure Ω
  let C := e ⁻¹' D
  have hd : IsClosed D := isClosed_closure.preimage (continuous_const.add continuous_id)
  have hcl : IsClosed C := hd.preimage e.continuous
  have he : volume C = volume Ω := by
    rw [show C = _ from rfl, e.measurePreserving.measure_preimage
      hd.measurableSet.nullMeasurableSet, show D = _ from rfl, measure_preimage_add]
    exact measure_congr (closure_ae_eq_of_null_frontier (hΩ.2.1.addHaar_frontier volume))
  have hc : Convex ℝ C := by
    have cd : Convex ℝ D := by
      intro x hx y hy a b ha hb hab
      change v + (a • x + b • y) ∈ closure Ω
      convert hΩ.2.1.closure (show v + x ∈ closure Ω from hx)
        (show v + y ∈ closure Ω from hy) ha hb hab using 1
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    exact cd.linear_preimage e.toLinearEquiv.toLinearMap
  have h₀ : 0 ∈ C := by
    change v + u * 0 ∈ closure Ω
    simpa [straightUnitArc, straightPath, move] using subset_closure (hs 0)
  have h₁ : 1 ∈ C := by
    change v + u * 1 ∈ closure Ω
    simpa [u, straightUnitArc, straightPath, move, add_comm] using subset_closure (hs 1)
  obtain ⟨arc, harc⟩ := polygon
  obtain ⟨φ, p, hp⟩ := hΩ.2.2 arc
  let r := Complex.exp (φ * Complex.I) / u
  let q := (p - v) / u
  have hr : r.im ^ 2 + r.re ^ 2 = 1 := by
    have h : ‖r‖ = 1 := by simp [r, hu]
    have hh := Complex.sq_norm r
    rw [h, Complex.normSq_apply] at hh
    nlinarith
  have hin (z : ℂ) (hz : z ∈ vertices) : r * z + q ∈ C := by
    obtain ⟨t, rfl⟩ := harc hz
    change v + u * (r * arc.path t + q) ∈ closure Ω
    convert subset_closure (hp t) using 1
    unfold move r q
    field_simp
    ring
  have hw : 4388 / 10000 ≤ 2 * (volume C).toReal := by
    apply width hr
    intro z hz w hw
    have hh := height hc hcl (he.trans_ne hf) h₀ h₁ (hin z hz) (hin w hw)
    simp only [Complex.add_im, Complex.mul_im] at hh
    linarith
  rw [he] at hw
  linarith

end Helpers

/-- **Wetzel's 1973 lower bound for the convex worm cover constant.** Let $\mu$ be the convex
worm cover constant, the infimum of the areas of the nonempty convex sets
$\Omega \subseteq \mathbb{C}$ such that every continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of
length exactly $1$ can be moved into $\Omega$ by a rotation followed by a translation. Then
$0.2194 \le \mu$.

Source: Optimization Problems, constant 13a, closed claim `lowerBoundWetzel1973`. -/
public theorem lowerBoundWetzel1973_holds : lowerBoundWetzel1973 := by
  obtain ⟨Ω, hΩ, he⟩ := minimalConvexCoverExists_holds
  have h := area hΩ (he.trans_ne ENNReal.ofReal_ne_top)
  rw [he, ENNReal.toReal_ofReal convexWormCoverConstant_nonneg] at h
  exact h

end MoserConvexWormCoverConstant
