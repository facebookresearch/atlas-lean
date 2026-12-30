/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MovingSofa
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn00
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn01
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn02
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn03
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn04
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn05
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn06
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn07
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn08
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn09
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn10
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn11
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn12
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn13
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn14
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower.Turn15
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Connected.PathConnected

/-!
# Gibbs lower bound for the ambidextrous sofa

The supremum of the areas of ambidextrous sofas is at least $1.64495$, as witnessed by a
centrally symmetric polygon.

## References

* [P. Gibbs, *A Computational Study of Sofas and Cars* (Car implementation, Fig. 7)][gibbs2014sofas]
* [D. Romik, *Differential equations and exact solutions in the moving sofa problem*
  (Theorem 3 and §5, (47))][romik2016sofa]
-/

namespace MovingSofa.GibbsCertificate

open MeasureTheory Set MovingSofa
open scoped ENNReal

noncomputable section

-- Each vertical slice runs from minus the interpolated height to plus that height.
private def level (x a y b t : ℝ) : ℝ := a + (t - x) * ((b - a) / (y - x))

private def tile (x a y b : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc x y ∧ |z.im| ≤ level x a y b z.re}

private theorem level_mix {x a y b t : ℝ} (h : x < y) :
    level x a y b t = (1 - (t - x) / (y - x)) * a + (t - x) / (y - x) * b := by
  dsimp [level]
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

private theorem weights {x y t : ℝ} (h : x < y) (ht : t ∈ Icc x y) :
    (t - x) / (y - x) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).2 (by linarith [ht.2])⟩

private theorem level_nonneg {x a y b t : ℝ} (h : x < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Icc x y) : 0 ≤ level x a y b t := by
  rw [level_mix h]
  have hw := weights h ht
  positivity [hw.1, sub_nonneg.mpr hw.2]

private theorem tile_affine {x a y b A B C : ℝ} (h : x < y)
    (hl : |B| * a ≤ A * x + C) (hr : |B| * b ≤ A * y + C) {z : ℂ}
    (hz : z ∈ tile x a y b) : 0 ≤ A * z.re + B * z.im + C := by
  let w := (z.re - x) / (y - x)
  obtain ⟨hw₀, hw₁⟩ := weights h hz.1
  have he : z.re = (1 - w) * x + w * y := by
    dsimp [w]
    field_simp [ne_of_gt (sub_pos.mpr h)]
    ring
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 - w from sub_nonneg.mpr hw₁)
  have h₂ := mul_le_mul_of_nonneg_left hr (show 0 ≤ w from hw₀)
  have hlevel : level x a y b z.re = (1 - w) * a + w * b := level_mix h
  have h₃ := mul_le_mul_of_nonneg_left hz.2 (abs_nonneg B)
  rw [← abs_mul, hlevel] at h₃
  have habs := neg_le_abs (B * z.im)
  rw [he]
  linarith only [h₁, h₂, h₃, habs]

private theorem tile_regular {x a y b : ℝ} (h : x < y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsClosed (tile x a y b) ∧ IsConnected (tile x a y b) := by
  have hc : Continuous (level x a y b) := by unfold level; fun_prop
  refine ⟨(isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_le Complex.continuous_im.abs (hc.comp Complex.continuous_re)), ?_⟩
  let f (p : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm
    (p.1, max (-level x a y b p.1) (min (level x a y b p.1) p.2))
  have hf : Continuous f := by unfold f; fun_prop
  have he : f '' (Icc x y ×ˢ (univ : Set ℝ)) = tile x a y b := by
    ext z
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, -⟩, rfl⟩
      refine ⟨ht, abs_le.mpr ⟨le_max_left .., max_le ?_ (min_le_left ..)⟩⟩
      exact neg_le_self (level_nonneg h ha hb ht)
    · intro hz
      obtain ⟨hl, hu⟩ := abs_le.mp hz.2
      exact ⟨(z.re, z.im), ⟨hz.1, mem_univ _⟩, Complex.ext rfl (by
        change max _ (min _ _) = _
        rw [min_eq_right hu, max_eq_right hl])⟩
  rw [← he]
  exact ((isConnected_Icc h.le).prod isConnected_univ).image _ hf.continuousOn

private theorem tile_area {x a y b : ℝ} (h : x < y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal ((y - x) * (a + b)) ≤ volume (tile x a y b) := by
  let f := level x a y b
  have hf : Continuous f := by unfold f level; fun_prop
  let R := regionBetween (-f) f (Ioc x y)
  have hs : Complex.measurableEquivRealProd ⁻¹' R ⊆ tile x a y b := by
    rintro z ⟨ht, hl, hu⟩
    exact ⟨Ioc_subset_Icc_self ht, abs_le.mpr ⟨hl.le, hu.le⟩⟩
  apply le_trans _ (measure_mono hs)
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change _ ≤ (volume.prod volume) R
  rw [show R = regionBetween (-f) f (Ioc x y) from rfl,
    volume_regionBetween_eq_integral (hf.neg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      (fun t ht ↦ neg_le_self (level_nonneg h ha hb (Ioc_subset_Icc_self ht))),
    ← intervalIntegral.integral_of_le h.le]
  apply ENNReal.ofReal_le_ofReal
  let m := (b - a) / (y - x)
  have he (t : ℝ) : f t - (-f) t = 2 * m * t + 2 * (a - x * m) := by
    dsimp [f, level, m]
    ring
  change (y - x) * (a + b) ≤ ∫ t in x..y, f t - (-f) t
  simp_rw [he]
  have hc : Continuous (fun t : ℝ ↦ 2 * m * t) := by fun_prop
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const]
  dsimp [m]
  apply le_of_eq
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

end

private def Mesh.area : Mesh → ℤ
  | .leaf s => (s.y-s.x)*(s.a+s.b)
  | .node _ l r => l.area + r.area

open MovingSofa Set

private abbrev Pose := Circle × ℂ
private def place (p : Pose) (z : ℂ) := (p.1 : ℂ) * z + p.2
private def fits (K C : Set ℂ) : Set Pose := {p | ∀ z ∈ K, place p z ∈ C}

private theorem lower_half {z : ℂ} {d : ℝ} (hz : z ∈ corridor) (hb : z.im ≤ 2 + d) :
    z ∈ corridorZ d := by
  rcases hz with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨h.1, h.2.1, h.2.2, hb⟩)

private theorem upper_half {z : ℂ} {d : ℝ} (hz : z ∈ corridor) (hb : z.im ≤ 2 + d) :
    (⟨1, 2 + d⟩ : ℂ) - z ∈ corridorZ d := by
  rcases hz with ⟨hx, hy, hy'⟩ | ⟨hx, hx', hy⟩
  · right
    change 0 ≤ 1 - z.re ∧ 1 + d ≤ 2 + d - z.im ∧ 2 + d - z.im ≤ 2 + d
    exact ⟨by linarith, by linarith, by linarith⟩
  · left; right
    change 0 ≤ 1 - z.re ∧ 1 - z.re ≤ 1 ∧ 0 ≤ 2 + d - z.im ∧ 2 + d - z.im ≤ 2 + d
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem blend_in_channel {d : ℝ} {p q : Pose} {K : Set ℂ} (hrot : p.1 = q.1)
    (h : ∀ z ∈ K, (place p z).re ∈ Icc 0 1 ∧ (place p z).im ∈ Icc 0 (2 + d))
    (h' : ∀ z ∈ K, (place q z).re ∈ Icc 0 1 ∧ (place q z).im ∈ Icc 0 (2 + d)) :
    JoinedIn (fits K (corridorZ d)) p q := by
  let f (t : ℝ) : Pose := (p.1, AffineMap.lineMap p.2 q.2 t)
  apply JoinedIn.ofLine (f := f) (by unfold f; simp only [AffineMap.lineMap_apply_module]; fun_prop)
    (by simp [f]) (by simp [f, hrot])
  rintro _ ⟨t, ht, rfl⟩ z hz
  have he : place (f t) z = (1-t) • place p z + t • place q z := by
    simp only [place, f, AffineMap.lineMap_apply_module, ← hrot, smul_add]
    module
  have ht' := sub_nonneg.mpr ht.2
  obtain ⟨hx, hy⟩ := h z hz
  obtain ⟨hx', hy'⟩ := h' z hz
  apply Or.inl (Or.inr ?_)
  rw [he]
  change 0 ≤ _ ∧ _ ≤ 1 ∧ 0 ≤ _ ∧ _ ≤ 2 + d
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact ⟨by nlinarith [mul_nonneg ht' hx.1, mul_nonneg ht.1 hx'.1],
    by nlinarith [mul_nonneg ht' (sub_nonneg.mpr hx.2), mul_nonneg ht.1 (sub_nonneg.mpr hx'.2)],
    by nlinarith [mul_nonneg ht' hy.1, mul_nonneg ht.1 hy'.1],
    by nlinarith [mul_nonneg ht' (sub_nonneg.mpr hy.2), mul_nonneg ht.1 (sub_nonneg.mpr hy'.2)]⟩

/-- A compact set symmetric about the origin that passes the ordinary corridor also passes
all sufficiently long Z corridors. Join the ordinary path to its reversed half-turn by a
translation in the middle channel. -/
public theorem canPassZ_of_symmetry {K : Set ℂ} (hc : IsCompact K)
    (hn : ∀ z ∈ K, -z ∈ K) (hp : CanPass K) : CanPassZ K := by
  obtain ⟨m, hs, he, hm⟩ := hp
  let p (t : unitInterval) : Pose := (m.rotation t, m.translation t)
  have cp : Continuous p := by unfold p; fun_prop
  let height (v : unitInterval × ℂ) := (place (p v.1) v.2).im
  have ch : Continuous height := by unfold height place p; fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_univ.prod hc).image ch).bddAbove
  refine ⟨M, fun d hd ↦ ?_⟩
  let c : ℂ := ⟨1, 2 + d⟩
  let q (t : unitInterval) : Pose := ((p t).1, c - (p t).2)
  have hb (t) (z) (hz : z ∈ K) : (place (p t) z).im ≤ 2 + d := by
    have hh := hM (mem_image_of_mem height (show (t, z) ∈ univ ×ˢ K from ⟨mem_univ _, hz⟩))
    change (place (p t) z).im ≤ M at hh
    linarith
  have flip (t) (z : ℂ) : place (q t) z = c - place (p t) (-z) := by
    simp [place, q, mul_neg]
    ring
  have hp' : JoinedIn (fits K (corridorZ d)) (p 0) (p 1) :=
    ⟨⟨⟨p, cp⟩, rfl, rfl⟩, fun t z hz ↦ lower_half (hm t (mem_image_of_mem _ hz)) (hb t z hz)⟩
  have hq : JoinedIn (fits K (corridorZ d)) (q 0) (q 1) := by
    refine ⟨⟨⟨q, by unfold q; fun_prop⟩, rfl, rfl⟩, fun t z hz ↦ ?_⟩
    change place (q t) z ∈ corridorZ d
    rw [flip]
    exact upper_half (hm t (mem_image_of_mem _ (hn z hz))) (hb t _ (hn z hz))
  have middle := blend_in_channel (d := d) (K := K) (p := p 1) (q := q 1) rfl
    (fun z hz ↦ by
      obtain ⟨hx, hx', hy⟩ := he (mem_image_of_mem _ hz)
      exact ⟨⟨hx, hx'⟩, (zero_le_one.trans hy), hb 1 z hz⟩)
    (fun z hz ↦ by
      rw [flip]
      have hz' := hn z hz
      obtain ⟨hx, hx', hy⟩ := he (mem_image_of_mem _ hz')
      change 0 ≤ (place (p 1) (-z)).re at hx
      change (place (p 1) (-z)).re ≤ 1 at hx'
      change 1 ≤ (place (p 1) (-z)).im at hy
      exact ⟨⟨by change 0 ≤ 1 - _; linarith, by change 1 - _ ≤ 1; linarith⟩,
        ⟨by change 0 ≤ 2+d-_; linarith [hb 1 _ hz'], by change 2+d-_ ≤ 2+d; linarith⟩⟩)
  obtain ⟨g, hg⟩ := (hp'.trans middle).trans hq.symm
  let motion : Motion := ⟨⟨fun t ↦ (g t).1, g.continuous.fst⟩,
    ⟨fun t ↦ (g t).2, g.continuous.snd⟩⟩
  have pos (t z) : motion.position t z = place (g t) z := rfl
  refine ⟨motion, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [pos, g.source]
    exact hs (mem_image_of_mem _ hz)
  · rintro _ ⟨z, hz, rfl⟩
    rw [pos, g.target, flip]
    obtain ⟨hx, hy, hy'⟩ := hs (mem_image_of_mem _ (hn z hz))
    change (place (p 0) (-z)).re ≤ 0 at hx
    change 0 ≤ (place (p 0) (-z)).im at hy
    change (place (p 0) (-z)).im ≤ 1 at hy'
    exact ⟨by change 1 ≤ 1 - _; linarith, by change 1 + d ≤ 2+d-_; linarith,
      by change 2+d-_ ≤ 2+d; linarith⟩
  · rintro t _ ⟨z, hz, rfl⟩
    exact hg t z hz

noncomputable section
private def unit (x : ℤ) : ℝ := (x : ℝ) / scale

private theorem unit_lt {a b : ℤ} (h : a < b) : unit a < unit b := by
  apply div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num [scale])

private theorem unit_le {a b : ℤ} (h : a ≤ b) : unit a ≤ unit b := by
  apply div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [scale])

private def Cell.shape (s : Cell) : Set ℂ := tile (unit s.x) (unit s.a) (unit s.y) (unit s.b)

private def Mesh.shape : Mesh → Set ℂ
  | .leaf s => s.shape
  | .node _ l r => l.shape ∪ r.shape

-- Test the height of one endpoint against the affine top of the enclosing strip.
private def Cell.covers (s : Cell) (x h : ℤ) : Bool :=
  (s.y - s.x) * h ≤ (s.y - x) * s.a + (x - s.x) * s.b

private def Mesh.valid : Mesh → Bool
  | .leaf s => s.x < s.y && 0 ≤ s.a && 0 ≤ s.b
  | .node s l r => l.valid && r.valid && s.x == l.bounds.x && s.y == r.bounds.y &&
      l.bounds.y == r.bounds.x && s.covers l.bounds.x l.bounds.a &&
      s.covers l.bounds.y l.bounds.b &&
      s.covers r.bounds.x r.bounds.a && s.covers r.bounds.y r.bounds.b

private theorem shape_height {s : Cell} {z : ℂ} (h : s.x < s.y) (hz : z ∈ s.shape) :
    |z.im| ≤ unit (max s.a s.b) := by
  have hw := weights (unit_lt h) hz.1
  apply hz.2.trans
  rw [level_mix (unit_lt h)]
  let w := (z.re - unit s.x) / (unit s.y - unit s.x)
  have h₁ := mul_le_mul_of_nonneg_left (unit_le (le_max_left s.a s.b))
    (show 0 ≤ 1 - w from sub_nonneg.mpr hw.2)
  have h₂ := mul_le_mul_of_nonneg_left (unit_le (le_max_right s.a s.b))
    (show 0 ≤ w from hw.1)
  change (1-w)*_+w*_ ≤ _
  linarith only [h₁, h₂]

private theorem cover_height {s : Cell} {x h : ℤ} (hw : s.x < s.y) (he : s.covers x h) :
    unit h ≤ level (unit s.x) (unit s.a) (unit s.y) (unit s.b) (unit x) := by
  have hp := sub_pos.mpr (unit_lt hw)
  have eqn : level (unit s.x) (unit s.a) (unit s.y) (unit s.b) (unit x) =
      ((unit s.y - unit x) * unit s.a + (unit x - unit s.x) * unit s.b) /
        (unit s.y - unit s.x) := by
    unfold level
    field_simp [hp.ne']
    ring
  rw [eqn, le_div_iff₀ hp]
  have key : ((s.y : ℝ) - s.x) * h ≤ (s.y - (x : ℝ)) * s.a + (x - (s.x : ℝ)) * s.b := by
    exact_mod_cast of_decide_eq_true he
  dsimp [unit, scale]
  nlinarith only [key]

-- An affine height bound valid at both endpoints is valid on the entire strip.
private theorem level_le_level {x a y b X A Y B t : ℝ} (h : x < y) (ht : t ∈ Icc x y)
    (h₀ : a ≤ level X A Y B x) (h₁ : b ≤ level X A Y B y) :
    level x a y b t ≤ level X A Y B t := by
  let w := (t - x) / (y - x)
  have hw := weights h ht
  have he : t = (1 - w) * x + w * y := by
    dsimp [w]
    field_simp [ne_of_gt (sub_pos.mpr h)]
    ring
  have hv : level X A Y B t = (1 - w) * level X A Y B x + w * level X A Y B y := by
    conv_lhs => rw [he]
    unfold level
    ring
  rw [level_mix h, hv]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left h₁ hw.1)

private theorem vertical_null (x : ℝ) : volume {z : ℂ | z.re = x} = 0 := by
  let e := Complex.measurableEquivRealProd
  have h : {z : ℂ | z.re = x} = e ⁻¹' ({x} ×ˢ (univ : Set ℝ)) := by ext z; simp [e]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change (volume.prod volume) ({x} ×ˢ (univ : Set ℝ)) = 0
  simp

private structure Facts (g : Mesh) : Prop where
  width : g.bounds.x < g.bounds.y
  contained : g.shape ⊆ g.bounds.shape
  left_mem : (unit g.bounds.x : ℂ) ∈ g.shape
  right_mem : (unit g.bounds.y : ℂ) ∈ g.shape
  closed : IsClosed g.shape
  connected : IsConnected g.shape
  nonneg : 0 ≤ g.area
  area_le : ENNReal.ofReal ((g.area : ℝ) / (scale : ℝ)^2) ≤ volume g.shape

private theorem mesh_facts (g : Mesh) (hg : g.valid) : Facts g := by
  induction g with
  | leaf s =>
    simp only [Mesh.valid, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨hx, ha⟩, hb⟩ := hg
    have ux := unit_lt hx
    have ua : 0 ≤ unit s.a := by simpa [unit] using unit_le ha
    have ub : 0 ≤ unit s.b := by simpa [unit] using unit_le hb
    obtain ⟨hc, hn⟩ := tile_regular ux ua ub
    refine ⟨hx, Subset.rfl, ?_, ?_, hc, hn,
      mul_nonneg (sub_nonneg.mpr hx.le) (add_nonneg ha hb), ?_⟩
    · exact ⟨⟨le_rfl, ux.le⟩, by simpa [Mesh.bounds] using level_nonneg ux ua ub ⟨le_rfl, ux.le⟩⟩
    · exact ⟨⟨ux.le, le_rfl⟩, by simpa [Mesh.bounds] using level_nonneg ux ua ub ⟨ux.le, le_rfl⟩⟩
    change ENNReal.ofReal (((s.y-s.x)*(s.a+s.b) : ℤ) / (scale : ℝ)^2) ≤ volume s.shape
    convert tile_area ux ua ub using 2
    · simp [unit, scale]; ring
    · rfl
  | node s l r il ir =>
    simp only [Mesh.valid, Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl, hr⟩, hx⟩, hy⟩, hj⟩, hla⟩, hlb⟩, hra⟩, hrb⟩ := hg
    have L := il hl
    have R := ir hr
    have hleft := L.width
    have hright := R.width
    have hwide : s.x < s.y := by omega
    have sub (z : ℂ) (hz : z ∈ l.shape ∪ r.shape) : z ∈ s.shape := by
      rcases hz with hl | hr
      · have ht := L.contained hl
        exact ⟨⟨hx ▸ ht.1.1, ht.1.2.trans (unit_le (by omega))⟩,
          ht.2.trans (level_le_level (unit_lt L.width) ht.1
            (cover_height hwide hla) (cover_height hwide hlb))⟩
      · have ht := R.contained hr
        exact ⟨⟨(unit_le (by omega)).trans ht.1.1, hy ▸ ht.1.2⟩,
          ht.2.trans (level_le_level (unit_lt R.width) ht.1
            (cover_height hwide hra) (cover_height hwide hrb))⟩
    have seam : volume (l.shape ∩ r.shape) = 0 := by
      apply measure_mono_null _ (vertical_null (unit l.bounds.y))
      rintro z ⟨hl, hr⟩
      exact le_antisymm (L.contained hl).1.2 (hj ▸ (R.contained hr).1.1)
    have hvol := measure_union_add_inter (μ := volume) l.shape R.closed.measurableSet
    rw [seam, add_zero] at hvol
    refine ⟨hwide, sub, Or.inl (hx ▸ L.left_mem), Or.inr (hy ▸ R.right_mem),
      L.closed.union R.closed, L.connected.union ⟨_, L.right_mem, hj ▸ R.left_mem⟩ R.connected,
      add_nonneg L.nonneg R.nonneg, ?_⟩
    change ENNReal.ofReal (((l.area+r.area : ℤ) : ℝ) / _) ≤ volume (l.shape ∪ r.shape)
    rw [Int.cast_add, add_div,
      ENNReal.ofReal_add (by positivity [L.nonneg]) (by positivity [R.nonneg]), hvol]
    exact add_le_add L.area_le R.area_le

private def Row.rot (r : Row) : ℂ := ⟨r.c, r.s⟩
-- The fourth column is negated here; `Placed` adds `Complex.I` after normalization.
-- Thus for a row `(c, s, x, y)` with rotation norm `n`, the vertical translation is `1 - y / n`.
private def Row.shift (r : Row) : ℂ := ⟨r.x, -(r.y : ℝ)⟩
private def Row.atPoint (r : Row) (z : ℂ) : ℂ := r.rot * z + r.shift
private def Form.val (f : Form) (z : ℂ) : ℝ := f.a * z.re - f.b * z.im + unit f.d

private theorem test_sound {s : Cell} {f : Form} (hs : s.x < s.y) (ht : s.test f)
    {z : ℂ} (hz : z ∈ s.shape) : 0 ≤ f.val z := by
  simp only [Cell.test, Bool.and_eq_true, decide_eq_true_eq] at ht
  have give (x h : ℤ) (hp : |f.b| * h ≤ f.a*x+f.d) :
      |-(f.b : ℝ)| * unit h ≤ f.a * unit x + unit f.d := by
    rw [abs_neg]
    dsimp [unit]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp) (by norm_num [scale])
  simpa [Form.val, sub_eq_add_neg] using tile_affine (unit_lt hs)
    (give s.x s.a ht.1) (give s.y s.b ht.2) hz

private theorem outerX_val (r : Row) (z : ℂ) :
    (outerX r).val z = floorNorm - (r.atPoint z).re := by
  simp [Form.val, outerX, Row.atPoint, Row.rot, Row.shift, unit, scale, Complex.mul_re]
  ring

private theorem outerY_val (r : Row) (z : ℂ) :
    (outerY r).val z = floorNorm + (r.atPoint z).im := by
  simp [Form.val, outerY, Row.atPoint, Row.rot, Row.shift, unit, scale, Complex.mul_im]
  ring

private theorem inner_val (r : Row) (u v : ℤ) (z : ℂ) :
    (inner r u v).val z = u * (r.atPoint z).re - v * (r.atPoint z).im := by
  simp [Form.val, inner, Row.atPoint, Row.rot, Row.shift, unit, scale,
    Complex.mul_re, Complex.mul_im]
  ring

open AffineMap (lineMap)

private theorem lineMap_re (a b : ℂ) (t : ℝ) : (lineMap a b t).re = (1-t)*a.re+t*b.re := by
  simp [AffineMap.lineMap_apply_module, Complex.real_smul]

private theorem lineMap_im (a b : ℂ) (t : ℝ) : (lineMap a b t).im = (1-t)*a.im+t*b.im := by
  simp [AffineMap.lineMap_apply_module, Complex.real_smul]

private def Good (w : ℂ) : Prop := w.re ≤ floorNorm ∧ -w.im ≤ floorNorm ∧ (0 ≤ w.re ∨ w.im ≤ 0)

private theorem cell_good {s : Cell} {r t : Row} (hs : s.x < s.y) (hf : s.fits r t)
    {z : ℂ} (hz : z ∈ s.shape) {u : ℝ} (hu : u ∈ Icc 0 1) :
    Good (lineMap (r.atPoint z) (t.atPoint z) u) := by
  simp only [Cell.fits, Bool.and_eq_true, List.any_eq_true] at hf
  obtain ⟨⟨⟨⟨hrx, hry⟩, htx⟩, hty⟩, ⟨⟨v,w⟩, _, sep⟩⟩ := hf
  simp only [separates, Bool.and_eq_true, decide_eq_true_eq] at sep
  obtain ⟨⟨⟨⟨hv, hw⟩, hvw⟩, h₁⟩, h₂⟩ := sep
  have co {f : Form} (h : s.test f) := test_sound hs h hz
  have rx := co hrx; have ry := co hry; have tx := co htx; have ty := co hty
  rw [outerX_val] at rx tx
  rw [outerY_val] at ry ty
  have v₁ := co h₁; have v₂ := co h₂
  rw [inner_val] at v₁ v₂
  dsimp only [Good]
  rw [lineMap_re, lineMap_im]
  have outer := convex_Iic (𝕜 := ℝ) (floorNorm : ℝ)
  refine ⟨outer (mem_Iic.mpr (sub_nonneg.mp rx)) (mem_Iic.mpr (sub_nonneg.mp tx))
    (sub_nonneg.mpr hu.2) hu.1 (by ring), ?_, ?_⟩
  · have hr : -(r.atPoint z).im ≤ floorNorm := by linarith only [ry]
    have ht : -(t.atPoint z).im ≤ floorNorm := by linarith only [ty]
    have bound : (1 - u) * (-(r.atPoint z).im) + u * (-(t.atPoint z).im) ≤ floorNorm :=
      outer (mem_Iic.mpr hr) (mem_Iic.mpr ht) (sub_nonneg.mpr hu.2) hu.1 (by ring)
    linarith only [bound]
  · by_contra! hh
    obtain ⟨hneg,hpos⟩ := hh
    have p₁ := mul_nonneg (sub_nonneg.mpr hu.2) v₁
    have p₂ := mul_nonneg hu.1 v₂
    rcases lt_or_eq_of_le hv with h | h
    · have hv' : (0:ℝ) < v := by exact_mod_cast h
      have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw
      nlinarith only [p₁,p₂,mul_neg_of_pos_of_neg hv' hneg,mul_nonneg hw' hpos.le]
    · have hw' : (0:ℝ) < w := by exact_mod_cast (show (0 : ℤ) < w by omega)
      subst v
      simp only [Int.cast_zero, zero_mul, zero_sub] at p₁ p₂
      nlinarith only [p₁,p₂,mul_pos hw' hpos]

private theorem mesh_good {g : Mesh} {r t : Row} (hv : g.valid) (hf : g.fits r t)
    {z : ℂ} (hz : z ∈ g.shape) {u : ℝ} (hu : u ∈ Icc 0 1) :
    Good (lineMap (r.atPoint z) (t.atPoint z) u) := by
  induction g with
  | leaf s => exact cell_good (mesh_facts _ hv).width hf hz hu
  | node s l m il im =>
    simp only [Mesh.fits, Bool.or_eq_true, Bool.and_eq_true] at hf
    rcases hf with h | ⟨hl, hm⟩
    · exact cell_good (mesh_facts _ hv).width h ((mesh_facts _ hv).contained hz) hu
    · have hvalid : l.valid = true ∧ m.valid = true := by
        simp only [Mesh.valid, Bool.and_eq_true] at hv; tauto
      exact hz.elim (fun h ↦ il hvalid.1 hl h) (fun h ↦ im hvalid.2 hm h)

-- Project onto the sum of the two rotation vectors to bound the norm along their chord.
private theorem direction_norm {r t : Row} (h : directions r t) {u : ℝ} (hu : u ∈ Icc 0 1) :
    (floorNorm : ℝ) ≤ ‖lineMap r.rot t.rot u‖ := by
  let k : ℤ := r.c+t.c
  let l : ℤ := r.s+t.s
  let a : ℤ := k*r.c+l*r.s
  let b : ℤ := k*t.c+l*t.s
  let q := k*k+l*l
  change decide (0 < q) && decide (0 ≤ a) && decide (0 ≤ b) &&
    decide (floorNorm^2*q ≤ a^2) && decide (floorNorm^2*q ≤ b^2) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hq, ha⟩, hb⟩, has⟩, hbs⟩ := h
  let z := lineMap r.rot t.rot u
  let p : ℝ := k*z.re+l*z.im
  have hp : p = (1-u)*(a:ℝ) + u*b := by
    simp [p, z, lineMap_re, lineMap_im, a, b, Row.rot]; ring
  have hmin : ↑(min a b) ≤ p := by
    rw [hp, Int.cast_min]
    linarith only [mul_le_mul_of_nonneg_left (min_le_left (a:ℝ) b) (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left (min_le_right (a:ℝ) b) hu.1]
  have hsq : (floorNorm:ℝ)^2*q ≤ p^2 := by
    have hm : (0 : ℝ) ≤ (min a b : ℤ) := by exact_mod_cast le_min ha hb
    apply le_trans _ ((sq_le_sq₀ hm (hm.trans hmin)).mpr hmin)
    exact_mod_cast (show floorNorm ^ 2 * q ≤ (min a b) ^ 2 by
      rcases min_choice a b with e | e <;> simpa [e])
  have bound : p^2 ≤ ‖z‖^2*q := by
    dsimp [p,q]
    rw [Complex.sq_norm, Complex.normSq_apply]
    push_cast
    nlinarith only [sq_nonneg ((k:ℝ)*z.im-(l:ℝ)*z.re)]
  apply (sq_le_sq₀ (by norm_num [floorNorm]) (norm_nonneg _)).mp
  exact (mul_le_mul_iff_left₀ (show (0 : ℝ) < q by exact_mod_cast hq)).mp (hsq.trans bound)

private def Row.raw (r : Row) : ℂ × ℂ := (r.rot, r.shift)
private def safeRaw (K : Set ℂ) : Set (ℂ × ℂ) :=
  {p | (floorNorm : ℝ) ≤ ‖p.1‖ ∧ ∀ z ∈ K, Good (p.1*z+p.2)}

private theorem row_join {g : Mesh} {r t : Row} (hv : g.valid) (hd : directions r t)
    (hf : g.fits r t) : JoinedIn (safeRaw g.shape) r.raw t.raw := by
  let f (u : ℝ) := (lineMap r.rot t.rot u, lineMap r.shift t.shift u)
  apply JoinedIn.ofLine (f := f) (by unfold f; simp only [AffineMap.lineMap_apply_module]; fun_prop)
    (by simp [f, Row.raw]) (by simp [f, Row.raw])
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨direction_norm hd hu, fun z hz ↦ ?_⟩
  have he : (f u).1*z+(f u).2 = lineMap (r.atPoint z) (t.atPoint z) u := by
    simp [f, AffineMap.lineMap_apply_module, Row.atPoint, Complex.real_smul]
    ring
  rw [he]
  exact mesh_good hv hf hz hu

private theorem walk_join {g : Mesh} (hv : g.valid) (r : Row) (ts : List Row)
    (hs : walkTest g r ts) (hr : r.raw ∈ safeRaw g.shape) :
    JoinedIn (safeRaw g.shape) r.raw (ts.getLastD r).raw := by
  induction ts generalizing r with
  | nil => exact JoinedIn.refl hr
  | cons t ts ih =>
    simp only [walkTest, Bool.and_eq_true] at hs
    have step := row_join hv hs.1.1 hs.1.2
    have hj := step.trans (ih t hs.2 step.target_mem)
    cases ts <;> exact hj

private def mirrorTest : Mesh → Mesh → Bool
  | .leaf s, .leaf t => s.x == -t.y && s.y == -t.x && s.a == t.b && s.b == t.a
  | .node _ a b, .node _ c d => mirrorTest a d && mirrorTest b c
  | _, _ => false

private theorem mirror_sound (g k : Mesh) (hg : g.valid) (hm : mirrorTest g k) {z : ℂ}
    (hz : z ∈ g.shape) : -z ∈ k.shape := by
  induction g generalizing k with
  | leaf s =>
    cases k with
    | node => contradiction
    | leaf t =>
      simp only [mirrorTest, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨hx, hy⟩, ha⟩, hb⟩ := hm
      have hsub : unit s.x < unit s.y := unit_lt (mesh_facts _ hg).width
      have ux : unit s.x = -unit t.y := by simp [hx, unit, neg_div]
      have uy : unit s.y = -unit t.x := by simp [hy, unit, neg_div]
      have hxy := hz.1; have hh := hz.2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change unit t.x ≤ -z.re; linarith [hxy.2]
      · change -z.re ≤ unit t.y; linarith [hxy.1]
      · change |-z.im| ≤ level (unit t.x) (unit t.a) (unit t.y) (unit t.b) (-z.re)
        rw [abs_neg]
        apply hh.trans_eq
        rw [level, level, ux, uy, ha, hb]
        rw [show -unit t.x - -unit t.y = unit t.y - unit t.x by ring]
        field_simp [show unit t.y - unit t.x ≠ 0 by linarith]
        ring
  | node s l r il ir =>
    cases k with
    | leaf => contradiction
    | node s' p q =>
      simp only [mirrorTest, Bool.and_eq_true] at hm
      have hv : l.valid = true ∧ r.valid = true := by
        simp only [Mesh.valid, Bool.and_eq_true] at hg; tauto
      rcases hz with hz | hz
      · exact Or.inr (il q hv.1 hm.1 hz)
      · exact Or.inl (ir p hv.2 hm.2 hz)

private def firstRow : Row := ⟨1000000000, 0, -3167049096, 500000040⟩
private def lastRow : Row := ⟨0, 1000000000, 500000040, -3167049096⟩

private def Placed (p : ℂ × ℂ) (z : ℂ) := ‖p.1‖⁻¹ • (p.1*z + p.2) + Complex.I

private theorem motion_of_join {K : Set ℂ} (hp : JoinedIn (safeRaw K) firstRow.raw lastRow.raw)
    (start : ∀ z ∈ K, Placed firstRow.raw z ∈ entrance)
    (stop : ∀ z ∈ K, Placed lastRow.raw z ∈ exit) : CanPass K := by
  obtain ⟨g, hg⟩ := hp
  have normpos (t) : 0 < ‖(g t).1‖ := lt_of_lt_of_le (by norm_num [floorNorm]) (hg t).1
  let inv (t : unitInterval) := ‖(g t).1‖⁻¹
  have ci : Continuous inv := g.continuous.fst.norm.inv₀ (fun t ↦ (normpos t).ne')
  let m : Motion := {
    rotation := ⟨fun t ↦ ⟨inv t • (g t).1, mem_sphere_zero_iff_norm.mpr (by
      simp [inv, (normpos t).ne'])⟩,
      (ci.smul g.continuous.fst).subtype_mk _⟩
    translation := ⟨fun t ↦ inv t • (g t).2 + Complex.I,
      (ci.smul g.continuous.snd).add continuous_const⟩ }
  have he (t z) : m.position t z = Placed (g t) z := by
    change (inv t • (g t).1)*z+(inv t • (g t).2+_) = inv t • ((g t).1*z+(g t).2)+_
    rw [smul_add, smul_mul_assoc, add_assoc]
  refine ⟨m, ?_, ?_, ?_⟩
  · rintro _ ⟨z,hz,rfl⟩; rw [he,g.source]; exact start z hz
  · rintro _ ⟨z,hz,rfl⟩; rw [he,g.target]; exact stop z hz
  · rintro t _ ⟨z,hz,rfl⟩
    rw [he]
    let w := (g t).1*z+(g t).2
    obtain ⟨h₁,h₂,h₃⟩ : Good w := (hg t).2 z hz
    have hn := (hg t).1
    have b₁ : inv t * w.re ≤ 1 := by
      simp only [inv, inv_mul_eq_div]; rw [div_le_one (normpos t)]; exact h₁.trans hn
    have b₂ : 0 ≤ inv t * w.im + 1 := by
      have hh : inv t * (-w.im) ≤ 1 := by
        simp only [inv, inv_mul_eq_div]; rw [div_le_one (normpos t)]; exact h₂.trans hn
      linarith
    have hp : 0 ≤ inv t := inv_nonneg.mpr (normpos t).le
    change (inv t • w + Complex.I) ∈ corridor
    rcases h₃ with h | h
    · right
      simpa [Complex.real_smul] using And.intro (mul_nonneg hp h) (And.intro b₁ b₂)
    · left
      have hh := mul_nonpos_of_nonneg_of_nonpos hp h
      simpa [Complex.real_smul] using
        And.intro b₁ (And.intro b₂ (show inv t * w.im + 1 ≤ 1 by linarith))

private def small (g : Mesh) : Bool := -2000000000 ≤ g.bounds.x && g.bounds.y ≤ 2000000000 &&
  max g.bounds.a g.bounds.b ≤ 499999489

private theorem limits {g : Mesh} (hv : g.valid) (hs : small g) {z : ℂ} (hz : z ∈ g.shape) :
    z.re ∈ Icc (-2) 2 ∧ |z.im| ≤ 499999489 / 1000000000 := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at hs
  have h := (mesh_facts g hv).contained hz
  have hL := (unit_le hs.1.1).trans h.1.1
  have hR := h.1.2.trans (unit_le hs.1.2)
  have hI := (shape_height (mesh_facts g hv).width h).trans (unit_le hs.2)
  exact ⟨⟨by norm_num [unit, scale] at hL ⊢; exact hL,
    by norm_num [unit, scale] at hR ⊢; exact hR⟩, by simpa [unit, scale] using hI⟩

private theorem compact_shape {g : Mesh} (hv : g.valid) (hs : small g) : IsCompact g.shape := by
  let box := Icc (-2:ℝ) 2 ×ˢ Icc (-1:ℝ) 1
  have hc : IsCompact (Complex.equivRealProdCLM.symm '' box) :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  apply hc.of_isClosed_subset (mesh_facts _ hv).closed
  intro z hz
  obtain ⟨hx, hy⟩ := limits hv hs hz
  exact ⟨Complex.equivRealProdCLM z, ⟨hx, abs_le.mp (hy.trans (by norm_num))⟩,
    Complex.equivRealProdCLM.symm_apply_apply z⟩

private theorem ends_of_route {g : Mesh} (hv : g.valid) (hs : small g) {z : ℂ} (hz : z ∈ g.shape) :
    Placed firstRow.raw z ∈ entrance ∧ Placed lastRow.raw z ∈ exit := by
  obtain ⟨⟨hx, hx'⟩, hy⟩ := limits hv hs hz
  obtain ⟨hy,hy'⟩ := abs_le.mp hy
  have root : Real.sqrt 1000000000000000000 = 1000000000 := by
    rw [show (1000000000000000000 : ℝ) = 1000000000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h₀ : ‖firstRow.rot‖ = 1000000000 := by
    norm_num [Complex.norm_def, Row.rot, firstRow, Complex.normSq_apply, root]
  have h₁ : ‖lastRow.rot‖ = 1000000000 := by
    norm_num [Complex.norm_def, Row.rot, lastRow, Complex.normSq_apply, root]
  simp only [Placed, Row.raw, h₀, h₁]
  simp only [entrance, exit, mem_ofPred_eq, Complex.real_smul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Row.rot, Row.shift, firstRow, lastRow]
  norm_num
  exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

private theorem from_grid {g : Mesh} (hv : g.valid) (hs : small g) (hm : mirrorTest g g)
    (hp : JoinedIn (safeRaw g.shape) firstRow.raw lastRow.raw)
    (ha : 164495 * scale ^ 2 ≤ 100000 * g.area) :
    ENNReal.ofReal ((164495 : ℝ) / 100000) ≤ ambidextrousOptimalArea := by
  have f := mesh_facts _ hv
  have hpass := motion_of_join hp (fun _ hz ↦ (ends_of_route hv hs hz).1)
    (fun _ hz ↦ (ends_of_route hv hs hz).2)
  have hK : IsAmbidextrousSofa g.shape :=
    ⟨⟨f.closed.measurableSet.nullMeasurableSet, f.connected, hpass⟩,
      canPassZ_of_symmetry (compact_shape hv hs) (fun _ hz ↦ mirror_sound g g hv hm hz) hpass⟩
  refine (ENNReal.ofReal_le_ofReal ?_).trans (f.area_le.trans
    (le_iSup_of_le g.shape (le_iSup_of_le hK le_rfl)))
  apply (div_le_div_iff₀ (by norm_num) (by norm_num [scale])).mpr
  exact_mod_cast (by simpa only [mul_comm (100000:ℤ)] using ha)

private theorem join_chunk {g : Mesh} (hv : g.valid) (r t : Row) (ts : List Row)
    (hn : ts ≠ []) (h : walkTest g r ts) (he : ts.getLastD r = t) :
    JoinedIn (safeRaw g.shape) r.raw t.raw := by
  subst t
  cases ts with
  | nil => contradiction
  | cons t ts =>
    have hd := h
    simp only [walkTest, Bool.and_eq_true] at hd
    exact walk_join hv _ _ h (row_join hv hd.1.1 hd.1.2).source_mem

set_option maxRecDepth 8192 in
private theorem polygon_valid : polygon.valid = true := by decide +kernel

private theorem joined_span {r t : Row} (span : Span polygon r t) :
    JoinedIn (safeRaw polygon.shape) r.raw t.raw :=
  join_chunk polygon_valid r t (span.interior ++ [t]) (by simp) span.checked (by simp)

-- Adjacent certified portions have definitionally equal endpoint rows.
private theorem polygon_route : JoinedIn (safeRaw polygon.shape) firstRow.raw lastRow.raw := by
  exact (joined_span turn00)
    |>.trans (joined_span turn01)
    |>.trans (joined_span turn02)
    |>.trans (joined_span turn03)
    |>.trans (joined_span turn04)
    |>.trans (joined_span turn05)
    |>.trans (joined_span turn06)
    |>.trans (joined_span turn07)
    |>.trans (joined_span turn08)
    |>.trans (joined_span turn09)
    |>.trans (joined_span turn10)
    |>.trans (joined_span turn11)
    |>.trans (joined_span turn12)
    |>.trans (joined_span turn13)
    |>.trans (joined_span turn14)
    |>.trans (joined_span turn15)

end

end MovingSofa.GibbsCertificate

namespace AmbidextrousSofaWanted

open MovingSofa.GibbsCertificate

/-- **Gibbs lower bound for the ambidextrous sofa.** The supremum of the areas of
ambidextrous sofas, taken in $[0, \infty]$, is at least $164495/100000 = 1.64495$.

Source: catalogue lower row, Gibbs (2014) numerical construction,
exact decimal endpoint `164495 / 100000`. -/
public theorem gibbs_lower :
    ENNReal.ofReal ((164495 : ℝ) / 100000) ≤
      MovingSofa.ambidextrousOptimalArea :=
  from_grid polygon_valid (by decide +kernel) (by decide +kernel) polygon_route (by decide +kernel)

end AmbidextrousSofaWanted
