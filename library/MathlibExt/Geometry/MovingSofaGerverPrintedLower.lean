/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MovingSofaHammersley
public import MathlibExt.Geometry.MovingSofaHammersleyLower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Gerver's printed lower bound

`MovingSofaWanted.gerver_printed_lower` exhibits a polygon built from 1,812 trapezoids.
The proof sums their areas and constructs a continuous rigid motion through the corridor.
Integer inequalities on the vertices certify clearance at the sampled poses and between them.

The motion samples use equations (SOL1)–(SOL5) and the parameters for Gerver's sofa in
Dan Romik, *Differential equations and exact solutions in the moving sofa problem*.
-/

open Set MeasureTheory MovingSofa
open scoped ENNReal

namespace MovingSofaWanted

noncomputable section

private def scale : ℝ := 1000000000

private theorem scale_pos : 0 < scale := by norm_num [scale]

private def mix {E : Type*} [Add E] [SMul ℝ E] (t : ℝ) (a b : E) : E :=
  (1 - t) • a + t • b

private theorem mix_real (t a b : ℝ) : mix t a b = (1 - t) * a + t * b := rfl

@[simp] private theorem mix_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (a b : E) :
    mix 0 a b = a := by simp [mix]

@[simp] private theorem mix_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (a b : E) :
    mix 1 a b = b := by simp [mix]

private theorem mix_nonneg {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix t a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)

private theorem mix_le {t a b c d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h₁ : a ≤ c) (h₂ : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₂ ht.1)

private theorem mix_self_real (t a : ℝ) : mix t a a = a := by rw [mix_real]; ring

private theorem mix_mem {t x y a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : mix t x y ∈ Icc a b := by
  exact ⟨(mix_self_real t a).symm.trans_le (mix_le ht hx.1 hy.1),
    (mix_le ht hx.2 hy.2).trans_eq (mix_self_real t b)⟩

private theorem exists_mix {a b x : ℝ} (hx : x ∈ Icc a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, x = mix t a b := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using le_antisymm (hx.2.trans_eq h.symm) hx.1⟩
  · have hd : 0 < b - a := sub_pos.mpr h
    refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le, ?_⟩, ?_⟩
    · exact (div_le_one hd).2 (sub_le_sub_right hx.2 a)
    · rw [mix_real]
      field_simp
      ring

private structure SectionPoint where
  x : ℤ
  low : ℤ
  high : ℤ
  deriving DecidableEq

private structure Band where
  left : SectionPoint
  right : SectionPoint
  deriving DecidableEq

private def Band.width (e : Band) : ℝ := (e.right.x : ℝ) - e.left.x

private def Band.interpolate (e : Band) (a b x : ℝ) : ℝ :=
  ((e.right.x - x) * a + (x - e.left.x) * b) / e.width

private def Band.lower (e : Band) : ℝ → ℝ := e.interpolate e.left.low e.right.low

private def Band.upper (e : Band) : ℝ → ℝ := e.interpolate e.left.high e.right.high

private def Band.Valid (e : Band) : Prop :=
  e.left.x < e.right.x ∧ e.left.low ≤ e.left.high ∧ e.right.low ≤ e.right.high

private theorem Band.width_pos {e : Band} (he : e.Valid) : 0 < e.width := by
  dsimp [Band.width]
  exact sub_pos.mpr (by exact_mod_cast he.1)

private theorem Band.interpolate_affine (e : Band) (a b x y t : ℝ) :
    e.interpolate a b (mix t x y) = mix t (e.interpolate a b x) (e.interpolate a b y) := by
  simp only [Band.interpolate, mix_real, div_eq_mul_inv]
  ring

private theorem Band.interpolate_left {e : Band} (he : e.Valid) (a b : ℝ) :
    e.interpolate a b e.left.x = a := by
  have hn := (e.width_pos he).ne'
  simp only [Band.interpolate, sub_self, zero_mul, add_zero]
  change e.width * a / e.width = a
  field_simp

private theorem Band.interpolate_right {e : Band} (he : e.Valid) (a b : ℝ) :
    e.interpolate a b e.right.x = b := by
  have hn := (e.width_pos he).ne'
  simp only [Band.interpolate, sub_self, zero_mul, zero_add]
  change e.width * b / e.width = b
  field_simp

private theorem Band.lower_le_upper {e : Band} (he : e.Valid) {x : ℝ}
    (hx : x ∈ Icc (e.left.x : ℝ) e.right.x) : e.lower x ≤ e.upper x := by
  obtain ⟨t, ht, rfl⟩ := exists_mix hx
  simp only [Band.lower, Band.upper, Band.interpolate_affine, e.interpolate_left he,
    e.interpolate_right he]
  exact mix_le ht (by exact_mod_cast he.2.1) (by exact_mod_cast he.2.2)

private def Band.contains (e : Band) (x y : ℝ) : Prop :=
  x ∈ Icc (e.left.x : ℝ) e.right.x ∧ y ∈ Icc (e.lower x) (e.upper x)

private def Band.shape (e : Band) : Set ℂ :=
  {z | e.contains (scale * z.re) (-(scale * z.im))}

private theorem Band.mem_left {e : Band} (he : e.Valid) :
    (⟨e.left.x / scale, -e.left.low / scale⟩ : ℂ) ∈ e.shape := by
  have hx : (e.left.x : ℝ) ≤ e.right.x := by exact_mod_cast he.1.le
  have hy : (e.left.low : ℝ) ≤ e.left.high := by exact_mod_cast he.2.1
  dsimp [Band.shape, Band.contains]
  rw [mul_div_cancel₀, mul_div_cancel₀, neg_neg, Band.lower, Band.upper,
    e.interpolate_left he, e.interpolate_left he]
  · exact ⟨⟨le_rfl, hx⟩, ⟨le_rfl, hy⟩⟩
  all_goals exact scale_pos.ne'

private theorem Band.mem_right {e : Band} (he : e.Valid) :
    (⟨e.right.x / scale, -e.right.low / scale⟩ : ℂ) ∈ e.shape := by
  have hx : (e.left.x : ℝ) ≤ e.right.x := by exact_mod_cast he.1.le
  have hy : (e.right.low : ℝ) ≤ e.right.high := by exact_mod_cast he.2.2
  dsimp [Band.shape, Band.contains]
  rw [mul_div_cancel₀, mul_div_cancel₀, neg_neg, Band.lower, Band.upper,
    e.interpolate_right he, e.interpolate_right he]
  · exact ⟨⟨hx, le_rfl⟩, ⟨le_rfl, hy⟩⟩
  all_goals exact scale_pos.ne'

private theorem Band.isClosed (e : Band) : IsClosed e.shape := by
  change IsClosed
    ({z : ℂ | scale * z.re ∈ Icc (e.left.x : ℝ) e.right.x} ∩
    ({z : ℂ | e.lower (scale * z.re) ≤ -(scale * z.im)} ∩
      {z : ℂ | -(scale * z.im) ≤ e.upper (scale * z.re)}))
  refine (isClosed_Icc.preimage (by fun_prop)).inter
    ((isClosed_le ?_ (by fun_prop)).inter (isClosed_le (by fun_prop) ?_))
  · unfold Band.lower Band.interpolate
    fun_prop
  · unfold Band.upper Band.interpolate
    fun_prop

private theorem Band.convex (e : Band) : Convex ℝ e.shape := by
  intro z hz w hw a b ha hb hab
  have hz' : e.contains (scale * z.re) (-(scale * z.im)) := hz
  have hw' : e.contains (scale * w.re) (-(scale * w.im)) := hw
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have h₁ : scale * (a • z + b • w).re = mix b (scale * z.re) (scale * w.re) := by
    rw [show a = 1 - b by linarith]
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, mix_real]
    ring
  have h₂ : -(scale * (a • z + b • w).im) = mix b (-(scale * z.im)) (-(scale * w.im)) := by
    rw [show a = 1 - b by linarith]
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, mix_real]
    ring
  change e.contains _ _
  rw [h₁, h₂]
  refine ⟨mix_mem ht hz'.1 hw'.1, ?_⟩
  simp only [mem_Icc, Band.lower, Band.upper, Band.interpolate_affine]
  exact ⟨mix_le ht hz'.2.1 hw'.2.1, mix_le ht hz'.2.2 hw'.2.2⟩

private theorem Band.connected {e : Band} (he : e.Valid) : IsConnected e.shape :=
  ⟨⟨_, e.mem_left he⟩, e.convex.isPreconnected⟩

private def linked : List Band → Prop
  | [] => True
  | e :: es => e.Valid ∧ (∀ f ∈ es.head?, e.right = f.left) ∧ linked es

private def linkedCheck : List Band → Bool
  | [] => true
  | e :: es => decide (e.left.x < e.right.x ∧ e.left.low ≤ e.left.high ∧
      e.right.low ≤ e.right.high) &&
      (es.head?.all fun f ↦ decide (e.right = f.left)) && linkedCheck es

private theorem linked_of_check {es : List Band} (h : linkedCheck es = true) :
    linked es := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    simp only [linkedCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, ?_, ih h.2⟩
    cases es with
    | nil => simp
    | cons f fs => simpa using h.1.2

private def polygon : List Band → Set ℂ
  | [] => ∅
  | e :: es => e.shape ∪ polygon es

private theorem mem_polygon {es : List Band} {z : ℂ} :
    z ∈ polygon es ↔ ∃ e ∈ es, z ∈ e.shape := by
  induction es with
  | nil => simp [polygon]
  | cons e es ih => simp [polygon, ih, or_and_right, exists_or]

private theorem polygon_closed (es : List Band) : IsClosed (polygon es) := by
  induction es with
  | nil => exact isClosed_empty
  | cons e es ih => exact e.isClosed.union ih

private theorem polygon_connected {e : Band} {es : List Band} (h : linked (e :: es)) :
    IsConnected (polygon (e :: es)) := by
  induction es generalizing e with
  | nil => simpa [polygon] using e.connected h.1
  | cons f fs ih =>
    have hef : e.right = f.left := h.2.1 f (by simp)
    refine (e.connected h.1).union ?_ (ih h.2.2)
    refine ⟨⟨e.right.x / scale, -e.right.low / scale⟩, e.mem_right h.1, Or.inl ?_⟩
    rw [hef]
    exact f.mem_left h.2.2.1

private def Band.openShape (e : Band) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' regionBetween
    (fun x ↦ -e.upper (scale * x) / scale) (fun x ↦ -e.lower (scale * x) / scale)
    (Ioc (e.left.x / scale) (e.right.x / scale))

private theorem Band.openShape_subset (e : Band) : e.openShape ⊆ e.shape := by
  rintro z ⟨⟨hl, hr⟩, h₁, h₂⟩
  change (e.left.x : ℝ) / scale < z.re at hl
  change z.re ≤ (e.right.x : ℝ) / scale at hr
  change -e.upper (scale * z.re) / scale < z.im at h₁
  change z.im < -e.lower (scale * z.re) / scale at h₂
  exact ⟨⟨by linarith [(div_lt_iff₀ scale_pos).mp hl],
    by linarith [(le_div_iff₀ scale_pos).mp hr]⟩,
    ⟨by linarith [(lt_div_iff₀ scale_pos).mp h₂],
      by linarith [(div_lt_iff₀ scale_pos).mp h₁]⟩⟩

private theorem Band.openShape_measurable (e : Band) : MeasurableSet e.openShape := by
  have h₁ : Continuous fun x : ℝ ↦ -e.upper (scale * x) / scale := by
    unfold Band.upper Band.interpolate
    fun_prop
  have h₂ : Continuous fun x : ℝ ↦ -e.lower (scale * x) / scale := by
    unfold Band.lower Band.interpolate
    fun_prop
  exact (measurableSet_regionBetween h₁.measurable h₂.measurable measurableSet_Ioc).preimage
    Complex.measurableEquivRealProd.measurable

private def Band.twiceArea (e : Band) : ℤ :=
  (e.right.x - e.left.x) * (e.left.high - e.left.low + (e.right.high - e.right.low))

private theorem Band.area_nonneg {e : Band} (he : e.Valid) : 0 ≤ e.twiceArea :=
  mul_nonneg (sub_nonneg.mpr he.1.le)
    (add_nonneg (sub_nonneg.mpr he.2.1) (sub_nonneg.mpr he.2.2))

private theorem Band.openShape_volume {e : Band} (he : e.Valid) :
    volume e.openShape = ENNReal.ofReal ((e.twiceArea : ℝ) / (2 * scale ^ 2)) := by
  let a : ℝ := e.left.x / scale
  let b : ℝ := e.right.x / scale
  let f (x : ℝ) := -e.upper (scale * x) / scale
  let g (x : ℝ) := -e.lower (scale * x) / scale
  have hf : Continuous f := by unfold f Band.upper Band.interpolate; fun_prop
  have hg : Continuous g := by unfold g Band.lower Band.interpolate; fun_prop
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast he.1.le) scale_pos.le
  have hfg (x : ℝ) (hx : x ∈ Ioc a b) : f x ≤ g x := by
    have hx' : scale * x ∈ Icc (e.left.x : ℝ) e.right.x := by
      exact ⟨by linarith [(div_lt_iff₀ scale_pos).mp hx.1],
        by linarith [(le_div_iff₀ scale_pos).mp hx.2]⟩
    exact div_le_div_of_nonneg_right (neg_le_neg (e.lower_le_upper he hx')) scale_pos.le
  rw [Band.openShape, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  change (volume.prod volume) (regionBetween f g (Ioc a b)) = _
  rw [volume_regionBetween_eq_integral (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc hfg,
    ← intervalIntegral.integral_of_le hab]
  congr 1
  let m : ℝ := (e.right.high - e.right.low - (e.left.high - e.left.low)) / e.width
  let k : ℝ := ((e.right.x : ℝ) * (e.left.high - e.left.low) -
    (e.left.x : ℝ) * (e.right.high - e.right.low)) / (e.width * scale)
  have heq (x : ℝ) : g x - f x = m * x + k := by
    simp only [g, f, m, k, Band.lower, Band.upper, Band.interpolate]
    field_simp [scale_pos.ne', (e.width_pos he).ne']
    ring
  change (∫ x in a..b, g x - f x) = _
  simp_rw [heq]
  have hm : Continuous (fun x : ℝ ↦ m * x) := by fun_prop
  rw [intervalIntegral.integral_add (hm.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul, Band.twiceArea, Int.cast_sub, Int.cast_mul, Int.cast_add, a, b, m, k]
  have hd := e.width_pos he
  have h := scale_pos
  field_simp
  simp only [Band.width]
  ring

private def polygonInterior : List Band → Set ℂ
  | [] => ∅
  | e :: es => e.openShape ∪ polygonInterior es

private theorem polygonInterior_subset (es : List Band) : polygonInterior es ⊆ polygon es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact union_subset_union e.openShape_subset ih

private theorem polygonInterior_measurable (es : List Band) :
    MeasurableSet (polygonInterior es) := by
  induction es with
  | nil => exact MeasurableSet.empty
  | cons e es ih => exact e.openShape_measurable.union ih

private theorem polygonInterior_left {e : Band} {es : List Band} (h : linked (e :: es))
    {z : ℂ} (hz : z ∈ polygonInterior (e :: es)) : (e.left.x : ℝ) / scale < z.re := by
  induction es generalizing e with
  | nil =>
    rcases hz with hz | hz
    · exact hz.1.1
    · exact hz.elim
  | cons f fs ih =>
    rcases hz with hz | hz
    · exact hz.1.1
    · have hef : e.right = f.left := h.2.1 f (by simp)
      have hmono : (e.left.x : ℝ) ≤ f.left.x := by rw [← hef]; exact_mod_cast h.1.1.le
      exact (div_le_div_of_nonneg_right hmono scale_pos.le).trans_lt (ih h.2.2 hz)

private def twiceArea : List Band → ℤ
  | [] => 0
  | e :: es => e.twiceArea + twiceArea es

private theorem twiceArea_nonneg {es : List Band} (h : linked es) : 0 ≤ twiceArea es := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih => exact add_nonneg (e.area_nonneg h.1) (ih h.2.2)

private theorem polygon_area {es : List Band} (h : linked es) :
    ENNReal.ofReal ((twiceArea es : ℝ) / (2 * scale ^ 2)) ≤ volume (polygon es) := by
  apply le_trans _ (measure_mono (polygonInterior_subset es))
  apply le_of_eq
  induction es with
  | nil => simp [twiceArea, polygonInterior]
  | cons e es ih =>
    have hd : Disjoint e.openShape (polygonInterior es) := by
      cases es with
      | nil => exact disjoint_empty _
      | cons f fs =>
        apply Set.disjoint_left.mpr
        intro z hz hz'
        have hbefore : z.re ≤ (e.right.x : ℝ) / scale := hz.1.2
        have hafter := polygonInterior_left h.2.2 hz'
        have hef : e.right = f.left := h.2.1 f (by simp)
        rw [hef] at hbefore
        exact (not_lt_of_ge hbefore) hafter
    rw [polygonInterior, measure_union hd (polygonInterior_measurable es),
      e.openShape_volume h.1, ← ih h.2.2, twiceArea, Int.cast_add, add_div, ENNReal.ofReal_add]
    · exact div_nonneg (by exact_mod_cast e.area_nonneg h.1) (by positivity)
    · exact div_nonneg (by exact_mod_cast twiceArea_nonneg h.2.2) (by positivity)

private def consecutive (a : SectionPoint) : List SectionPoint → List Band
  | [] => []
  | b :: bs => ⟨a, b⟩ :: consecutive b bs

private structure Envelope where
  xmin : ℤ
  xmax : ℤ
  floorSlope : ℤ
  floorOffset : ℤ
  roofSlope : ℤ
  roofOffset : ℤ

private def Envelope.covers (b : Envelope) (p : SectionPoint) : Bool :=
  decide (b.xmin ≤ p.x ∧ p.x ≤ b.xmax ∧
    b.floorSlope * p.x + b.floorOffset ≤ 10000 * p.low ∧
    b.roofSlope * p.x + b.roofOffset ≤ 10000 * -p.high)

private def Band.inRange (e : Band) : Bool :=
  decide (-3000000000 ≤ e.left.x ∧ e.right.x ≤ 3000000000 ∧
    0 ≤ e.left.low ∧ 0 ≤ e.right.low)

private inductive Profile where
  | leaf (first : SectionPoint) (rest : List SectionPoint)
  | node (enclosure : Envelope) (left right : Profile)

private def Profile.bands : Profile → List Band
  | .leaf first rest => consecutive first rest
  | .node _ l r => l.bands ++ r.bands

private def Profile.covered (b : Envelope) (p : Profile) : Bool :=
  p.bands.all fun e ↦ b.covers e.left && b.covers e.right

private def Profile.valid : Profile → Bool
  | .leaf first rest => (consecutive first rest).all Band.inRange
  | .node b l r => Profile.covered b l && Profile.covered b r && l.valid && r.valid

private theorem Profile.band_inRange {outline : Profile} {e : Band}
    (h : outline.valid = true) (he : e ∈ outline.bands) : e.inRange = true := by
  induction outline with
  | leaf first rest => exact List.all_eq_true.mp h e he
  | node b l r ihl ihr =>
    simp only [Profile.valid, Bool.and_eq_true] at h
    rcases List.mem_append.mp he with he | he
    · exact ihl h.1.2 he
    · exact ihr h.2 he

private def signed {A : Type*} [Neg A] (roof : Bool) (y : A) : A :=
  if roof then -y else y

private structure Rule where
  roof : Bool
  xmin : ℤ
  xmax : ℤ
  q : ℤ
  m : ℤ
  k : ℤ

private def Rule.edge (r : Rule) (p : SectionPoint) : ℤ :=
  if r.roof then -p.high else p.low

private def Rule.envelopeSlope (r : Rule) (b : Envelope) : ℤ :=
  if r.roof then b.roofSlope else b.floorSlope

private def Rule.envelopeOffset (r : Rule) (b : Envelope) : ℤ :=
  if r.roof then b.roofOffset else b.floorOffset

private def Rule.value (r : Rule) (x y : ℝ) : ℝ := r.q * y - (r.m * x + r.k)

private def Rule.checkEnds (lo hi : ℤ) (check : ℤ → Bool) : Bool :=
  if hi < lo then true else check lo && check hi

private theorem Rule.soundEnds {lo hi : ℤ} {check : ℤ → Bool} {f : ℝ → ℝ}
    (h : Rule.checkEnds lo hi check = true)
    (hs : ∀ j : ℤ, check j = true → 0 ≤ f j)
    (hf : ∀ t x y : ℝ, f (mix t x y) = mix t (f x) (f y))
    {x : ℝ} (hx : x ∈ Icc (lo : ℝ) hi) : 0 ≤ f x := by
  have hn : ¬ hi < lo := by
    exact_mod_cast (not_lt_of_ge (hx.1.trans hx.2))
  rw [Rule.checkEnds, ite_eq_right hn, Bool.and_eq_true] at h
  obtain ⟨t, ht, rfl⟩ := exists_mix hx
  rw [hf]
  exact mix_nonneg ht (hs lo h.1) (hs hi h.2)

private def Rule.checkBand (r : Rule) (e : Band) : Bool :=
  Rule.checkEnds (max r.xmin e.left.x) (min r.xmax e.right.x) fun x ↦
    decide (r.q * ((e.right.x - x) * r.edge e.left + (x - e.left.x) * r.edge e.right) ≥
      (r.m * x + r.k) * (e.right.x - e.left.x))

private def Rule.checkEnvelope (r : Rule) (b : Envelope) : Bool :=
  let m := r.q * r.envelopeSlope b - 10000 * r.m
  let k := r.q * r.envelopeOffset b - 10000 * r.k
  Rule.checkEnds (max r.xmin b.xmin) (min r.xmax b.xmax)
    fun x ↦ decide (0 ≤ m * x + k)

private def Rule.check (r : Rule) : Profile → Bool
  | .leaf first rest => (consecutive first rest).all r.checkBand
  | .node b l q => r.checkEnvelope b || (r.check l && r.check q)

private theorem Rule.edge_le {r : Rule} {e : Band} {x y : ℝ} (h : e.contains x y) :
    e.interpolate (r.edge e.left) (r.edge e.right) x ≤ signed r.roof y := by
  cases hr : r.roof
  · simpa [Rule.edge, hr, signed, Band.lower] using h.2.1
  · have heq : e.interpolate (- (e.left.high : ℝ)) (- (e.right.high : ℝ)) x = -e.upper x := by
      simp only [Band.upper, Band.interpolate, div_eq_mul_inv]
      ring
    simpa only [Rule.edge, signed, hr, ite_true, Int.cast_neg, heq] using neg_le_neg h.2.2

private theorem Rule.soundBand {r : Rule} {e : Band} {x y : ℝ}
    (he : e.Valid) (hq : 0 ≤ r.q) (hh : e.contains x y)
    (hx : x ∈ Icc (r.xmin : ℝ) r.xmax) (hc : r.checkBand e = true) :
    0 ≤ r.value x (signed r.roof y) := by
  have hclip : x ∈ Icc ((max r.xmin e.left.x : ℤ) : ℝ) (min r.xmax e.right.x : ℤ) := by
    push_cast
    exact ⟨max_le hx.1 hh.1.1, le_min hx.2 hh.1.2⟩
  have hedge := Rule.soundEnds hc
    (f := fun x ↦ r.value x (e.interpolate (r.edge e.left) (r.edge e.right) x)) ?_ ?_ hclip
  · have hq' : (0 : ℝ) ≤ r.q := by exact_mod_cast hq
    exact hedge.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (r.edge_le hh) hq') _)
  · intro i hi
    simp only [decide_eq_true_eq, ge_iff_le] at hi
    have hi' : ((r.m : ℝ) * i + r.k) * e.width ≤
        r.q * ((e.right.x - (i : ℝ)) * r.edge e.left + (i - (e.left.x : ℝ)) * r.edge e.right) := by
      unfold Band.width
      exact_mod_cast hi
    rw [Rule.value, sub_nonneg, Band.interpolate, ← mul_div_assoc, le_div_iff₀ (e.width_pos he)]
    exact hi'
  · intro t u v
    rw [e.interpolate_affine]
    simp only [Rule.value, mix_real]
    ring

private theorem Rule.soundEnvelope {r : Rule} {b : Envelope} {e : Band} {x y : ℝ}
    (he : e.Valid) (hq : 0 ≤ r.q) (hh : e.contains x y)
    (hx : x ∈ Icc (r.xmin : ℝ) r.xmax) (hc : r.checkEnvelope b = true)
    (hl : b.covers e.left = true) (hr : b.covers e.right = true) :
    0 ≤ r.value x (signed r.roof y) := by
  have hpoint (p : SectionPoint) (hp : b.covers p = true) :
      (b.xmin : ℝ) ≤ p.x ∧ (p.x : ℝ) ≤ b.xmax ∧
      (r.envelopeSlope b : ℝ) * p.x + r.envelopeOffset b ≤ 10000 * r.edge p := by
    simp only [Envelope.covers, decide_eq_true_eq] at hp
    refine ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2.1, ?_⟩
    cases h : r.roof
    · simp only [Rule.envelopeSlope, Rule.envelopeOffset, Rule.edge, h]
      exact_mod_cast hp.2.2.1
    · simp only [Rule.envelopeSlope, Rule.envelopeOffset, Rule.edge, h, ite_true]
      exact_mod_cast hp.2.2.2
  have hu := hpoint e.left hl
  have hv := hpoint e.right hr
  have hclip : x ∈ Icc ((max r.xmin b.xmin : ℤ) : ℝ) (min r.xmax b.xmax : ℤ) := by
    push_cast
    exact ⟨max_le hx.1 (hu.1.trans hh.1.1), le_min hx.2 (hh.1.2.trans hv.2.1)⟩
  let f (x : ℝ) := ((r.envelopeSlope b : ℝ) * x + r.envelopeOffset b) / 10000
  have hf (t a b : ℝ) : f (mix t a b) = mix t (f a) (f b) := by
    simp only [f, mix_real]
    ring
  have hfloor : f x ≤ signed r.roof y := by
    refine le_trans ?_ (r.edge_le hh)
    obtain ⟨t, ht, rfl⟩ := exists_mix hh.1
    rw [e.interpolate_affine, e.interpolate_left he, e.interpolate_right he, hf]
    exact mix_le ht ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hu.2.2]))
      ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hv.2.2]))
  unfold Rule.checkEnvelope at hc
  have h := Rule.soundEnds hc (f := fun x ↦ r.value x (f x)) ?_ ?_ hclip
  · have hq' : (0 : ℝ) ≤ r.q := by exact_mod_cast hq
    exact h.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hfloor hq') _)
  · intro i hi
    simp only [decide_eq_true_eq] at hi
    have hi' : (0 : ℝ) ≤ ((r.q : ℝ) * r.envelopeSlope b - 10000 * r.m) * i +
        ((r.q : ℝ) * r.envelopeOffset b - 10000 * r.k) := by exact_mod_cast hi
    simp only [Rule.value, f]
    linarith only [hi']
  · intro t u v
    rw [hf]
    simp only [Rule.value, mix_real]
    ring

private theorem Rule.sound {r : Rule} {outline : Profile} {e : Band} {x y : ℝ}
    (ho : outline.valid = true) (hc : r.check outline = true)
    (he : e ∈ outline.bands) (hev : e.Valid) (hq : 0 ≤ r.q)
    (hh : e.contains x y) (hx : x ∈ Icc (r.xmin : ℝ) r.xmax) :
    0 ≤ r.value x (signed r.roof y) := by
  induction outline with
  | leaf first rest =>
    exact r.soundBand hev hq hh hx (List.all_eq_true.mp hc e he)
  | node b l q ihl ihq =>
    simp only [Profile.valid, Bool.and_eq_true] at ho
    simp only [Rule.check, Bool.or_eq_true, Bool.and_eq_true] at hc
    have hcover (p : Profile) (hp : Profile.covered b p = true) (hm : e ∈ p.bands)
        (hbox : r.checkEnvelope b = true) : 0 ≤ r.value x (signed r.roof y) := by
      have h := List.all_eq_true.mp hp e hm
      simp only [Bool.and_eq_true] at h
      exact r.soundEnvelope hev hq hh hx hbox h.1 h.2
    rcases List.mem_append.mp he with he | he
    · exact hc.elim (hcover l ho.1.1.1 he) (fun h ↦ ihl ho.1.2 h.1 he)
    · exact hc.elim (hcover q ho.1.1.2 he) (fun h ↦ ihq ho.2 h.2 he)

private structure Pose where
  c : ℤ
  s : ℤ
  a : ℤ
  b : ℤ
  cap : Bool := false

private def Pose.direction (p : Pose) : ℂ := ⟨p.c, p.s⟩

private def Pose.corner (p : Pose) : ℂ := ⟨p.a, p.b⟩

private def Pose.frame (p : Pose) : ℂ × ℂ := (p.direction, star p.direction * p.corner)

private def projection (f : ℂ × ℂ) (z : ℂ) : ℂ := star f.1 * z - f.2

private def Pose.rightWall (p : Pose) : Rule :=
  ⟨true, -3000000000, 3000000000, p.s, p.c, -p.c * p.a - p.s * p.b - 999999000000000000⟩

private def Pose.topWall (p : Pose) : Rule :=
  ⟨true, -3000000000, 3000000000, p.c, -p.s, p.s * p.a - p.c * p.b - 999999000000000000⟩

private def Pose.leftCut (p : Pose) : Rule :=
  ⟨false, -3000000000, p.a, p.c, p.s, p.c * p.b - p.s * p.a⟩

private def Pose.rightCut (p : Pose) : Rule :=
  ⟨false, p.a, 3000000000, p.s, -p.c, p.s * p.b + p.c * p.a⟩

private def Pose.cornerRule (p q : Pose) : Rule :=
  if p.cap then ⟨false, q.a - 1000, p.a + 1000, 1, 0, max p.b q.b + 1000⟩
  else ⟨false, q.a - 1000, p.a + 1000, p.a - q.a, p.b - q.b,
    p.a * q.b - q.a * p.b + 1000 * (p.a - q.a + |p.b - q.b|)⟩

private def Pose.Valid (p : Pose) : Prop :=
  0 ≤ p.c ∧ 0 ≤ p.s ∧ 999999998 ^ 2 ≤ p.c ^ 2 + p.s ^ 2

private def Pose.Adjacent (p q : Pose) : Prop :=
  q.a < p.a ∧ (p.c - q.c) ^ 2 + (p.s - q.s) ^ 2 ≤ 1600000 ^ 2 ∧
    (p.a - q.a) ^ 2 + (p.b - q.b) ^ 2 ≤ 2300000 ^ 2

private def poseCheck (blocks : Profile) (p : Pose) : Bool :=
  decide (0 ≤ p.c ∧ 0 ≤ p.s ∧ 999999998 ^ 2 ≤ p.c ^ 2 + p.s ^ 2) &&
    p.rightWall.check blocks && p.topWall.check blocks &&
    p.leftCut.check blocks && p.rightCut.check blocks

private def pairCheck (blocks : Profile) (p q : Pose) : Bool :=
  decide (q.a < p.a ∧ (p.c - q.c) ^ 2 + (p.s - q.s) ^ 2 ≤ 1600000 ^ 2 ∧
    (p.a - q.a) ^ 2 + (p.b - q.b) ^ 2 ≤ 2300000 ^ 2) && (p.cornerRule q).check blocks

private theorem re_mix (t : ℝ) (z w : ℂ) : (mix t z w).re = mix t z.re w.re := by
  simp [mix, Complex.add_re]

private theorem im_mix (t : ℝ) (z w : ℂ) : (mix t z w).im = mix t z.im w.im := by
  simp [mix, Complex.add_im]

private theorem mix_fst (t : ℝ) (f g : ℂ × ℂ) : (mix t f g).1 = mix t f.1 g.1 := rfl

private theorem mix_snd (t : ℝ) (f g : ℂ × ℂ) : (mix t f g).2 = mix t f.2 g.2 := rfl

private theorem projection_mix (t : ℝ) (f g : ℂ × ℂ) (z : ℂ) :
    projection (mix t f g) z = mix t (projection f z) (projection g z) := by
  apply Complex.ext <;>
    simp only [projection, mix_fst, mix_snd, re_mix, im_mix, mix_real, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im] <;> ring

private theorem projection_frame (p : Pose) (z : ℂ) :
    projection p.frame z = star p.direction * (z - p.corner) := by
  simp [projection, Pose.frame, mul_sub]

private theorem projection_re (p : Pose) (z : ℂ) :
    (projection p.frame z).re = p.c * (z.re - p.a) + p.s * (z.im - p.b) := by
  rw [projection_frame]
  simp [Pose.direction, Pose.corner, Complex.mul_re, Complex.sub_re, Complex.sub_im]

private theorem projection_im (p : Pose) (z : ℂ) :
    (projection p.frame z).im = -p.s * (z.re - p.a) + p.c * (z.im - p.b) := by
  rw [projection_frame]
  simp [Pose.direction, Pose.corner, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem peak {p : Pose} {blocks : Profile} {e : Band} {z : ℂ}
    (hblocks : blocks.valid = true) (hp : poseCheck blocks p = true)
    (he : e ∈ blocks.bands) (hev : e.Valid) (hz : e.contains z.re z.im)
    (hx : z.re ∈ Icc (-3000000000 : ℝ) 3000000000) :
    p.Valid ∧ (projection p.frame z).re ≤ 999999000000000000 ∧
      (projection p.frame z).im ≤ 999999000000000000 ∧
      (0 ≤ (projection p.frame z).re ∨ 0 ≤ (projection p.frame z).im) := by
  simp only [poseCheck, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hv, hr⟩, ht⟩, hl⟩, hright⟩ := hp
  rw [projection_re, projection_im]
  refine ⟨hv, ?_, ?_, ?_⟩
  · have h := Rule.sound hblocks hr he hev hv.2.1 hz (by simpa [Pose.rightWall] using hx)
    simp [Rule.value, Pose.rightWall, signed] at h
    linarith
  · have h := Rule.sound hblocks ht he hev hv.1 hz (by simpa [Pose.topWall] using hx)
    simp [Rule.value, Pose.topWall, signed] at h
    linarith
  · rcases le_or_gt z.re (p.a : ℝ) with h | h
    · right
      have k := Rule.sound hblocks hl he hev hv.1 hz
        ⟨by simpa [Pose.leftCut] using hx.1, h⟩
      simp [Rule.value, Pose.leftCut, signed] at k
      linarith
    · left
      have k := Rule.sound hblocks hright he hev hv.2.1 hz
        ⟨h.le, by simpa [Pose.rightCut] using hx.2⟩
      simp [Rule.value, Pose.rightCut, signed] at k
      linarith

private theorem cornerRule_sound {p q : Pose} {blocks : Profile} {e : Band} {z : ℂ}
    (hblocks : blocks.valid = true) (hpq : pairCheck blocks p q = true)
    (he : e ∈ blocks.bands) (hev : e.Valid) (hz : e.contains z.re z.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : |z.re - mix t (p.a : ℝ) q.a| ≤ 1000) :
    mix t (p.b : ℝ) q.b + 1000 ≤ z.im := by
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq] at hpq
  have hdx : (q.a : ℝ) < p.a := by exact_mod_cast hpq.1.1
  have hax : mix t (p.a : ℝ) q.a ∈ Icc (q.a : ℝ) p.a :=
    mix_mem ht ⟨hdx.le, le_rfl⟩ ⟨le_rfl, hdx.le⟩
  have hb := abs_le.mp hx
  have hl : (q.a : ℝ) - 1000 ≤ z.re := by linarith [hax.1]
  have hr : z.re ≤ (p.a : ℝ) + 1000 := by linarith [hax.2]
  by_cases hcap : p.cap = true
  · have hc := hpq.2
    simp only [Pose.cornerRule, hcap, ite_true] at hc
    have h := Rule.sound hblocks hc he hev (by norm_num) hz
      ⟨by simpa using hl, by simpa using hr⟩
    have hp : mix t (p.b : ℝ) q.b ≤ max (p.b : ℝ) q.b :=
      (mix_le ht (le_max_left ..) (le_max_right ..)).trans_eq (mix_self_real ..)
    simp only [Rule.value, signed, Bool.false_eq_true, ite_false, Int.cast_one, Int.cast_zero,
      Int.cast_add, Int.cast_ofNat, Int.cast_max] at h
    linarith
  · have hc := hpq.2
    simp only [Pose.cornerRule, hcap] at hc
    have hq : 0 ≤ p.a - q.a := sub_nonneg.mpr hpq.1.1.le
    have h := Rule.sound hblocks hc he hev hq hz ⟨by simpa using hl, by simpa using hr⟩
    simp only [Rule.value, signed, Bool.false_eq_true, ite_false,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_abs] at h
    have herr : (p.b - (q.b : ℝ)) * (mix t (p.a : ℝ) q.a - z.re) ≤
        |(p.b : ℝ) - q.b| * 1000 := by
      calc
        _ ≤ |((p.b : ℝ) - q.b) * (mix t (p.a : ℝ) q.a - z.re)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul, abs_sub_comm (mix t (p.a : ℝ) q.a)]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have heq : ((p.a : ℝ) - q.a) * mix t (p.b : ℝ) q.b =
        ((p.b : ℝ) - q.b) * mix t (p.a : ℝ) q.a + (p.a : ℝ) * q.b - (q.a : ℝ) * p.b := by
      simp only [mix_real]
      ring
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hdx)
    nlinarith only [h, herr, heq]

private theorem raw_bounds {blocks : Profile} {e : Band} {x y : ℝ}
    (hc : blocks.valid = true) (he : e ∈ blocks.bands)
    (hev : e.Valid) (hz : e.contains x y) :
    x ∈ Icc (-3000000000 : ℝ) 3000000000 ∧ 0 ≤ y := by
  have hv := Profile.band_inRange hc he
  simp only [Band.inRange, decide_eq_true_eq] at hv
  have h₁ : (-3000000000 : ℝ) ≤ e.left.x := by exact_mod_cast hv.1
  have h₂ : (e.right.x : ℝ) ≤ 3000000000 := by exact_mod_cast hv.2.1
  refine ⟨⟨h₁.trans hz.1.1, hz.1.2.trans h₂⟩, le_trans ?_ hz.2.1⟩
  obtain ⟨t, ht, rfl⟩ := exists_mix hz.1
  rw [Band.lower, e.interpolate_affine, e.interpolate_left hev, e.interpolate_right hev]
  exact mix_nonneg ht (by exact_mod_cast hv.2.2.1) (by exact_mod_cast hv.2.2.2)

private theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem norm_mix_sq (t : ℝ) (z w : ℂ) :
    ‖mix t z w‖ ^ 2 = mix t (‖z‖ ^ 2) (‖w‖ ^ 2) - t * (1 - t) * ‖z - w‖ ^ 2 := by
  simp only [norm_sq, re_mix, im_mix, Complex.sub_re, Complex.sub_im, mix_real]
  ring

private theorem quarter_bound {t : ℝ} (_ : t ∈ Icc (0 : ℝ) 1) : t * (1 - t) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (t - 1 / 2)]

private theorem Pose.norm_lower {p : Pose} (hp : p.Valid) : (999999998 : ℝ) ^ 2 ≤
    ‖p.direction‖ ^ 2 := by
  rw [norm_sq]
  change (999999998 : ℝ) ^ 2 ≤ (p.c : ℝ) ^ 2 + (p.s : ℝ) ^ 2
  exact_mod_cast hp.2.2

private theorem direction_dist {p q : Pose} (h : p.Adjacent q) :
    ‖p.direction - q.direction‖ ^ 2 ≤ (1600000 : ℝ) ^ 2 := by
  rw [norm_sq, Complex.sub_re, Complex.sub_im]
  change ((p.c : ℝ) - q.c) ^ 2 + ((p.s : ℝ) - q.s) ^ 2 ≤ (1600000 : ℝ) ^ 2
  exact_mod_cast h.2.1

private theorem corner_dist {p q : Pose} (h : p.Adjacent q) :
    ‖p.corner - q.corner‖ ^ 2 ≤ (2300000 : ℝ) ^ 2 := by
  rw [norm_sq, Complex.sub_re, Complex.sub_im]
  change ((p.a : ℝ) - q.a) ^ 2 + ((p.b : ℝ) - q.b) ^ 2 ≤ (2300000 : ℝ) ^ 2
  exact_mod_cast h.2.2

private theorem norm_lower_mix {p q : Pose} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p.Valid) (hq : q.Valid) (hpq : p.Adjacent q) :
    999999000 ≤ ‖(mix t p.frame q.frame).1‖ := by
  have hlo := mix_le ht (Pose.norm_lower hp) (Pose.norm_lower hq)
  rw [mix_self_real] at hlo
  have hhi := mul_le_mul (quarter_bound ht) (direction_dist hpq) (sq_nonneg _) (by norm_num)
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  change (999999000 : ℝ) ^ 2 ≤ ‖mix t p.direction q.direction‖ ^ 2
  rw [norm_mix_sq]
  linarith

private def actualCorner (f : ℂ × ℂ) : ℂ := f.2 / star f.1

private theorem projection_corner {f : ℂ × ℂ} (hn : f.1 ≠ 0) (z : ℂ) :
    projection f z = star f.1 * (z - actualCorner f) := by
  have hs : star f.1 ≠ 0 := by simpa
  rw [projection, actualCorner, mul_sub, mul_comm (star f.1) (_ / _), div_mul_cancel₀ _ hs]

private theorem corner_error_identity (p q : Pose) (t : ℝ) (hf : (mix t p.frame q.frame).1 ≠ 0) :
    star (mix t p.frame q.frame).1 *
        (actualCorner (mix t p.frame q.frame) - mix t p.corner q.corner) =
      ((t * (1 - t) : ℝ) : ℂ) * star (p.direction - q.direction) * (p.corner - q.corner) := by
  have hs : star (mix t p.frame q.frame).1 ≠ 0 := by simpa
  rw [actualCorner, mul_sub, mul_comm (star (mix t p.frame q.frame).1) (_ / _),
    div_mul_cancel₀ _ hs]
  apply Complex.ext <;>
    simp only [mix_fst, mix_snd, Pose.frame, re_mix, im_mix, mix_real, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im] <;> ring

private theorem corner_error {p q : Pose} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hpq : p.Adjacent q) (hn : 999999000 ≤ ‖(mix t p.frame q.frame).1‖) :
    ‖actualCorner (mix t p.frame q.frame) - mix t p.corner q.corner‖ ≤ 1000 := by
  have hpos : 0 < ‖(mix t p.frame q.frame).1‖ := by linarith
  have hf : (mix t p.frame q.frame).1 ≠ 0 := norm_pos_iff.mp hpos
  have heq := congrArg norm (corner_error_identity p q t hf)
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] at heq
  rw [abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at heq
  have hr := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (direction_dist hpq)
  have hc := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (corner_dist hpq)
  have hmul : t * (1 - t) * ‖p.direction - q.direction‖ ≤ 1 / 4 * 1600000 :=
    mul_le_mul (quarter_bound ht) hr (norm_nonneg _) (by norm_num)
  have hprod : t * (1 - t) * ‖p.direction - q.direction‖ * ‖p.corner - q.corner‖ ≤
      1 / 4 * 1600000 * 2300000 :=
    mul_le_mul hmul hc (norm_nonneg _) (by norm_num)
  apply le_of_mul_le_mul_left _ hpos
  rw [heq]
  linarith

private theorem mix_assoc_real (t x y a b : ℝ) :
    mix (mix t x y) a b = mix t (mix x a b) (mix y a b) := by
  simp only [mix_real]
  ring

private theorem mix_neg {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : a < 0) (hb : b < 0) :
    mix t a b < 0 := by
  exact ((mix_le ht (le_max_left a b) (le_max_right a b)).trans_eq
    (mix_self_real ..)).trans_lt (max_lt ha hb)

private theorem negative_edge {a b c d t : ℝ}
    (h₀ : 0 ≤ a ∨ 0 ≤ c) (h₁ : 0 ≤ b ∨ 0 ≤ d) (ht : t ∈ Icc (0 : ℝ) 1)
    (hU : mix t a b < 0) (hV : mix t c d < 0) :
    ∃ u ∈ Icc (0 : ℝ) 1, mix u a b = 0 ∧ mix u c d < 0 := by
  have hex : ∃ e ∈ Icc (0 : ℝ) 1, 0 ≤ mix e a b ∧ mix e c d < 0 := by
    by_cases hc : c < 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h₀.resolve_right (not_le_of_gt hc),
        by simpa using hc⟩
    · have hd : d < 0 := lt_of_not_ge fun hd ↦ hV.not_ge (mix_nonneg ht (le_of_not_gt hc) hd)
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using h₁.resolve_right (not_le_of_gt hd),
        by simpa using hd⟩
  obtain ⟨e, he, hUe, hVe⟩ := hex
  obtain ⟨s, hs, hz⟩ := exists_mix (x := 0) ⟨hU.le, hUe⟩
  refine ⟨mix s t e, mix_mem hs ht he, ?_, ?_⟩
  · rw [mix_assoc_real, ← hz]
  · rw [mix_assoc_real]
    exact mix_neg hs hV hVe

-- An interval where both coordinates are negative must cross the corner's vertical line.
private theorem safe_between {a b c d : ℝ} {C S : ℝ → ℝ}
    (hC : Continuous C) (hS : Continuous S)
    (hC₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ C t) (hS₀ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ S t)
    (h₀ : 0 ≤ a ∨ 0 ≤ c) (h₁ : 0 ≤ b ∨ 0 ≤ d)
    (hcorner : ∀ t ∈ Icc (0 : ℝ) 1, C t * mix t a b - S t * mix t c d = 0 →
      0 ≤ mix t a b ∧ 0 ≤ mix t c d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ mix t a b ∨ 0 ≤ mix t c d := by
  by_contra! h
  obtain ⟨u, hu, hUu, hVu⟩ := negative_edge h₀ h₁ ht h.1 h.2
  obtain ⟨v, hv, hVv, hUv⟩ := negative_edge h₀.symm h₁.symm ht h.2 h.1
  let F (s : ℝ) := C (mix s v u) * mix (mix s v u) a b -
    S (mix s v u) * mix (mix s v u) c d
  have hF : Continuous F := by unfold F mix; fun_prop
  have hvsign : F 0 ≤ 0 := by
    simpa [F, hVv] using mul_nonpos_of_nonneg_of_nonpos (hC₀ v hv) hUv.le
  have husign : 0 ≤ F 1 := by
    simpa [F, hUu] using mul_nonneg (hS₀ u hu) (neg_nonneg.mpr hVu.le)
  obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc zero_le_one hF.continuousOn ⟨hvsign, husign⟩
  have hnon := hcorner (mix s v u) (mix_mem hs hv hu) hzero
  have hn : mix s (mix v a b + mix v c d) (mix u a b + mix u c d) < 0 :=
    mix_neg hs (by simpa [hVv] using hUv) (by simpa [hUu] using hVu)
  have heq : mix s (mix v a b + mix v c d) (mix u a b + mix u c d) =
      mix (mix s v u) a b + mix (mix s v u) c d := by
    simp only [mix_real]
    ring
  exact hn.not_ge (heq ▸ add_nonneg hnon.1 hnon.2)

private def PassageAt (f : ℂ × ℂ) (z : ℂ) : Prop :=
  999999000 ≤ ‖f.1‖ ∧ (projection f z).re ≤ 999999000000000000 ∧
    (projection f z).im ≤ 999999000000000000 ∧
    (0 ≤ (projection f z).re ∨ 0 ≤ (projection f z).im)

private theorem peak_passage {p : Pose} {blocks : Profile} {e : Band} {z : ℂ}
    (hblocks : blocks.valid = true) (hp : poseCheck blocks p = true)
    (he : e ∈ blocks.bands) (hev : e.Valid) (hz : e.contains z.re z.im) :
    PassageAt p.frame z := by
  obtain ⟨hv, hp⟩ := peak hblocks hp he hev hz (raw_bounds hblocks he hev hz).1
  refine ⟨?_, hp⟩
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  exact (by norm_num : (999999000 : ℝ) ^ 2 ≤ 999999998 ^ 2).trans (Pose.norm_lower hv)

private theorem between_passage {p q : Pose} {blocks : Profile} {e : Band} {z : ℂ}
    (hblocks : blocks.valid = true)
    (hp : poseCheck blocks p = true) (hq : poseCheck blocks q = true)
    (hpq : pairCheck blocks p q = true)
    (he : e ∈ blocks.bands) (hev : e.Valid) (hz : e.contains z.re z.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : PassageAt (mix t p.frame q.frame) z := by
  have hx := (raw_bounds hblocks he hev hz).1
  obtain ⟨pvalid, pR, pI, pInner⟩ := peak hblocks hp he hev hz hx
  obtain ⟨qvalid, qR, qI, qInner⟩ := peak hblocks hq he hev hz hx
  have hpair : p.Adjacent q := by
    simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq] at hpq
    exact hpq.1
  have hn {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := norm_lower_mix hs pvalid qvalid hpair
  refine ⟨hn ht, ?_, ?_, ?_⟩
  · rw [projection_mix, re_mix]
    exact (mix_le ht pR qR).trans_eq (mix_self_real ..)
  · rw [projection_mix, im_mix]
    exact (mix_le ht pI qI).trans_eq (mix_self_real ..)
  · simp only [projection_mix, re_mix, im_mix]
    let C (s : ℝ) := mix s (p.c : ℝ) q.c
    let S (s : ℝ) := mix s (p.s : ℝ) q.s
    have hC : Continuous C := by unfold C mix; fun_prop
    have hS : Continuous S := by unfold S mix; fun_prop
    refine safe_between hC hS (fun s hs ↦ mix_nonneg hs ?_ ?_)
      (fun s hs ↦ mix_nonneg hs ?_ ?_) pInner qInner ?_ ht
    · exact_mod_cast pvalid.1
    · exact_mod_cast qvalid.1
    · exact_mod_cast pvalid.2.1
    · exact_mod_cast qvalid.2.1
    · intro s hs hzero
      let f := mix s p.frame q.frame
      have hnr : 0 < ‖f.1‖ := by linarith [hn hs]
      have hf : f.1 ≠ 0 := norm_pos_iff.mp hnr
      have hc : f.1.re = C s := by exact re_mix s p.direction q.direction
      have hd : f.1.im = S s := by exact im_mix s p.direction q.direction
      have hcross : f.1.re * (projection f z).re - f.1.im * (projection f z).im = 0 := by
        simpa only [f, hc, hd, projection_mix, re_mix, im_mix] using hzero
      have hcross' : ‖f.1‖ ^ 2 * (z.re - (actualCorner f).re) = 0 := by
        rw [projection_corner hf] at hcross
        simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.sub_re, Complex.sub_im] at hcross
        rw [norm_sq]
        linear_combination hcross
      have hxe := sub_eq_zero.mp ((mul_eq_zero.mp hcross').resolve_left (pow_ne_zero _ hnr.ne'))
      have hclose := corner_error hs hpair (hn hs)
      have hre := (Complex.abs_re_le_norm
        (actualCorner f - mix s p.corner q.corner)).trans hclose
      have him := (Complex.abs_im_le_norm
        (actualCorner f - mix s p.corner q.corner)).trans hclose
      rw [Complex.sub_re, re_mix, ← hxe] at hre
      rw [Complex.sub_im, im_mix] at him
      have hy := cornerRule_sound hblocks hpq he hev hz hs hre
      have hy' : 0 ≤ z.im - (actualCorner f).im := by
        have h := (abs_le.mp him).2
        change (actualCorner f).im - mix s (p.b : ℝ) q.b ≤ 1000 at h
        linarith
      have hre' : 0 ≤ f.1.re := hc ▸ mix_nonneg hs (by exact_mod_cast pvalid.1)
        (by exact_mod_cast qvalid.1)
      have him' : 0 ≤ f.1.im := hd ▸ mix_nonneg hs (by exact_mod_cast pvalid.2.1)
        (by exact_mod_cast qvalid.2.1)
      have hπ := projection_corner hf z
      have hxy : 0 ≤ (projection f z).re ∧ 0 ≤ (projection f z).im := by
        rw [hπ]
        simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.sub_re, Complex.sub_im, hxe, sub_self, mul_zero, zero_add,
          sub_neg_eq_add, add_zero, neg_mul]
        exact ⟨mul_nonneg him' hy', mul_nonneg hre' hy'⟩
      simpa only [f, projection_mix, re_mix, im_mix] using hxy

private def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem clamp_before {t : ℝ} (ht : t ≤ 0) : clamp t = 0 :=
  max_eq_left ((min_le_right ..).trans ht)

private theorem clamp_after {t : ℝ} (ht : 1 ≤ t) : clamp t = 1 := by
  simp [clamp, min_eq_left ht]

private def trace (p : Pose) : List Pose → ℝ → ℂ × ℂ
  | [], _ => p.frame
  | q :: qs, t => mix (clamp t) p.frame q.frame + (trace q qs (t - 1) - q.frame)

private theorem trace_continuous (p : Pose) (ps : List Pose) : Continuous (trace p ps) := by
  induction ps generalizing p with
  | nil => exact continuous_const
  | cons q qs ih =>
    have htail := (ih q).comp (continuous_id.sub continuous_const : Continuous fun t : ℝ ↦ t - 1)
    change Continuous fun t ↦ mix (clamp t) p.frame q.frame + (trace q qs (t - 1) - q.frame)
    unfold mix clamp
    fun_prop

private theorem trace_before (p : Pose) (ps : List Pose) {t : ℝ} (ht : t ≤ 0) :
    trace p ps t = p.frame := by
  induction ps generalizing p t with
  | nil => rfl
  | cons q qs ih =>
    rw [trace, clamp_before ht, mix_zero, ih q (by linarith), sub_self, add_zero]

private def lastPose (p : Pose) : List Pose → Pose
  | [] => p
  | q :: qs => lastPose q qs

private theorem trace_after (p : Pose) (ps : List Pose) {t : ℝ} (ht : (ps.length : ℝ) ≤ t) :
    trace p ps t = (lastPose p ps).frame := by
  induction ps generalizing p t with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    have h1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) qs.length]
    rw [trace, clamp_after h1, mix_one, ih q (by linarith)]
    change _ = (lastPose q qs).frame
    abel

private def checkPairs (blocks : Profile) (p : Pose) : List Pose → Bool
  | [] => true
  | q :: qs => pairCheck blocks p q && checkPairs blocks q qs

private theorem checkPairs_append (blocks : Profile) (p : Pose) (ps qs : List Pose) :
    checkPairs blocks p (ps ++ qs) =
      (checkPairs blocks p ps && checkPairs blocks (lastPose p ps) qs) := by
  induction ps generalizing p with
  | nil => simp [lastPose, checkPairs]
  | cons q rs ih =>
    simp [checkPairs, lastPose, ih, Bool.and_assoc]

private theorem trace_passage {blocks : Profile} {p : Pose} {ps : List Pose}
    (hblocks : blocks.valid = true) (hp : poseCheck blocks p = true)
    (hps : ps.all (poseCheck blocks) = true) (hpair : checkPairs blocks p ps = true)
    {e : Band} {z : ℂ} (he : e ∈ blocks.bands) (hev : e.Valid)
    (hz : e.contains z.re z.im) (t : ℝ) : PassageAt (trace p ps t) z := by
  induction ps generalizing p t with
  | nil => exact peak_passage hblocks hp he hev hz
  | cons q qs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hps
    simp only [checkPairs, Bool.and_eq_true] at hpair
    by_cases ht : t ≤ 1
    · rw [trace, trace_before q qs (by linarith), sub_self, add_zero]
      exact between_passage hblocks hp hps.1 hpair.1 he hev hz (clamp_mem t)
    · have htrace : trace p (q :: qs) t = trace q qs (t - 1) := by
        rw [trace, clamp_after (le_of_not_ge ht), mix_one]
        abel
      rw [htrace]
      exact ih hps.1 hps.2 hpair.2 (t - 1)

-- The turn occupies the middle quarter of the path, with straight travel at either end.
private def motionTime : C(unitInterval, ℝ) :=
  ⟨fun t ↦ 4 * (t : ℝ) - 3 / 2, by fun_prop⟩

private def timedFrame (p : Pose) (ps : List Pose) (t : unitInterval) : ℂ × ℂ :=
  trace p ps ((ps.length : ℝ) * motionTime t)

private theorem continuous_frame (p : Pose) (ps : List Pose) : Continuous (timedFrame p ps) := by
  unfold timedFrame
  exact (trace_continuous p ps).comp (by fun_prop)

private theorem timed_before {p : Pose} {ps : List Pose} {t : unitInterval}
    (ht : motionTime t ≤ 0) :
    timedFrame p ps t = p.frame :=
  trace_before _ _ (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht)

private theorem timed_after {p : Pose} {ps : List Pose} {t : unitInterval}
    (ht : 1 ≤ motionTime t) :
    timedFrame p ps t = (lastPose p ps).frame :=
  trace_after _ _ (le_mul_of_one_le_right (Nat.cast_nonneg _) ht)

private theorem timed_zero (p : Pose) (ps : List Pose) : timedFrame p ps 0 = p.frame :=
  timed_before (by norm_num [motionTime])

private theorem timed_one (p : Pose) (ps : List Pose) :
    timedFrame p ps 1 = (lastPose p ps).frame :=
  timed_after (by norm_num [motionTime])

private def raw (z : ℂ) : ℂ := ⟨scale * z.re, -(scale * z.im)⟩

private def denominator (f : ℂ × ℂ) : ℝ := scale * ‖f.1‖

private theorem denominator_pos {f : ℂ × ℂ} (h : 0 < ‖f.1‖) : 0 < denominator f :=
  mul_pos scale_pos h

private theorem denominator_bound {f : ℂ × ℂ} (h : 999999000 ≤ ‖f.1‖) :
    999999000000000000 ≤ denominator f := by
  exact (by norm_num [scale] : (999999000000000000 : ℝ) = scale * 999999000) ▸
    mul_le_mul_of_nonneg_left h scale_pos.le

private def passage (p : Pose) (ps : List Pose)
    (h : ∀ t, 0 < ‖(timedFrame p ps t).1‖) : Motion where
  rotation := ⟨fun t ↦ ⟨(timedFrame p ps t).1 / (‖(timedFrame p ps t).1‖ : ℂ), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (h t).ne']⟩, by
    have hf := (continuous_frame p ps).fst
    refine Continuous.subtype_mk ?_ _
    exact hf.div (Complex.continuous_ofReal.comp hf.norm) fun t ↦ by exact_mod_cast (h t).ne'⟩
  translation := ⟨fun t ↦
    -star (timedFrame p ps t).2 / (denominator (timedFrame p ps t) : ℂ) +
      ⟨min (motionTime t) 0, 1 + max (motionTime t - 1) 0⟩, by
    have hf := continuous_frame p ps
    have hd : Continuous (fun t ↦ (denominator (timedFrame p ps t) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.mul hf.fst.norm)
    apply Continuous.add ((hf.snd.star.neg).div hd fun t ↦ by
      exact_mod_cast (denominator_pos (h t)).ne')
    change Continuous (fun t ↦ Complex.equivRealProdCLM.symm
      (min (motionTime t) 0, 1 + max (motionTime t - 1) 0))
    fun_prop⟩

private theorem position_projection (p : Pose) (ps : List Pose)
    (h : ∀ t, 0 < ‖(timedFrame p ps t).1‖) (t : unitInterval) (z : ℂ) :
    (passage p ps h).position t z =
      star (projection (timedFrame p ps t) (raw z)) /
        (denominator (timedFrame p ps t) : ℂ) +
          ⟨min (motionTime t) 0, 1 + max (motionTime t - 1) 0⟩ := by
  let f := timedFrame p ps t
  have hraw : star (raw z) = (scale : ℂ) * z := by
    apply Complex.ext <;> simp [raw, Complex.mul_re, Complex.mul_im]
  change f.1 / (‖f.1‖ : ℂ) * z +
    (-star f.2 / (denominator f : ℂ) + _) =
      star (projection f (raw z)) / (denominator f : ℂ) + _
  rw [projection, star_sub, star_mul, star_star, hraw]
  have hs : (scale : ℂ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  have hn : (‖f.1‖ : ℂ) ≠ 0 := by exact_mod_cast (h t).ne'
  simp only [denominator, Complex.ofReal_mul]
  field_simp
  ring

private theorem position_coordinates (p : Pose) (ps : List Pose)
    (h : ∀ t, 0 < ‖(timedFrame p ps t).1‖) (t : unitInterval) (z : ℂ) :
    let f := timedFrame p ps t
    ((passage p ps h).position t z).re =
      (projection f (raw z)).re / denominator f + min (motionTime t) 0 ∧
    ((passage p ps h).position t z).im =
      1 - (projection f (raw z)).im / denominator f + max (motionTime t - 1) 0 := by
  dsimp only
  rw [position_projection, Complex.add_re, Complex.add_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_div]
  exact ⟨trivial, by ring⟩

private def firstPose : Pose := ⟨1000000000, 0, 0, 0, true⟩

private def lastHeading (p : Pose) : Prop := p.c = 0 ∧ p.s = 1000000000 ∧ p.b = 0

private theorem passage_of_checks {blocks : Profile} {ps : List Pose}
    (hblocks : blocks.valid = true) (hlinked : linked (blocks.bands))
    (hnonempty : ∃ e, e ∈ blocks.bands)
    (hp : poseCheck blocks firstPose = true) (hps : ps.all (poseCheck blocks) = true)
    (hpair : checkPairs blocks firstPose ps = true) (hend : lastHeading (lastPose firstPose ps)) :
    CanPass (polygon (blocks.bands)) := by
  have hband {es : List Band} (h : linked es) {e : Band} (he : e ∈ es) : e.Valid := by
    induction es with
    | nil => simp at he
    | cons f fs ih =>
      rcases List.mem_cons.mp he with rfl | he
      · exact h.1
      · exact ih h.2.2 he
  have hall (t : unitInterval) {z : ℂ} (hz : z ∈ polygon (blocks.bands)) :
      PassageAt (timedFrame firstPose ps t) (raw z) ∧ 0 ≤ (raw z).im := by
    obtain ⟨e, he, hm⟩ := mem_polygon.mp hz
    have hv := hband hlinked he
    have hr : e.contains (raw z).re (raw z).im := hm
    exact ⟨trace_passage hblocks hp hps hpair he hv hr _, (raw_bounds hblocks he hv hr).2⟩
  obtain ⟨e, he⟩ := hnonempty
  have hseed := mem_polygon.mpr ⟨e, he, e.mem_left (hband hlinked he)⟩
  have hnorm (t : unitInterval) : 0 < ‖(timedFrame firstPose ps t).1‖ := by
    have h := (hall t hseed).1.1
    linarith
  let m := passage firstPose ps hnorm
  have firstY {z : ℂ} (hz : 0 ≤ (raw z).im) :
      0 ≤ (projection firstPose.frame (raw z)).im := by
    rw [projection_im]
    norm_num [firstPose]
    positivity
  have lastX {z : ℂ} (hz : 0 ≤ (raw z).im) :
      0 ≤ (projection (lastPose firstPose ps).frame (raw z)).re := by
    rw [projection_re, hend.1, hend.2.1, hend.2.2]
    norm_cast
    linarith
  have hpos (t : unitInterval) (z : ℂ) := position_coordinates firstPose ps hnorm t z
  refine ⟨m, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨hd, hX, hY, _⟩, hy⟩ := hall 0 hz
    have hdpos := denominator_pos (hnorm 0)
    have hX' := (div_le_one hdpos).mpr (hX.trans (denominator_bound hd))
    have hY' := (div_le_one hdpos).mpr (hY.trans (denominator_bound hd))
    have hy' : 0 ≤ (projection (timedFrame firstPose ps 0) (raw z)).im /
        denominator (timedFrame firstPose ps 0) := by
      apply div_nonneg _ hdpos.le
      rw [timed_zero]
      exact firstY hy
    obtain ⟨hr, hi⟩ := hpos 0 z
    norm_num [motionTime] at hr hi
    change (m.position 0 z).re ≤ 0 ∧ 0 ≤ (m.position 0 z).im ∧ (m.position 0 z).im ≤ 1
    rw [hr, hi]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨hd, hX, hY, _⟩, hy⟩ := hall 1 hz
    have hdpos := denominator_pos (hnorm 1)
    have hX' := (div_le_one hdpos).mpr (hX.trans (denominator_bound hd))
    have hY' := (div_le_one hdpos).mpr (hY.trans (denominator_bound hd))
    have hx' : 0 ≤ (projection (timedFrame firstPose ps 1) (raw z)).re /
        denominator (timedFrame firstPose ps 1) := by
      apply div_nonneg _ hdpos.le
      rw [timed_one]
      exact lastX hy
    obtain ⟨hr, hi⟩ := hpos 1 z
    norm_num [motionTime] at hr hi
    change 0 ≤ (m.position 1 z).re ∧ (m.position 1 z).re ≤ 1 ∧ 1 ≤ (m.position 1 z).im
    rw [hr, hi]
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro t
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨hd, hX, hY, hcut⟩, hy⟩ := hall t hz
    have hdpos := denominator_pos (hnorm t)
    have hX' := (div_le_one hdpos).mpr (hX.trans (denominator_bound hd))
    have hY' := (div_le_one hdpos).mpr (hY.trans (denominator_bound hd))
    obtain ⟨hr, hi⟩ := hpos t z
    change ((m.position t z).re ≤ 1 ∧ 0 ≤ (m.position t z).im ∧ (m.position t z).im ≤ 1) ∨
      (0 ≤ (m.position t z).re ∧ (m.position t z).re ≤ 1 ∧ 0 ≤ (m.position t z).im)
    rw [hr, hi]
    by_cases ht₀ : motionTime t ≤ 0
    · rw [min_eq_left ht₀, max_eq_right (by linarith : motionTime t - 1 ≤ 0), add_zero]
      have hy' : 0 ≤ (projection (timedFrame firstPose ps t) (raw z)).im /
          denominator (timedFrame firstPose ps t) := by
        apply div_nonneg _ hdpos.le
        rw [timed_before ht₀]
        exact firstY hy
      exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    by_cases ht₁ : 1 ≤ motionTime t
    · rw [min_eq_right (by linarith : 0 ≤ motionTime t), add_zero,
        max_eq_left (sub_nonneg.mpr ht₁)]
      have hx' : 0 ≤ (projection (timedFrame firstPose ps t) (raw z)).re /
          denominator (timedFrame firstPose ps t) := by
        apply div_nonneg _ hdpos.le
        rw [timed_after ht₁]
        exact lastX hy
      exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    rw [min_eq_right (le_of_not_ge ht₀), max_eq_right (sub_nonpos.mpr (le_of_not_ge ht₁)),
      add_zero]
    rcases hcut with h | h
    · have hx' := div_nonneg h hdpos.le
      exact Or.inr ⟨by linarith, by linarith, by linarith⟩
    · have hy' := div_nonneg h hdpos.le
      exact Or.inl ⟨by linarith, by linarith, by linarith⟩

private structure RouteChunk where
  start : Pose
  rest : List Pose

private def RouteChunk.check (blocks : Profile) (c : RouteChunk) : Bool :=
  c.rest.all (poseCheck blocks) && checkPairs blocks c.start c.rest

private def chunkConnect (p : Pose) : List RouteChunk → Prop
  | [] => True
  | c :: cs => p = c.start ∧ chunkConnect (lastPose c.start c.rest) cs

private theorem checks_of_chunks {blocks : Profile} {p : Pose} {cs : List RouteChunk}
    (hc : chunkConnect p cs) (hs : cs.all (RouteChunk.check blocks) = true) :
    (cs.flatMap RouteChunk.rest).all (poseCheck blocks) = true ∧
      checkPairs blocks p (cs.flatMap RouteChunk.rest) = true := by
  induction cs generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨rfl, hc⟩ := hc
    simp only [List.all_cons, RouteChunk.check, Bool.and_eq_true] at hs
    obtain ⟨ha, hb⟩ := ih hc hs.2
    simp [List.flatMap_cons, List.all_append, checkPairs_append, hs.1.1, hs.1.2, ha, hb]

-- Each vertex gives the two endpoints of a vertical section of the polygon.
-- An affine enclosure bounds each group of bands from below and above.
set_option maxHeartbeats 6400000 in
-- Elaborate the complete tree of affine enclosures and trapezoid vertices.
private def outline : Profile :=
  .node ⟨-2227525456, 999998997, 0, 20000, 0, -9999989980000⟩
    (.node ⟨-2227525456, -613763230, 4116, 5510409021704, -6197, -19890767059381⟩
      (.node ⟨-2227525456, -1505745087, 0, 20000, -13761, -34312599419523⟩
        (.node ⟨-2227525456, -2114057800, 0, 20000, -42864, -96560479070320⟩
          (.node ⟨-2227525456, -2208614181, 0, 20000, -94961, -211814165596466⟩
            (.node ⟨-2227525456, -2223191623, 0, 20000, -156840, -349430874451000⟩
              (.node ⟨-2227525456, -2226048014, 0, 20000, -200626, -446915442070608⟩
                (.node ⟨-2227525456, -2226983728, 0, 20000, -229170, -510485212698640⟩
                  (.node ⟨-2227525456, -2227279216, 0, 20000, -242098, -539280227832080⟩
                    (.leaf ⟨-2227525456, 2, 51⟩
                      [
                        ⟨-2227476208, 2, 1242941⟩,
                        ⟨-2227451584, 2, 1860012⟩,
                        ⟨-2227426960, 2, 2461567⟩
                      ])
                    (.node ⟨-2227426960, -2227279216, 0, 20000, -236889, -527677871953232⟩
                      (.leaf ⟨-2227426960, 2, 2461567⟩
                        [⟨-2227377712, 2, 3649950⟩, ⟨-2227353088, 2, 4242629⟩])
                      (.leaf ⟨-2227353088, 2, 4242629⟩
                        [⟨-2227328464, 2, 4815575⟩, ⟨-2227279216, 2, 5961466⟩])))
                  (.node ⟨-2227279216, -2226983728, 0, 20000, -218397, -486491497430384⟩
                    (.leaf ⟨-2227279216, 2, 5961466⟩
                      [
                        ⟨-2227254592, 2, 6527785⟩,
                        ⟨-2227229968, 2, 7080950⟩,
                        ⟨-2227180720, 2, 8187278⟩
                      ])
                    (.node ⟨-2227180720, -2226983728, 0, 20000, -214606, -478048567113744⟩
                      (.leaf ⟨-2227180720, 2, 8187278⟩
                        [⟨-2227131472, 2, 9266534⟩, ⟨-2227082224, 2, 10335935⟩])
                      (.leaf ⟨-2227082224, 2, 10335935⟩
                        [⟨-2227032976, 2, 11379983⟩, ⟨-2226983728, 2, 12414838⟩]))))
                (.node ⟨-2226983728, -2226048014, 0, 20000, -184101, -410119013929995⟩
                  (.node ⟨-2226983728, -2226540495, 0, 20000, -195233, -434906148449471⟩
                    (.leaf ⟨-2226983728, 2, 12414838⟩
                      [
                        ⟨-2226934480, 2, 13428042⟩,
                        ⟨-2226885232, 2, 14430508⟩,
                        ⟨-2226860608, 2, 14930573⟩
                      ])
                    (.node ⟨-2226860608, -2226540495, 0, 20000, -191734, -427114793982458⟩
                      (.leaf ⟨-2226860608, 2, 14930573⟩
                        [⟨-2226835984, 2, 15416593⟩, ⟨-2226737487, 2, 17350865⟩])
                      (.leaf ⟨-2226737487, 2, 17350865⟩
                        [⟨-2226638991, 2, 19235435⟩, ⟨-2226540495, 2, 21068226⟩])))
                  (.node ⟨-2226540495, -2226048014, 0, 20000, -174082, -387812474094828⟩
                    (.leaf ⟨-2226540495, 2, 21068226⟩
                      [
                        ⟨-2226441999, 2, 22856168⟩,
                        ⟨-2226392751, 2, 23738234⟩,
                        ⟨-2226343502, 2, 24605014⟩
                      ])
                    (.node ⟨-2226343502, -2226048014, 0, 20000, -170443, -379711059433930⟩
                      (.leaf ⟨-2226343502, 2, 24605014⟩
                        [⟨-2226294254, 2, 25471777⟩, ⟨-2226245006, 2, 26317676⟩])
                      (.leaf ⟨-2226245006, 2, 26317676⟩
                        [⟨-2226146510, 2, 27996983⟩, ⟨-2226048014, 2, 29641414⟩])))))
              (.node ⟨-2226048014, -2223191623, 0, 20000, -134192, -299032254759904⟩
                (.node ⟨-2226048014, -2224964555, 0, 20000, -150405, -335108813495020⟩
                  (.node ⟨-2226048014, -2225506284, 0, 20000, -157139, -350096374455975⟩
                    (.leaf ⟨-2226048014, 2, 29641414⟩
                      [
                        ⟨-2225949517, 2, 31248621⟩,
                        ⟨-2225900269, 2, 32047116⟩,
                        ⟨-2225851021, 2, 32829125⟩
                      ])
                    (.node ⟨-2225851021, -2225506284, 0, 20000, -154464, -344142539155456⟩
                      (.leaf ⟨-2225851021, 2, 32829125⟩
                        [⟨-2225752525, 2, 34384843⟩, ⟨-2225654029, 2, 35911522⟩])
                      (.leaf ⟨-2225654029, 2, 35911522⟩
                        [⟨-2225555532, 2, 37408547⟩, ⟨-2225506284, 2, 38154085⟩])))
                  (.node ⟨-2225506284, -2224964555, 0, 20000, -143671, -320123069672116⟩
                    (.leaf ⟨-2225506284, 2, 38154085⟩
                      [
                        ⟨-2225457036, 2, 38885606⟩,
                        ⟨-2225358540, 2, 40342694⟩,
                        ⟨-2225260044, 2, 41768635⟩
                      ])
                    (.node ⟨-2225260044, -2224964555, 0, 20000, -141072, -314339815420672⟩
                      (.leaf ⟨-2225260044, 2, 41768635⟩
                        [⟨-2225210796, 2, 42480940⟩, ⟨-2225161547, 2, 43178530⟩])
                      (.leaf ⟨-2225161547, 2, 43178530⟩
                        [⟨-2225063051, 2, 44572069⟩, ⟨-2224964555, 2, 45937147⟩]))))
                (.node ⟨-2224964555, -2223191623, 0, 20000, -124284, -276992398613276⟩
                  (.node ⟨-2224964555, -2224176585, 0, 20000, -131258, -292505080097060⟩
                    (.leaf ⟨-2224964555, 2, 45937147⟩
                      [
                        ⟨-2224866059, 2, 47289317⟩,
                        ⟨-2224767562, 2, 48624608⟩,
                        ⟨-2224570570, 2, 51239622⟩
                      ])
                    (.node ⟨-2224570570, -2224176585, 0, 20000, -127930, -285101997805610⟩
                      (.leaf ⟨-2224570570, 2, 51239622⟩
                        [⟨-2224472074, 2, 52521291⟩, ⟨-2224373577, 2, 53788610⟩])
                      (.leaf ⟨-2224373577, 2, 53788610⟩
                        [⟨-2224275081, 2, 55045049⟩, ⟨-2224176585, 2, 56279860⟩])))
                  (.node ⟨-2224176585, -2223191623, 0, 20000, -118704, -264582907499104⟩
                    (.leaf ⟨-2224176585, 2, 56279860⟩
                      [
                        ⟨-2224078089, 2, 57507740⟩,
                        ⟨-2223979593, 2, 58716568⟩,
                        ⟨-2223881097, 2, 59915420⟩
                      ])
                    (.node ⟨-2223881097, -2223191623, 0, 20000, -116848, -260455913433584⟩
                      (.leaf ⟨-2223881097, 2, 59915420⟩
                        [⟨-2223782601, 2, 61101763⟩, ⟨-2223585608, 2, 63438231⟩])
                      (.leaf ⟨-2223585608, 2, 63438231⟩
                        [⟨-2223388616, 2, 65727823⟩, ⟨-2223191623, 2, 67971790⟩]))))))
            (.node ⟨-2223191623, -2208614181, 0, 20000, -76565, -170989197116205⟩
              (.node ⟨-2223191623, -2217872827, 0, 20000, -93412, -208373997180168⟩
                (.node ⟨-2223191623, -2220532226, 0, 20000, -101457, -226244889846276⟩
                  (.node ⟨-2223191623, -2221812676, 0, 20000, -106388, -237202707436648⟩
                    (.leaf ⟨-2223191623, 2, 67971790⟩
                      [
                        ⟨-2222994631, 2, 70174978⟩,
                        ⟨-2222797638, 2, 72339424⟩,
                        ⟨-2222600646, 2, 74466991⟩
                      ])
                    (.node ⟨-2222600646, -2221812676, 0, 20000, -103749, -231337903272089⟩
                      (.leaf ⟨-2222600646, 2, 74466991⟩
                        [⟨-2222403653, 2, 76559460⟩, ⟨-2222206661, 2, 78618440⟩])
                      (.leaf ⟨-2222206661, 2, 78618440⟩
                        [⟨-2222009668, 2, 80645496⟩, ⟨-2221812676, 2, 82642093⟩])))
                  (.node ⟨-2221812676, -2220532226, 0, 20000, -96147, -214448394057606⟩
                    (.leaf ⟨-2221812676, 2, 82642093⟩
                      [
                        ⟨-2221615683, 2, 84609561⟩,
                        ⟨-2221418691, 2, 86548648⟩,
                        ⟨-2221221698, 2, 88459146⟩
                      ])
                    (.node ⟨-2221221698, -2220532226, 0, 20000, -94189, -210099580313946⟩
                      (.leaf ⟨-2221221698, 2, 88459146⟩
                        [⟨-2221024706, 2, 90343849⟩, ⟨-2220827714, 2, 92203876⟩])
                      (.leaf ⟨-2220827714, 2, 92203876⟩
                        [⟨-2220630722, 2, 94040260⟩, ⟨-2220532226, 2, 94953183⟩]))))
                (.node ⟨-2220532226, -2217872827, 0, 20000, -85367, -190513816951058⟩
                  (.node ⟨-2220532226, -2219251774, 0, 20000, -88577, -197638691743904⟩
                    (.leaf ⟨-2220532226, 2, 94953183⟩
                      [
                        ⟨-2220433729, 2, 95853972⟩,
                        ⟨-2220236737, 2, 97645924⟩,
                        ⟨-2220039744, 2, 99417008⟩
                      ])
                    (.node ⟨-2220039744, -2219251774, 0, 20000, -87288, -194777398691592⟩
                      (.leaf ⟨-2220039744, 2, 99417008⟩
                        [⟨-2219842752, 2, 101168030⟩, ⟨-2219645759, 2, 102895968⟩])
                      (.leaf ⟨-2219645759, 2, 102895968⟩
                        [⟨-2219448767, 2, 104604488⟩, ⟨-2219251774, 2, 106295076⟩])))
                  (.node ⟨-2219251774, -2217872827, 0, 20000, -82386, -183899225311642⟩
                    (.leaf ⟨-2219251774, 2, 106295076⟩
                      [
                        ⟨-2219054782, 2, 107968419⟩,
                        ⟨-2218857789, 2, 109625158⟩,
                        ⟨-2218660797, 2, 111263689⟩
                      ])
                    (.node ⟨-2218660797, -2217872827, 0, 20000, -81119, -181088469472628⟩
                      (.leaf ⟨-2218660797, 2, 111263689⟩
                        [⟨-2218463804, 2, 112883492⟩, ⟨-2218266812, 2, 114488395⟩])
                      (.leaf ⟨-2218266812, 2, 114488395⟩
                        [⟨-2218069819, 2, 116078950⟩, ⟨-2217872827, 2, 117655631⟩])))))
              (.node ⟨-2217872827, -2208614181, 0, 20000, -66887, -149548195268695⟩
                (.node ⟨-2217872827, -2214129970, 0, 20000, -73422, -164022501627268⟩
                  (.node ⟨-2217872827, -2216296887, 0, 20000, -76739, -171374969881323⟩
                    (.leaf ⟨-2217872827, 2, 117655631⟩
                      [
                        ⟨-2217675834, 2, 119213454⟩,
                        ⟨-2217478842, 2, 120757796⟩,
                        ⟨-2217281849, 2, 122289668⟩
                      ])
                    (.node ⟨-2217281849, -2216296887, 0, 20000, -75734, -169146902982176⟩
                      (.leaf ⟨-2217281849, 2, 122289668⟩
                        [⟨-2217084857, 2, 123809504⟩, ⟨-2216887864, 2, 125311749⟩])
                      (.leaf ⟨-2216887864, 2, 125311749⟩
                        [⟨-2216493879, 2, 128281921⟩, ⟨-2216296887, 2, 129749226⟩])))
                  (.node ⟨-2216296887, -2214129970, 0, 20000, -71009, -158676119436388⟩
                    (.leaf ⟨-2216296887, 2, 129749226⟩
                      [
                        ⟨-2216099894, 2, 131201521⟩,
                        ⟨-2215705909, 2, 134077012⟩,
                        ⟨-2215311924, 2, 136902859⟩
                      ])
                    (.node ⟨-2215311924, -2214129970, 0, 20000, -69659, -155685857792801⟩
                      (.leaf ⟨-2215311924, 2, 136902859⟩
                        [⟨-2215114932, 2, 138302323⟩, ⟨-2214917939, 2, 139688908⟩])
                      (.leaf ⟨-2214917939, 2, 139688908⟩
                        [⟨-2214523955, 2, 142433287⟩, ⟨-2214129970, 2, 145136289⟩]))))
                (.node ⟨-2214129970, -2208614181, 0, 20000, -62453, -139737645892428⟩
                  (.node ⟨-2214129970, -2211766060, 0, 20000, -65486, -146447393740290⟩
                    (.leaf ⟨-2214129970, 2, 145136289⟩
                      [
                        ⟨-2213735985, 2, 147803644⟩,
                        ⟨-2213342000, 2, 150434639⟩,
                        ⟨-2212948015, 2, 153028003⟩
                      ])
                    (.node ⟨-2212948015, -2211766060, 0, 20000, -64204, -143610716719180⟩
                      (.leaf ⟨-2212948015, 2, 153028003⟩
                        [⟨-2212751023, 2, 154315149⟩, ⟨-2212554030, 2, 155589256⟩])
                      (.leaf ⟨-2212554030, 2, 155589256⟩
                        [⟨-2212160045, 2, 158119319⟩, ⟨-2211766060, 2, 160616643⟩])))
                  (.node ⟨-2211766060, -2208614181, 0, 20000, -60178, -134707959551538⟩
                    (.node ⟨-2211766060, -2210190121, 0, 20000, -61533, -137703317073503⟩
                      (.leaf ⟨-2211766060, 2, 160616643⟩
                        [⟨-2211372076, 2, 163082563⟩, ⟨-2210978091, 2, 165520220⟩])
                      (.leaf ⟨-2210978091, 2, 165520220⟩
                        [⟨-2210584106, 2, 167930397⟩, ⟨-2210190121, 2, 170313845⟩]))
                    (.node ⟨-2210190121, -2208614181, 0, 20000, -58822, -131711435356122⟩
                      (.leaf ⟨-2210190121, 2, 170313845⟩
                        [⟨-2209796136, 2, 172669097⟩, ⟨-2209402151, 2, 174998203⟩])
                      (.leaf ⟨-2209402151, 2, 174998203⟩
                        [⟨-2209008166, 2, 177302933⟩, ⟨-2208614181, 2, 179583914⟩])))))))
          (.node ⟨-2208614181, -2114057800, 0, 20000, -32445, -73808897042905⟩
            (.node ⟨-2208614181, -2176307418, 0, 20000, -43262, -97433699054950⟩
              (.node ⟨-2208614181, -2197582604, 0, 20000, -50971, -114387393888067⟩
                (.node ⟨-2208614181, -2203098392, 0, 20000, -53915, -120878040423605⟩
                  (.node ⟨-2208614181, -2205856287, 0, 20000, -55644, -124693262549188⟩
                    (.leaf ⟨-2208614181, 2, 179583914⟩
                      [
                        ⟨-2208220197, 2, 181841749⟩,
                        ⟨-2207826212, 2, 184077046⟩,
                        ⟨-2207432227, 2, 186290371⟩
                      ])
                    (.node ⟨-2207432227, -2205856287, 0, 20000, -54821, -122876956032997⟩
                      (.leaf ⟨-2207432227, 2, 186290371⟩
                        [⟨-2207038242, 2, 188481695⟩, ⟨-2206644257, 2, 190651122⟩])
                      (.leaf ⟨-2206644257, 2, 190651122⟩
                        [⟨-2206250272, 2, 192800353⟩, ⟨-2205856287, 2, 194929871⟩])))
                  (.node ⟨-2205856287, -2203098392, 0, 20000, -52186, -117065182689752⟩
                    (.leaf ⟨-2205856287, 2, 194929871⟩
                      [
                        ⟨-2205462302, 2, 197040150⟩,
                        ⟨-2205068317, 2, 199131646⟩,
                        ⟨-2204674332, 2, 201204800⟩
                      ])
                    (.node ⟨-2204674332, -2203098392, 0, 20000, -51509, -115572960300258⟩
                      (.leaf ⟨-2204674332, 2, 201204800⟩
                        [⟨-2204280347, 2, 203260031⟩, ⟨-2203886362, 2, 205297768⟩])
                      (.leaf ⟨-2203886362, 2, 205297768⟩
                        [⟨-2203492377, 2, 207318394⟩, ⟨-2203098392, 2, 209322311⟩]))))
                (.node ⟨-2203098392, -2197582604, 0, 20000, -48027, -107904871007446⟩
                  (.node ⟨-2203098392, -2200340498, 0, 20000, -49275, -110651807002450⟩
                    (.leaf ⟨-2203098392, 2, 209322311⟩
                      [
                        ⟨-2202704407, 2, 211309887⟩,
                        ⟨-2202310422, 2, 213281481⟩,
                        ⟨-2201916438, 2, 215237452⟩
                      ])
                    (.node ⟨-2201916438, -2200340498, 0, 20000, -48697, -109379391826196⟩
                      (.leaf ⟨-2201916438, 2, 215237452⟩
                        [⟨-2201522453, 2, 217178141⟩, ⟨-2201128468, 2, 219103882⟩])
                      (.leaf ⟨-2201128468, 2, 219103882⟩
                        [⟨-2200734483, 2, 221014996⟩, ⟨-2200340498, 2, 222911791⟩])))
                  (.node ⟨-2200340498, -2197582604, 0, 20000, -46779, -105159629992997⟩
                    (.leaf ⟨-2200340498, 2, 222911791⟩
                      [
                        ⟨-2199946513, 2, 224794575⟩,
                        ⟨-2199552528, 2, 226663627⟩,
                        ⟨-2199158543, 2, 228519251⟩
                      ])
                    (.node ⟨-2199158543, -2197582604, 0, 20000, -46281, -104064701445294⟩
                      (.leaf ⟨-2199158543, 2, 228519251⟩
                        [⟨-2198764559, 2, 230361712⟩, ⟨-2198370574, 2, 232191291⟩])
                      (.leaf ⟨-2198370574, 2, 232191291⟩
                        [⟨-2197976589, 2, 234008232⟩, ⟨-2197582604, 2, 235812809⟩])))))
              (.node ⟨-2197582604, -2176307418, 0, 20000, -39265, -88675754977940⟩
                (.node ⟨-2197582604, -2187338996, 0, 20000, -42149, -94992334252965⟩
                  (.node ⟨-2197582604, -2192854785, 0, 20000, -43904, -98842762685280⟩
                    (.leaf ⟨-2197582604, 2, 235812809⟩
                      [
                        ⟨-2197188619, 2, 237605255⟩,
                        ⟨-2196794634, 2, 239385277⟩,
                        ⟨-2196006664, 2, 242909208⟩
                      ])
                    (.node ⟨-2196006664, -2192854785, 0, 20000, -43341, -97607059082225⟩
                      (.leaf ⟨-2196006664, 2, 242909208⟩
                        [⟨-2195218695, 2, 246388110⟩, ⟨-2194430725, 2, 249823703⟩])
                      (.leaf ⟨-2194430725, 2, 249823703⟩
                        [⟨-2193642755, 2, 253217602⟩, ⟨-2192854785, 2, 256569792⟩])))
                  (.node ⟨-2192854785, -2187338996, 0, 20000, -40645, -91696437604375⟩
                    (.leaf ⟨-2192854785, 2, 256569792⟩
                      [
                        ⟨-2192066815, 2, 259881375⟩,
                        ⟨-2191278845, 2, 263155535⟩,
                        ⟨-2190490875, 2, 266393599⟩
                      ])
                    (.node ⟨-2190490875, -2187338996, 0, 20000, -39961, -90198815997496⟩
                      (.leaf ⟨-2190490875, 2, 266393599⟩
                        [⟨-2189702905, 2, 269593089⟩, ⟨-2188914936, 2, 272758624⟩])
                      (.leaf ⟨-2188914936, 2, 272758624⟩
                        [⟨-2188126966, 2, 275891594⟩, ⟨-2187338996, 2, 278988930⟩]))))
                (.node ⟨-2187338996, -2176307418, 0, 20000, -36586, -82822451011302⟩
                  (.node ⟨-2187338996, -2181823207, 0, 20000, -37778, -85424942858908⟩
                    (.leaf ⟨-2187338996, 2, 278988930⟩
                      [
                        ⟨-2186551026, 2, 282055584⟩,
                        ⟨-2185763056, 2, 285091427⟩,
                        ⟨-2184975086, 2, 288095406⟩
                      ])
                    (.node ⟨-2184975086, -2181823207, 0, 20000, -37220, -84206288294120⟩
                      (.leaf ⟨-2184975086, 2, 288095406⟩
                        [⟨-2184187116, 2, 291071752⟩, ⟨-2183399146, 2, 294017208⟩])
                      (.leaf ⟨-2183399146, 2, 294017208⟩
                        [⟨-2182611177, 2, 296935950⟩, ⟨-2181823207, 2, 299826716⟩])))
                  (.node ⟨-2181823207, -2176307418, 0, 20000, -35394, -80223198608018⟩
                    (.leaf ⟨-2181823207, 2, 299826716⟩
                      [
                        ⟨-2181035237, 2, 302690868⟩,
                        ⟨-2180247267, 2, 305529270⟩,
                        ⟨-2179459297, 2, 308341625⟩
                      ])
                    (.node ⟨-2179459297, -2176307418, 0, 20000, -34925, -79201506413225⟩
                      (.leaf ⟨-2179459297, 2, 308341625⟩
                        [⟨-2178671327, 2, 311129861⟩, ⟨-2177883357, 2, 313893017⟩])
                      (.leaf ⟨-2177883357, 2, 313893017⟩
                        [⟨-2177095387, 2, 316633134⟩, ⟨-2176307418, 2, 319349521⟩]))))))
            (.node ⟨-2176307418, -2114057800, 0, 20000, -26831, -61680885229063⟩
              (.node ⟨-2176307418, -2154244262, 0, 20000, -30957, -70582454396170⟩
                (.node ⟨-2176307418, -2165275840, 0, 20000, -32498, -73923948999242⟩
                  (.node ⟨-2176307418, -2170791629, 0, 20000, -33371, -75820317865468⟩
                    (.leaf ⟨-2176307418, 2, 319349521⟩
                      [
                        ⟨-2175519448, 2, 322043455⟩,
                        ⟨-2174731478, 2, 324715336⟩,
                        ⟨-2173943508, 2, 327364906⟩
                      ])
                    (.node ⟨-2173943508, -2170791629, 0, 20000, -32969, -74946799472361⟩
                      (.leaf ⟨-2173943508, 2, 327364906⟩
                        [⟨-2173155539, 2, 329994393⟩, ⟨-2172367569, 2, 332601309⟩])
                      (.leaf ⟨-2172367569, 2, 332601309⟩
                        [⟨-2171579599, 2, 335189612⟩, ⟨-2170791629, 2, 337756264⟩])))
                  (.node ⟨-2170791629, -2165275840, 0, 20000, -31626, -72032116802720⟩
                    (.leaf ⟨-2170791629, 2, 337756264⟩
                      [
                        ⟨-2170003660, 2, 340304186⟩,
                        ⟨-2169215690, 2, 342833141⟩,
                        ⟨-2168427720, 2, 345342173⟩
                      ])
                    (.node ⟨-2168427720, -2165275840, 0, 20000, -31278, -71277856594840⟩
                      (.leaf ⟨-2168427720, 2, 345342173⟩
                        [⟨-2167639750, 2, 347834121⟩, ⟨-2166851780, 2, 350306662⟩])
                      (.leaf ⟨-2166851780, 2, 350306662⟩
                        [⟨-2166063810, 2, 352761703⟩, ⟨-2165275840, 2, 355200467⟩]))))
                (.node ⟨-2165275840, -2154244262, 0, 20000, -29416, -67249491500216⟩
                  (.node ⟨-2165275840, -2159760051, 0, 20000, -30093, -68712625779583⟩
                    (.leaf ⟨-2165275840, 2, 355200467⟩
                      [
                        ⟨-2164487870, 2, 357620011⟩,
                        ⟨-2163699901, 2, 360023700⟩,
                        ⟨-2162911931, 2, 362411704⟩
                      ])
                    (.node ⟨-2162911931, -2159760051, 0, 20000, -29783, -68042433139953⟩
                      (.leaf ⟨-2162911931, 2, 362411704⟩
                        [⟨-2162123961, 2, 364781535⟩, ⟨-2161335991, 2, 367136332⟩])
                      (.leaf ⟨-2161335991, 2, 367136332⟩
                        [⟨-2160548021, 2, 369476299⟩, ⟨-2159760051, 2, 371798984⟩])))
                  (.node ⟨-2159760051, -2154244262, 0, 20000, -28739, -65788202954938⟩
                    (.leaf ⟨-2159760051, 2, 371798984⟩
                      [
                        ⟨-2158972081, 2, 374107170⟩,
                        ⟨-2158184111, 2, 376401172⟩,
                        ⟨-2157396142, 2, 378679523⟩
                      ])
                    (.node ⟨-2157396142, -2154244262, 0, 20000, -28464, -65195199599728⟩
                      (.leaf ⟨-2157396142, 2, 378679523⟩
                        [⟨-2156608172, 2, 380943220⟩, ⟨-2155820202, 2, 383193337⟩])
                      (.leaf ⟨-2155820202, 2, 383193337⟩
                        [⟨-2155032232, 2, 385429812⟩, ⟨-2154244262, 2, 387650999⟩])))))
              (.node ⟨-2154244262, -2114057800, 0, 20000, -24566, -56829608453056⟩
                (.node ⟨-2154244262, -2137696896, 0, 20000, -26467, -60899342003398⟩
                  (.node ⟨-2154244262, -2148728473, 0, 20000, -27529, -63181479840208⟩
                    (.leaf ⟨-2154244262, 2, 387650999⟩
                      [
                        ⟨-2153456292, 2, 389859179⟩,
                        ⟨-2152668322, 2, 392054508⟩,
                        ⟨-2151880352, 2, 394236563⟩
                      ])
                    (.node ⟨-2151880352, -2148728473, 0, 20000, -27281, -62648058021053⟩
                      (.leaf ⟨-2151880352, 2, 394236563⟩
                        [⟨-2151092383, 2, 396404609⟩, ⟨-2150304413, 2, 398560333⟩])
                      (.leaf ⟨-2150304413, 2, 398560333⟩
                        [⟨-2149516443, 2, 400703879⟩, ⟨-2148728473, 2, 402835157⟩])))
                  (.node ⟨-2148728473, -2137696896, 0, 20000, -25936, -59760466238080⟩
                    (.leaf ⟨-2148728473, 2, 402835157⟩
                      [
                        ⟨-2147152534, 2, 407059019⟩,
                        ⟨-2145576594, 2, 411236629⟩,
                        ⟨-2144000655, 2, 415366525⟩
                      ])
                    (.node ⟨-2144000655, -2137696896, 0, 20000, -25510, -58847984600250⟩
                      (.leaf ⟨-2144000655, 2, 415366525⟩
                        [⟨-2142424715, 2, 419451732⟩, ⟨-2140848775, 2, 423493235⟩])
                      (.leaf ⟨-2140848775, 2, 423493235⟩
                        [⟨-2139272835, 2, 427490675⟩, ⟨-2137696896, 2, 431447163⟩]))))
                (.node ⟨-2137696896, -2114057800, 0, 20000, -23235, -53993553210495⟩
                  (.node ⟨-2137696896, -2126665317, 0, 20000, -24114, -55865158538664⟩
                    (.leaf ⟨-2137696896, 2, 431447163⟩
                      [
                        ⟨-2136120956, 2, 435362654⟩,
                        ⟨-2134545016, 2, 439237559⟩,
                        ⟨-2132969076, 2, 443074224⟩
                      ])
                    (.node ⟨-2132969076, -2126665317, 0, 20000, -23754, -55098016877538⟩
                      (.leaf ⟨-2132969076, 2, 443074224⟩
                        [⟨-2131393137, 2, 446873298⟩, ⟨-2129817197, 2, 450633918⟩])
                      (.leaf ⟨-2129817197, 2, 450633918⟩
                        [⟨-2128241257, 2, 454358731⟩, ⟨-2126665317, 2, 458048457⟩])))
                  (.node ⟨-2126665317, -2114057800, 0, 20000, -22466, -52360701504494⟩
                    (.node ⟨-2126665317, -2120361559, 0, 20000, -22871, -53220114110498⟩
                      (.leaf ⟨-2126665317, 2, 458048457⟩
                        [⟨-2125089378, 2, 461703686⟩, ⟨-2123513438, 2, 465323827⟩])
                      (.leaf ⟨-2123513438, 2, 465323827⟩
                        [⟨-2121937499, 2, 468911010⟩, ⟨-2120361559, 2, 472465872⟩]))
                    (.node ⟨-2120361559, -2114057800, 0, 20000, -22060, -51500456060800⟩
                      (.leaf ⟨-2120361559, 2, 472465872⟩
                        [⟨-2118785620, 2, 475989019⟩, ⟨-2117209680, 2, 479481052⟩])
                      (.leaf ⟨-2117209680, 2, 479481052⟩
                        [⟨-2115633740, 2, 482941688⟩, ⟨-2114057800, 2, 486372269⟩]))))))))
        (.node ⟨-2114057800, -1505745087, 0, 20000, -8332, -23771112458396⟩
          (.node ⟨-2114057800, -1865059333, 0, 20000, -13525, -33839145634600⟩
            (.node ⟨-2114057800, -2025805178, 0, 20000, -17723, -42407095888787⟩
              (.node ⟨-2114057800, -2069931490, 0, 20000, -19437, -45977484150082⟩
                (.node ⟨-2114057800, -2091994646, 0, 20000, -20471, -48146979141033⟩
                  (.node ⟨-2114057800, -2103026223, 0, 20000, -21049, -49364186851118⟩
                    (.leaf ⟨-2114057800, 2, 486372269⟩
                      [
                        ⟨-2112481861, 2, 489773497⟩,
                        ⟨-2110905921, 2, 493145908⟩,
                        ⟨-2109329982, 2, 496490006⟩
                      ])
                    (.node ⟨-2109329982, -2103026223, 0, 20000, -20786, -48809970498958⟩
                      (.leaf ⟨-2109329982, 2, 496490006⟩
                        [⟨-2107754042, 2, 499806291⟩, ⟨-2106178103, 2, 503095245⟩])
                      (.leaf ⟨-2106178103, 2, 503095245⟩
                        [⟨-2104602163, 2, 506357345⟩, ⟨-2103026223, 2, 509592933⟩])))
                  (.node ⟨-2103026223, -2091994646, 0, 20000, -19893, -46932899970772⟩
                    (.leaf ⟨-2103026223, 2, 509592933⟩
                      [
                        ⟨-2101450283, 2, 512802272⟩,
                        ⟨-2099874344, 2, 515986147⟩,
                        ⟨-2098298404, 2, 519144982⟩
                      ])
                    (.node ⟨-2098298404, -2091994646, 0, 20000, -19660, -46444472161500⟩
                      (.leaf ⟨-2098298404, 2, 519144982⟩
                        [⟨-2096722465, 2, 522279184⟩, ⟨-2095146525, 2, 525389148⟩])
                      (.leaf ⟨-2095146525, 2, 525389148⟩
                        [⟨-2093570586, 2, 528475267⟩, ⟨-2091994646, 2, 531537916⟩]))))
                (.node ⟨-2091994646, -2069931490, 0, 20000, -18403, -43819453900404⟩
                  (.node ⟨-2091994646, -2080963068, 0, 20000, -18865, -44782175421355⟩
                    (.leaf ⟨-2091994646, 2, 531537916⟩
                      [
                        ⟨-2090418706, 2, 534577462⟩,
                        ⟨-2088842766, 2, 537594267⟩,
                        ⟨-2087266827, 2, 540588673⟩
                      ])
                    (.node ⟨-2087266827, -2080963068, 0, 20000, -18656, -44346365101232⟩
                      (.leaf ⟨-2087266827, 2, 540588673⟩
                        [⟨-2085690887, 2, 543561028⟩, ⟨-2084114947, 2, 546511665⟩])
                      (.leaf ⟨-2084114947, 2, 546511665⟩
                        [⟨-2082539007, 2, 549440902⟩, ⟨-2080963068, 2, 552349056⟩])))
                  (.node ⟨-2080963068, -2069931490, 0, 20000, -17940, -42857161199120⟩
                    (.leaf ⟨-2080963068, 2, 552349056⟩
                      [
                        ⟨-2079387128, 2, 555236439⟩,
                        ⟨-2077811188, 2, 558103351⟩,
                        ⟨-2076235248, 2, 560950085⟩
                      ])
                    (.node ⟨-2076235248, -2069931490, 0, 20000, -17751, -42465142223119⟩
                      (.leaf ⟨-2076235248, 2, 560950085⟩
                        [⟨-2074659309, 2, 563776920⟩, ⟨-2073083369, 2, 566583934⟩])
                      (.leaf ⟨-2073083369, 2, 566583934⟩
                        [⟨-2071507430, 2, 569371449⟩, ⟨-2069931490, 2, 572139866⟩])))))
              (.node ⟨-2069931490, -2025805178, 0, 20000, -16010, -38876613637340⟩
                (.node ⟨-2069931490, -2047868334, 0, 20000, -16718, -40330740528816⟩
                  (.node ⟨-2069931490, -2058899912, 0, 20000, -17101, -41120378977771⟩
                    (.leaf ⟨-2069931490, 2, 572139866⟩
                      [
                        ⟨-2068355551, 2, 574889442⟩,
                        ⟨-2066779611, 2, 577620439⟩,
                        ⟨-2065203671, 2, 580333100⟩
                      ])
                    (.node ⟨-2065203671, -2058899912, 0, 20000, -16930, -40767580688560⟩
                      (.leaf ⟨-2065203671, 2, 580333100⟩
                        [⟨-2063627731, 2, 583027670⟩, ⟨-2062051792, 2, 585704385⟩])
                      (.leaf ⟨-2062051792, 2, 585704385⟩
                        [⟨-2060475852, 2, 588363481⟩, ⟨-2058899912, 2, 591005180⟩])))
                  (.node ⟨-2058899912, -2047868334, 0, 20000, -16334, -39541115347062⟩
                    (.leaf ⟨-2058899912, 2, 591005180⟩
                      [
                        ⟨-2057323972, 2, 593629663⟩,
                        ⟨-2055748033, 2, 596236629⟩,
                        ⟨-2054172093, 2, 598826838⟩
                      ])
                    (.node ⟨-2054172093, -2047868334, 0, 20000, -16177, -39218932015701⟩
                      (.leaf ⟨-2054172093, 2, 598826838⟩
                        [⟨-2052596153, 2, 601400492⟩, ⟨-2051020213, 2, 603957803⟩])
                      (.leaf ⟨-2051020213, 2, 603957803⟩
                        [⟨-2049444274, 2, 606498959⟩, ⟨-2047868334, 2, 609024161⟩]))))
                (.node ⟨-2047868334, -2025805178, 0, 20000, -15301, -37428287858857⟩
                  (.node ⟨-2047868334, -2036836757, 0, 20000, -15629, -38097288364564⟩
                    (.leaf ⟨-2047868334, 2, 609024161⟩
                      [
                        ⟨-2046292395, 2, 611533594⟩,
                        ⟨-2044716455, 2, 614026800⟩,
                        ⟨-2043140516, 2, 616504524⟩
                      ])
                    (.node ⟨-2043140516, -2036836757, 0, 20000, -15483, -37799288721188⟩
                      (.leaf ⟨-2043140516, 2, 616504524⟩
                        [⟨-2041564576, 2, 618967024⟩, ⟨-2039988636, 2, 621414467⟩])
                      (.leaf ⟨-2039988636, 2, 621414467⟩
                        [⟨-2038412696, 2, 623847024⟩, ⟨-2036836757, 2, 626264864⟩])))
                  (.node ⟨-2036836757, -2025805178, 0, 20000, -14974, -36763092682638⟩
                    (.leaf ⟨-2036836757, 2, 626264864⟩
                      [
                        ⟨-2035260817, 2, 628667406⟩,
                        ⟨-2033684877, 2, 631055497⟩,
                        ⟨-2032108937, 2, 633429346⟩
                      ])
                    (.node ⟨-2032108937, -2025805178, 0, 20000, -14840, -36491071990720⟩
                      (.leaf ⟨-2032108937, 2, 633429346⟩
                        [⟨-2030532998, 2, 635789104⟩, ⟨-2028957058, 2, 638134925⟩])
                      (.leaf ⟨-2028957058, 2, 638134925⟩
                        [⟨-2027381118, 2, 640466415⟩, ⟨-2025805178, 2, 642783948⟩]))))))
            (.node ⟨-2025805178, -1865059333, 0, 20000, -11219, -29278441160206⟩
              (.node ⟨-2025805178, -1956463833, 0, 20000, -12981, -32752207445367⟩
                (.node ⟨-2025805178, -2000590144, 0, 20000, -14003, -34799254556983⟩
                  (.node ⟨-2025805178, -2014773601, 0, 20000, -14367, -35533378931120⟩
                    (.leaf ⟨-2025805178, 2, 642783948⟩
                      [
                        ⟨-2024229239, 2, 645087972⟩,
                        ⟨-2022653299, 2, 647378630⟩,
                        ⟨-2021077360, 2, 649656050⟩
                      ])
                    (.node ⟨-2021077360, -2014773601, 0, 20000, -14240, -35276960289440⟩
                      (.leaf ⟨-2021077360, 2, 649656050⟩
                        [⟨-2019501420, 2, 651919680⟩, ⟨-2017925481, 2, 654170144⟩])
                      (.leaf ⟨-2017925481, 2, 654170144⟩
                        [⟨-2016349541, 2, 656407768⟩, ⟨-2014773601, 2, 658632675⟩])))
                  (.node ⟨-2014773601, -2000590144, 0, 20000, -13720, -34230252299160⟩
                    (.leaf ⟨-2014773601, 2, 658632675⟩
                      [
                        ⟨-2013197661, 2, 660844771⟩,
                        ⟨-2011621722, 2, 663043694⟩,
                        ⟨-2010045782, 2, 665230264⟩
                      ])
                    (.node ⟨-2010045782, -2000590144, 0, 20000, -13603, -33995445712509⟩
                      (.leaf ⟨-2010045782, 2, 665230264⟩
                        [⟨-2008469843, 2, 667404591⟩, ⟨-2006893903, 2, 669566795⟩])
                      (.leaf ⟨-2006893903, 2, 669566795⟩
                        [⟨-2003742024, 2, 673853476⟩, ⟨-2000590144, 2, 678092901⟩]))))
                (.node ⟨-2000590144, -1956463833, 0, 20000, -12397, -31592639272633⟩
                  (.node ⟨-2000590144, -1978526989, 0, 20000, -12868, -32527209246076⟩
                    (.leaf ⟨-2000590144, 2, 678092901⟩
                      [
                        ⟨-1997438265, 2, 682284268⟩,
                        ⟨-1994286386, 2, 686429906⟩,
                        ⟨-1991134507, 2, 690529041⟩
                      ])
                    (.node ⟨-1991134507, -1978526989, 0, 20000, -12655, -32103970755940⟩
                      (.leaf ⟨-1991134507, 2, 690529041⟩
                        [⟨-1987982627, 2, 694583990⟩, ⟨-1984830748, 2, 698593764⟩])
                      (.leaf ⟨-1984830748, 2, 698593764⟩
                        [⟨-1981678868, 2, 702560720⟩, ⟨-1978526989, 2, 706484019⟩])))
                  (.node ⟨-1978526989, -1956463833, 0, 20000, -11926, -30663179782026⟩
                    (.leaf ⟨-1978526989, 2, 706484019⟩
                      [
                        ⟨-1975375109, 2, 710365549⟩,
                        ⟨-1972223230, 2, 714204990⟩,
                        ⟨-1969071351, 2, 718003485⟩
                      ])
                    (.node ⟨-1969071351, -1956463833, 0, 20000, -11733, -30283942536936⟩
                      (.leaf ⟨-1969071351, 2, 718003485⟩
                        [⟨-1965919472, 2, 721761374⟩, ⟨-1962767592, 2, 725479038⟩])
                      (.leaf ⟨-1962767592, 2, 725479038⟩
                        [⟨-1959615713, 2, 729157512⟩, ⟨-1956463833, 2, 732796403⟩])))))
              (.node ⟨-1956463833, -1865059333, 0, 20000, -9883, -26698542349926⟩
                (.node ⟨-1956463833, -1912337522, 0, 20000, -10673, -28218019256294⟩
                  (.node ⟨-1956463833, -1934400678, 0, 20000, -11068, -28984332332260⟩
                    (.leaf ⟨-1956463833, 2, 732796403⟩
                      [
                        ⟨-1953311954, 2, 736397353⟩,
                        ⟨-1950160074, 2, 739959529⟩,
                        ⟨-1947008195, 2, 743484563⟩
                      ])
                    (.node ⟨-1947008195, -1934400678, 0, 20000, -10892, -28642382857804⟩
                      (.leaf ⟨-1947008195, 2, 743484563⟩
                        [⟨-1943856316, 2, 746972120⟩, ⟨-1940704437, 2, 750423013⟩])
                      (.leaf ⟨-1940704437, 2, 750423013⟩
                        [⟨-1937552557, 2, 753837655⟩, ⟨-1934400678, 2, 757216082⟩])))
                  (.node ⟨-1934400678, -1912337522, 0, 20000, -10277, -27454062655803⟩
                    (.leaf ⟨-1934400678, 2, 757216082⟩
                      [
                        ⟨-1931248798, 2, 760559405⟩,
                        ⟨-1928096919, 2, 763866941⟩,
                        ⟨-1924945039, 2, 767140249⟩
                      ])
                    (.node ⟨-1924945039, -1912337522, 0, 20000, -10114, -27140969746034⟩
                      (.leaf ⟨-1924945039, 2, 767140249⟩
                        [⟨-1921793160, 2, 770378573⟩, ⟨-1918641281, 2, 773583183⟩])
                      (.leaf ⟨-1918641281, 2, 773583183⟩
                        [⟨-1915489402, 2, 776753787⟩, ⟨-1912337522, 2, 779891062⟩]))))
                (.node ⟨-1912337522, -1865059333, 0, 20000, -9146, -25297858809728⟩
                  (.node ⟨-1912337522, -1890274368, 0, 20000, -9541, -26046449614785⟩
                    (.leaf ⟨-1912337522, 2, 779891062⟩
                      [
                        ⟨-1909185643, 2, 782995218⟩,
                        ⟨-1906033764, 2, 786066448⟩,
                        ⟨-1902881885, 2, 789105355⟩
                      ])
                    (.node ⟨-1902881885, -1890274368, 0, 20000, -9388, -25755940736888⟩
                      (.leaf ⟨-1902881885, 2, 789105355⟩
                        [⟨-1899730005, 2, 792111751⟩, ⟨-1896578126, 2, 795086529⟩])
                      (.leaf ⟨-1896578126, 2, 795086529⟩
                        [⟨-1893426247, 2, 798029241⟩, ⟨-1890274368, 2, 800940944⟩])))
                  (.node ⟨-1890274368, -1865059333, 0, 20000, -8800, -24646244790000⟩
                    (.node ⟨-1890274368, -1877666850, 0, 20000, -8992, -25007370416128⟩
                      (.leaf ⟨-1890274368, 2, 800940944⟩
                        [⟨-1887122488, 2, 803821053⟩, ⟨-1883970609, 2, 806670670⟩])
                      (.leaf ⟨-1883970609, 2, 806670670⟩
                        [⟨-1880818729, 2, 809489196⟩, ⟨-1877666850, 2, 812277651⟩]))
                    (.node ⟨-1877666850, -1865059333, 0, 20000, -8608, -24286330707328⟩
                      (.leaf ⟨-1877666850, 2, 812277651⟩
                        [⟨-1874514970, 2, 815035559⟩, ⟨-1871363091, 2, 817763722⟩])
                      (.leaf ⟨-1871363091, 2, 817763722⟩
                        [⟨-1868211212, 2, 820461922⟩, ⟨-1865059333, 2, 823130603⟩])))))))
          (.node ⟨-1865059333, -1505745087, 0, 20000, -4734, -17358974687246⟩
            (.node ⟨-1865059333, -1685402210, 0, 20000, -6394, -20240058470134⟩
              (.node ⟨-1865059333, -1776806711, 0, 20000, -7341, -21944851687161⟩
                (.node ⟨-1865059333, -1820933021, 0, 20000, -7843, -22864892356211⟩
                  (.node ⟨-1865059333, -1842996177, 0, 20000, -8112, -23362269495728⟩
                    (.leaf ⟨-1865059333, 2, 823130603⟩
                      [
                        ⟨-1861907453, 2, 825769956⟩,
                        ⟨-1858755574, 2, 828379917⟩,
                        ⟨-1855603694, 2, 830961233⟩
                      ])
                    (.node ⟨-1855603694, -1842996177, 0, 20000, -7984, -23125235821040⟩
                      (.leaf ⟨-1855603694, 2, 830961233⟩
                        [⟨-1852451815, 2, 833514098⟩, ⟨-1849299935, 2, 836042514⟩])
                      (.leaf ⟨-1849299935, 2, 836042514⟩
                        [⟨-1846148056, 2, 838546859⟩, ⟨-1842996177, 2, 841027334⟩])))
                  (.node ⟨-1842996177, -1820933021, 0, 20000, -7574, -22370510832386⟩
                    (.leaf ⟨-1842996177, 2, 841027334⟩
                      [
                        ⟨-1839844298, 2, 843484137⟩,
                        ⟨-1836692418, 2, 845917456⟩,
                        ⟨-1833540539, 2, 848327479⟩
                      ])
                    (.node ⟨-1833540539, -1820933021, 0, 20000, -7464, -22169279055920⟩
                      (.leaf ⟨-1833540539, 2, 848327479⟩
                        [⟨-1830388659, 2, 850714392⟩, ⟨-1827236780, 2, 853078373⟩])
                      (.leaf ⟨-1827236780, 2, 853078373⟩
                        [⟨-1824084900, 2, 855419599⟩, ⟨-1820933021, 2, 857738238⟩]))))
                (.node ⟨-1820933021, -1776806711, 0, 20000, -6839, -21035971343574⟩
                  (.node ⟨-1820933021, -1798869866, 0, 20000, -7076, -21463617162108⟩
                    (.leaf ⟨-1820933021, 2, 857738238⟩
                      [
                        ⟨-1817781142, 2, 860034463⟩,
                        ⟨-1814629263, 2, 862308436⟩,
                        ⟨-1811477383, 2, 864560320⟩
                      ])
                    (.node ⟨-1811477383, -1798869866, 0, 20000, -6972, -21275654883500⟩
                      (.leaf ⟨-1811477383, 2, 864560320⟩
                        [⟨-1808325504, 2, 866790269⟩, ⟨-1805173625, 2, 868998437⟩])
                      (.leaf ⟨-1805173625, 2, 868998437⟩
                        [⟨-1802021746, 2, 871184976⟩, ⟨-1798869866, 2, 873350033⟩])))
                  (.node ⟨-1798869866, -1776806711, 0, 20000, -6602, -20610890079858⟩
                    (.leaf ⟨-1798869866, 2, 873350033⟩
                      [
                        ⟨-1795717987, 2, 875493753⟩,
                        ⟨-1792566108, 2, 877616273⟩,
                        ⟨-1789414229, 2, 879717734⟩
                      ])
                    (.node ⟨-1789414229, -1776806711, 0, 20000, -6502, -20432364435940⟩
                      (.leaf ⟨-1789414229, 2, 879717734⟩
                        [⟨-1786262349, 2, 881798272⟩, ⟨-1783110470, 2, 883858016⟩])
                      (.leaf ⟨-1783110470, 2, 883858016⟩
                        [⟨-1779958590, 2, 885897094⟩, ⟨-1776806711, 2, 887915636⟩])))))
              (.node ⟨-1776806711, -1685402210, 0, 20000, -5479, -18634185281600⟩
                (.node ⟨-1776806711, -1732680400, 0, 20000, -5930, -19420432861150⟩
                  (.node ⟨-1776806711, -1754743555, 0, 20000, -6148, -19804166856804⟩
                    (.leaf ⟨-1776806711, 2, 887915636⟩
                      [
                        ⟨-1773654831, 2, 889913761⟩,
                        ⟨-1770502952, 2, 891891590⟩,
                        ⟨-1767351073, 2, 893849246⟩
                      ])
                    (.node ⟨-1767351073, -1754743555, 0, 20000, -6053, -19636664201642⟩
                      (.leaf ⟨-1767351073, 2, 893849246⟩
                        [⟨-1764199194, 2, 895786837⟩, ⟨-1761047314, 2, 897704481⟩])
                      (.leaf ⟨-1761047314, 2, 897704481⟩
                        [⟨-1757895435, 2, 899602286⟩, ⟨-1754743555, 2, 901480358⟩])))
                  (.node ⟨-1754743555, -1732680400, 0, 20000, -5712, -19039056891904⟩
                    (.leaf ⟨-1754743555, 2, 901480358⟩
                      [
                        ⟨-1751591676, 2, 903338806⟩,
                        ⟨-1748439796, 2, 905177729⟩,
                        ⟨-1745287917, 2, 906997231⟩
                      ])
                    (.node ⟨-1745287917, -1732680400, 0, 20000, -5620, -18878874513580⟩
                      (.leaf ⟨-1745287917, 2, 906997231⟩
                        [⟨-1742136038, 2, 908797406⟩, ⟨-1738984159, 2, 910578354⟩])
                      (.leaf ⟨-1738984159, 2, 910578354⟩
                        [⟨-1735832279, 2, 912340168⟩, ⟨-1732680400, 2, 914082937⟩]))))
                (.node ⟨-1732680400, -1685402210, 0, 20000, -5058, -17909865590152⟩
                  (.node ⟨-1732680400, -1710617244, 0, 20000, -5291, -18309560900451⟩
                    (.leaf ⟨-1732680400, 2, 914082937⟩
                      [
                        ⟨-1729528520, 2, 915806754⟩,
                        ⟨-1726376641, 2, 917511701⟩,
                        ⟨-1723224761, 2, 919197869⟩
                      ])
                    (.node ⟨-1723224761, -1710617244, 0, 20000, -5202, -18156564937606⟩
                      (.leaf ⟨-1723224761, 2, 919197869⟩
                        [⟨-1720072882, 2, 920865337⟩, ⟨-1716921003, 2, 922514188⟩])
                      (.leaf ⟨-1716921003, 2, 922514188⟩
                        [⟨-1713769124, 2, 924144502⟩, ⟨-1710617244, 2, 925756357⟩])))
                  (.node ⟨-1710617244, -1685402210, 0, 20000, -4854, -17562345664858⟩
                    (.node ⟨-1710617244, -1698009727, 0, 20000, -4969, -17757983521934⟩
                      (.leaf ⟨-1710617244, 2, 925756357⟩
                        [⟨-1707465365, 2, 927349825⟩, ⟨-1704313486, 2, 928924981⟩])
                      (.leaf ⟨-1704313486, 2, 928924981⟩
                        [⟨-1701161607, 2, 930481897⟩, ⟨-1698009727, 2, 932020645⟩]))
                    (.node ⟨-1698009727, -1685402210, 0, 20000, -4739, -17367433217091⟩
                      (.leaf ⟨-1698009727, 2, 932020645⟩
                        [⟨-1694857848, 2, 933541289⟩, ⟨-1691705969, 2, 935043863⟩])
                      (.leaf ⟨-1691705969, 2, 935043863⟩
                        [⟨-1688554090, 2, 936528428⟩, ⟨-1685402210, 2, 937995081⟩]))))))
            (.node ⟨-1685402210, -1505745087, 0, 20000, -3074, -14629533173512⟩
              (.node ⟨-1685402210, -1597149588, 0, 20000, -3852, -15888980632948⟩
                (.node ⟨-1685402210, -1641275899, 0, 20000, -4234, -16520227668870⟩
                  (.node ⟨-1685402210, -1663339055, 0, 20000, -4428, -16843973050816⟩
                    (.leaf ⟨-1685402210, 2, 937995081⟩
                      [
                        ⟨-1682250331, 2, 939443882⟩,
                        ⟨-1679098451, 2, 940874890⟩,
                        ⟨-1675946572, 2, 942288163⟩
                      ])
                    (.node ⟨-1675946572, -1663339055, 0, 20000, -4344, -16703545679672⟩
                      (.leaf ⟨-1675946572, 2, 942288163⟩
                        [⟨-1672794692, 2, 943683759⟩, ⟨-1669642813, 2, 945061730⟩])
                      (.leaf ⟨-1669642813, 2, 945061730⟩
                        [⟨-1666490934, 2, 946422130⟩, ⟨-1663339055, 2, 947765011⟩])))
                  (.node ⟨-1663339055, -1641275899, 0, 20000, -4040, -16198579290640⟩
                    (.leaf ⟨-1663339055, 2, 947765011⟩
                      [
                        ⟨-1660187175, 2, 949090423⟩,
                        ⟨-1657035296, 2, 950398413⟩,
                        ⟨-1653883416, 2, 951689029⟩
                      ])
                    (.node ⟨-1653883416, -1641275899, 0, 20000, -3958, -16063303472406⟩
                      (.leaf ⟨-1653883416, 2, 951689029⟩
                        [⟨-1650731537, 2, 952962316⟩, ⟨-1647579657, 2, 954218319⟩])
                      (.leaf ⟨-1647579657, 2, 954218319⟩
                        [⟨-1644427778, 2, 955457079⟩, ⟨-1641275899, 2, 956678587⟩]))))
                (.node ⟨-1641275899, -1597149588, 0, 20000, -3470, -15266164968210⟩
                  (.node ⟨-1641275899, -1619212743, 0, 20000, -3658, -15571597594738⟩
                    (.leaf ⟨-1641275899, 2, 956678587⟩
                      [
                        ⟨-1638124020, 2, 957882813⟩,
                        ⟨-1634972140, 2, 959069906⟩,
                        ⟨-1631820261, 2, 960239908⟩
                      ])
                    (.node ⟨-1631820261, -1619212743, 0, 20000, -3577, -15439760267654⟩
                      (.leaf ⟨-1631820261, 2, 960239908⟩
                        [⟨-1628668381, 2, 961392854⟩, ⟨-1625516502, 2, 962528774⟩])
                      (.leaf ⟨-1625516502, 2, 962528774⟩
                        [⟨-1622364622, 2, 963647705⟩, ⟨-1619212743, 2, 964749675⟩])))
                  (.node ⟨-1619212743, -1597149588, 0, 20000, -3281, -14961150766506⟩
                    (.leaf ⟨-1619212743, 2, 964749675⟩
                      [
                        ⟨-1616060864, 2, 965834719⟩,
                        ⟨-1612908985, 2, 966902708⟩,
                        ⟨-1609757105, 2, 967953732⟩
                      ])
                    (.node ⟨-1609757105, -1597149588, 0, 20000, -3201, -14832706583747⟩
                      (.leaf ⟨-1609757105, 2, 967953732⟩
                        [⟨-1606605226, 2, 968987902⟩, ⟨-1603453347, 2, 970005242⟩])
                      (.leaf ⟨-1603453347, 2, 970005242⟩
                        [⟨-1600301468, 2, 971005780⟩, ⟨-1597149588, 2, 971989534⟩])))))
              (.node ⟨-1597149588, -1505745087, 0, 20000, -2323, -13447673932471⟩
                (.node ⟨-1597149588, -1553023277, 0, 20000, -2722, -14071435860626⟩
                  (.node ⟨-1597149588, -1575086433, 0, 20000, -2908, -14365409979508⟩
                    (.leaf ⟨-1597149588, 2, 971989534⟩
                      [
                        ⟨-1593997709, 2, 972956432⟩,
                        ⟨-1590845830, 2, 973906379⟩,
                        ⟨-1587693951, 2, 974839597⟩
                      ])
                    (.node ⟨-1587693951, -1575086433, 0, 20000, -2828, -14238730552976⟩
                      (.leaf ⟨-1587693951, 2, 974839597⟩
                        [⟨-1584542071, 2, 975756101⟩, ⟨-1581390192, 2, 976655909⟩])
                      (.leaf ⟨-1581390192, 2, 976655909⟩
                        [⟨-1578238312, 2, 977538957⟩, ⟨-1575086433, 2, 978405059⟩])))
                  (.node ⟨-1575086433, -1553023277, 0, 20000, -2536, -13779473996120⟩
                    (.leaf ⟨-1575086433, 2, 978405059⟩
                      [
                        ⟨-1571934553, 2, 979254499⟩,
                        ⟨-1568782674, 2, 980087285⟩,
                        ⟨-1565630795, 2, 980903430⟩
                      ])
                    (.node ⟨-1565630795, -1553023277, 0, 20000, -2456, -13654557810416⟩
                      (.leaf ⟨-1565630795, 2, 980903430⟩
                        [⟨-1562478916, 2, 981702582⟩, ⟨-1559327036, 2, 982485061⟩])
                      (.leaf ⟨-1559327036, 2, 982485061⟩
                        [⟨-1556175157, 2, 983250911⟩, ⟨-1553023277, 2, 984000086⟩]))))
                (.node ⟨-1553023277, -1505745087, 0, 20000, -1950, -12873113261900⟩
                  (.node ⟨-1553023277, -1530960122, 0, 20000, -2164, -13201747570796⟩
                    (.leaf ⟨-1553023277, 2, 984000086⟩
                      [
                        ⟨-1549871398, 2, 984732254⟩,
                        ⟨-1546719518, 2, 985447798⟩,
                        ⟨-1543567639, 2, 986146720⟩
                      ])
                    (.node ⟨-1543567639, -1530960122, 0, 20000, -2084, -13078596408004⟩
                      (.leaf ⟨-1543567639, 2, 986146720⟩
                        [⟨-1540415760, 2, 986828658⟩, ⟨-1537263881, 2, 987493848⟩])
                      (.leaf ⟨-1537263881, 2, 987493848⟩
                        [⟨-1534112001, 2, 988142405⟩, ⟨-1530960122, 2, 988773964⟩])))
                  (.node ⟨-1530960122, -1505745087, 0, 20000, -1763, -12588175300852⟩
                    (.node ⟨-1530960122, -1518352604, 0, 20000, -1870, -12750975598810⟩
                      (.leaf ⟨-1530960122, 2, 988773964⟩
                        [⟨-1527808242, 2, 989388719⟩, ⟨-1524656363, 2, 989986820⟩])
                      (.leaf ⟨-1524656363, 2, 989986820⟩
                        [⟨-1521504483, 2, 990567758⟩, ⟨-1518352604, 2, 991131966⟩]))
                    (.node ⟨-1518352604, -1505745087, 0, 20000, -1656, -12426048198976⟩
                      (.leaf ⟨-1518352604, 2, 991131966⟩
                        [⟨-1515200725, 2, 991679301⟩, ⟨-1512048846, 2, 992209531⟩])
                      (.leaf ⟨-1512048846, 2, 992209531⟩
                        [⟨-1508896966, 2, 992723043⟩, ⟨-1505745087, 2, 993219260⟩])))))))))
      (.node ⟨-1505745087, -613763230, 7447, 9669996790868, -76, -10108099242948⟩
        (.node ⟨-1505745087, -1171645876, 7956, 10294683977744, -203, -10289406826346⟩
          (.node ⟨-1505745087, -1224489104, 1998, 2748980466796, -241, -10343815178501⟩
            (.node ⟨-1505745087, -1329239843, 532, 748765072388, -384, -10549202548080⟩
              (.node ⟨-1505745087, -1417492464, 1, 1420664343, -768, -11106143519968⟩
                (.node ⟨-1505745087, -1461618776, 0, 20000, -1165, -11690638939615⟩
                  (.node ⟨-1505745087, -1483681931, 0, 20000, -1358, -11978021720384⟩
                    (.leaf ⟨-1505745087, 2, 993219260⟩
                      [
                        ⟨-1502593207, 2, 993698663⟩,
                        ⟨-1499441328, 2, 994160877⟩,
                        ⟨-1496289448, 2, 994606065⟩
                      ])
                    (.node ⟨-1496289448, -1483681931, 0, 20000, -1276, -11855671110440⟩
                      (.leaf ⟨-1496289448, 2, 994606065⟩
                        [⟨-1493137569, 2, 995034084⟩, ⟨-1489985690, 2, 995444937⟩])
                      (.leaf ⟨-1489985690, 2, 995444937⟩
                        [⟨-1486833811, 2, 995838563⟩, ⟨-1483681931, 2, 996214949⟩])))
                  (.node ⟨-1483681931, -1461618776, 0, 20000, -973, -11406824663849⟩
                    (.leaf ⟨-1483681931, 2, 996214949⟩
                      [
                        ⟨-1480530052, 2, 996573972⟩,
                        ⟨-1477378172, 2, 996915750⟩,
                        ⟨-1474226293, 2, 997239946⟩
                      ])
                    (.node ⟨-1474226293, -1461618776, 0, 20000, -890, -11284812075260⟩
                      (.leaf ⟨-1474226293, 2, 997239946⟩
                        [⟨-1471074413, 2, 997546926⟩, ⟨-1467922534, 2, 997836102⟩])
                      (.leaf ⟨-1467922534, 2, 997836102⟩
                        [⟨-1464770655, 2, 998107875⟩, ⟨-1461618776, 2, 998362030⟩]))))
                (.node ⟨-1461618776, -1417492464, 2, 2841308686, -371, -10530488325020⟩
                  (.node ⟨-1461618776, -1439555620, 0, 20000, -580, -10832433729640⟩
                    (.leaf ⟨-1461618776, 2, 998362030⟩
                      [
                        ⟨-1458466896, 2, 998598346⟩,
                        ⟨-1455315017, 2, 998817058⟩,
                        ⟨-1452163137, 2, 999017893⟩
                      ])
                    (.node ⟨-1452163137, -1439555620, 0, 20000, -494, -10707911402732⟩
                      (.leaf ⟨-1452163137, 2, 999017893⟩
                        [⟨-1449011258, 2, 999200720⟩, ⟨-1445859378, 2, 999365687⟩])
                      (.leaf ⟨-1445859378, 2, 999365687⟩
                        [⟨-1442707499, 2, 999512692⟩, ⟨-1439555620, 2, 999641319⟩])))
                  (.node ⟨-1439555620, -1417492464, 5, 7103241715, -162, -10230772727084⟩
                    (.leaf ⟨-1439555620, 2, 999641319⟩
                      [
                        ⟨-1436403741, 2, 999750712⟩,
                        ⟨-1433251861, 2, 999840148⟩,
                        ⟨-1430099982, 2, 999909653⟩
                      ])
                    (.node ⟨-1430099982, -1417492464, 8, 11365174744, -71, -10100980261833⟩
                      (.leaf ⟨-1430099982, 2, 999909653⟩
                        [⟨-1426948102, 2, 999959293⟩, ⟨-1423796223, 2, 999989073⟩])
                      (.leaf ⟨-1423796223, 2, 999989073⟩
                        [⟨-1420644343, 2, 999998998⟩, ⟨-1417492464, 9932, 999998998⟩])))))
              (.node ⟨-1417492464, -1329239843, 1062, 1481928885548, 0, -9999989980000⟩
                (.node ⟨-1417492464, -1373366154, 528, 743183355152, 0, -9999989980000⟩
                  (.node ⟨-1417492464, -1395429309, 285, 402875409895, 0, -9999989980000⟩
                    (.leaf ⟨-1417492464, 9932, 999998998⟩
                      [
                        ⟨-1414340585, 39720, 999998998⟩,
                        ⟨-1411188706, 89365, 999998998⟩,
                        ⟨-1408036826, 158876, 999998998⟩
                      ])
                    (.node ⟨-1408036826, -1395429309, 381, 537637488908, 0, -9999989980000⟩
                      (.leaf ⟨-1408036826, 158876, 999998998⟩
                        [⟨-1404884947, 248320, 999998998⟩, ⟨-1401733068, 357719, 999998998⟩])
                      (.leaf ⟨-1401733068, 357719, 999998998⟩
                        [⟨-1398581189, 487693, 999998998⟩, ⟨-1395429309, 639668, 999998998⟩])))
                  (.node ⟨-1395429309, -1373366154, 771, 1080886881632, 0, -9999989980000⟩
                    (.leaf ⟨-1395429309, 639668, 999998998⟩
                      [
                        ⟨-1392277430, 814000, 999998998⟩,
                        ⟨-1389125551, 1010953, 999998998⟩,
                        ⟨-1385973672, 1230562, 999998998⟩
                      ])
                    (.node ⟨-1385973672, -1373366154, 881, 1232879723353, 0, -9999989980000⟩
                      (.leaf ⟨-1385973672, 1230562, 999998998⟩
                        [⟨-1382821792, 1473128, 999998998⟩, ⟨-1379669913, 1739053, 999998998⟩])
                      (.leaf ⟨-1379669913, 1739053, 999998998⟩
                        [⟨-1376518033, 2028385, 999998998⟩, ⟨-1373366154, 2341403, 999998998⟩]))))
                (.node ⟨-1373366154, -1329239843, 1596, 2208880494808, 0, -9999989980000⟩
                  (.node ⟨-1373366154, -1351302998, 1305, 1814150381285, 0, -9999989980000⟩
                    (.leaf ⟨-1373366154, 2341403, 999998998⟩
                      [
                        ⟨-1370214274, 2678390, 999998998⟩,
                        ⟨-1367062395, 3039627, 999998998⟩,
                        ⟨-1363910516, 3425411, 999998998⟩
                      ])
                    (.node ⟨-1363910516, -1351302998, 1423, 1974592455211, 0, -9999989980000⟩
                      (.leaf ⟨-1363910516, 3425411, 999998998⟩
                        [⟨-1360758637, 3836036, 999998998⟩, ⟨-1357606757, 4271804, 999998998⟩])
                      (.leaf ⟨-1357606757, 4271804, 999998998⟩
                        [⟨-1354454878, 4733024, 999998998⟩, ⟨-1351302998, 5220091, 999998998⟩])))
                  (.node ⟨-1351302998, -1329239843, 1888, 2601800698128, 0, -9999989980000⟩
                    (.leaf ⟨-1351302998, 5220091, 999998998⟩
                      [
                        ⟨-1348151119, 5733457, 999998998⟩,
                        ⟨-1344999239, 6273289, 999998998⟩,
                        ⟨-1341847360, 6840127, 999998998⟩
                      ])
                    (.node ⟨-1341847360, -1329239843, 2019, 2777026882438, 0, -9999989980000⟩
                      (.leaf ⟨-1341847360, 6840127, 999998998⟩
                        [⟨-1338695481, 7434363, 999998998⟩, ⟨-1335543602, 8056435, 999998998⟩])
                      (.leaf ⟨-1335543602, 8056435, 999998998⟩
                        [⟨-1332391722, 8706698, 999998998⟩, ⟨-1329239843, 9385916, 999998998⟩]))))))
            (.node ⟨-1329239843, -1224489104, 4468, 5958272945180, 0, -9999989980000⟩
              (.node ⟨-1329239843, -1256746618, 3491, 4708356942881, 0, -9999989980000⟩
                (.node ⟨-1329239843, -1285113533, 2919, 3965577919353, 0, -9999989980000⟩
                  (.node ⟨-1329239843, -1307176687, 2541, 3469573097825, 0, -9999989980000⟩
                    (.leaf ⟨-1329239843, 9385916, 999998998⟩
                      [
                        ⟨-1326087963, 10094371, 999998998⟩,
                        ⟨-1322936084, 10832643, 999998998⟩,
                        ⟨-1319784204, 11601330, 999998998⟩
                      ])
                    (.node ⟨-1319784204, -1307176687, 2690, 3665586289740, 0, -9999989980000⟩
                      (.leaf ⟨-1319784204, 11601330, 999998998⟩
                        [⟨-1316632325, 12401036, 999998998⟩, ⟨-1313480446, 13232389, 999998998⟩])
                      (.leaf ⟨-1313480446, 13232389, 999998998⟩
                        [⟨-1310328567, 14096030, 999998998⟩, ⟨-1307176687, 14992917, 999998998⟩])))
                  (.node ⟨-1307176687, -1285113533, 3298, 4458759622660, 0, -9999989980000⟩
                    (.leaf ⟨-1307176687, 14992917, 999998998⟩
                      [
                        ⟨-1304024808, 15923482, 999998998⟩,
                        ⟨-1300872929, 16888864, 999998998⟩,
                        ⟨-1297721050, 17889713, 999998998⟩
                      ])
                    (.node ⟨-1297721050, -1285113533, 3473, 4685111431643, 0, -9999989980000⟩
                      (.leaf ⟨-1297721050, 17889713, 999998998⟩
                        [⟨-1294569170, 18927050, 999998998⟩, ⟨-1291417291, 20001918, 999998998⟩])
                      (.leaf ⟨-1291417291, 20001918, 999998998⟩
                        [⟨-1288265412, 21115392, 999998998⟩, ⟨-1285113533, 22268571, 999998998⟩]))))
                (.node ⟨-1285113533, -1256746618, 4379, 5845273448425, 0, -9999989980000⟩
                  (.node ⟨-1285113533, -1267778196, 4105, 5496376784870, 0, -9999989980000⟩
                    (.leaf ⟨-1285113533, 22268571, 999998998⟩
                      [
                        ⟨-1281961653, 23462880, 999998998⟩,
                        ⟨-1278809774, 24699521, 999998998⟩,
                        ⟨-1275657894, 25980113, 999998998⟩
                      ])
                    (.node ⟨-1275657894, -1267778196, 4321, 5771559504075, 0, -9999989980000⟩
                      (.leaf ⟨-1275657894, 25980113, 999998998⟩
                        [⟨-1272506015, 27306319, 999998998⟩, ⟨-1270930075, 27987065, 999998998⟩])
                      (.leaf ⟨-1270930075, 27987065, 999998998⟩
                        [⟨-1269354135, 28679867, 999998998⟩, ⟨-1267778196, 29384948, 999998998⟩])))
                  (.node ⟨-1267778196, -1256746618, 4810, 6391036106780, 0, -9999989980000⟩
                    (.leaf ⟨-1267778196, 29384948, 999998998⟩
                      [
                        ⟨-1266202256, 30102727, 999998998⟩,
                        ⟨-1264626317, 30833343, 999998998⟩,
                        ⟨-1263050377, 31577129, 999998998⟩
                      ])
                    (.node ⟨-1263050377, -1256746618, 4939, 6553694151622, 0, -9999989980000⟩
                      (.leaf ⟨-1263050377, 31577129, 999998998⟩
                        [⟨-1261474438, 32334406, 999998998⟩, ⟨-1259898498, 33105547, 999998998⟩])
                      (.leaf ⟨-1259898498, 33105547, 999998998⟩
                        [⟨-1258322558, 33890813, 999998998⟩,
                         ⟨-1256746618, 34690620, 999998998⟩])))))
              (.node ⟨-1256746618, -1224489104, 6663, 8703605092189, 0, -9999989980000⟩
                (.node ⟨-1256746618, -1234683463, 5898, 7754567895920, 0, -9999989980000⟩
                  (.node ⟨-1256746618, -1245715040, 5478, 7230364931602, 0, -9999989980000⟩
                    (.leaf ⟨-1256746618, 34690620, 999998998⟩
                      [
                        ⟨-1255170679, 35505390, 999998998⟩,
                        ⟨-1253594739, 36335562, 999998998⟩,
                        ⟨-1252018799, 37181578, 999998998⟩
                      ])
                    (.node ⟨-1252018799, -1245715040, 5635, 7426594854200, 0, -9999989980000⟩
                      (.leaf ⟨-1252018799, 37181578, 999998998⟩
                        [⟨-1250442859, 38043895, 999998998⟩, ⟨-1248866920, 38922976, 999998998⟩])
                      (.leaf ⟨-1248866920, 38922976, 999998998⟩
                        [⟨-1247290980, 39819561, 999998998⟩, ⟨-1245715040, 40734059, 999998998⟩])))
                  (.node ⟨-1245715040, -1234683463, 6318, 8276464509676, 0, -9999989980000⟩
                    (.leaf ⟨-1245715040, 40734059, 999998998⟩
                      [
                        ⟨-1244139100, 41667245, 999998998⟩,
                        ⟨-1242563161, 42619833, 999998998⟩,
                        ⟨-1240987221, 43592589, 999998998⟩
                      ])
                    (.node ⟨-1240987221, -1234683463, 6522, 8529182920524, 0, -9999989980000⟩
                      (.leaf ⟨-1240987221, 43592589, 999998998⟩
                        [⟨-1239411282, 44586403, 999998998⟩, ⟨-1237835342, 45602082, 999998998⟩])
                      (.leaf ⟨-1237835342, 45602082, 999998998⟩
                        [⟨-1236259403, 46640869, 999998998⟩, ⟨-1234683463, 47703797, 999998998⟩]))))
                (.node ⟨-1234683463, -1224489104, 8319, 10739276682046, 0, -9999989980000⟩
                  (.node ⟨-1234683463, -1224833840, 7401, 9613418831244, 0, -9999989980000⟩
                    (.leaf ⟨-1234683463, 47703797, 999998998⟩
                      [
                        ⟨-1233107523, 48792244, 999998998⟩,
                        ⟨-1231531583, 49907640, 999998998⟩,
                        ⟨-1229955644, 51051711, 999998998⟩
                      ])
                    (.node ⟨-1229955644, -1224833840, 7697, 9977048431508, 0, -9999989980000⟩
                      (.leaf ⟨-1229955644, 51051711, 999998998⟩
                        [⟨-1228379704, 52226423, 999998998⟩, ⟨-1226803764, 53433986, 999998998⟩])
                      (.leaf ⟨-1226803764, 53433986, 999998998⟩
                        [⟨-1225227824, 54677141, 999998998⟩, ⟨-1224833840, 54993827, 999998998⟩])))
                  (.node ⟨-1224833840, -1224489104, 34551, 42862900831534, 0, -9999989980000⟩
                    (.node ⟨-1224833840, -1224596834, 8090, 10458843420320, 0, -9999989980000⟩
                      (.leaf ⟨-1224833840, 54993827, 999998998⟩
                        [⟨-1224636848, 55153132, 999998998⟩, ⟨-1224612224, 55173089, 999998998⟩])
                      (.leaf ⟨-1224612224, 55173089, 999998998⟩
                        [⟨-1224599912, 55183067, 999998998⟩, ⟨-1224596834, 55185562, 999998998⟩]))
                    (.node ⟨-1224596834, -1224489104, 92767, 114153922482852, 0, -9999989980000⟩
                      (.leaf ⟨-1224596834, 55185562, 999998998⟩
                        [⟨-1224593756, 55203352, 999998998⟩, ⟨-1224587600, 55261082, 999998998⟩])
                      (.leaf ⟨-1224587600, 55261082, 999998998⟩
                        [⟨-1224538352, 55722924, 999998998⟩,
                         ⟨-1224489104, 56184937, 999998998⟩])))))))
          (.node ⟨-1224489104, -1171645876, 39671, 49138556614784, 0, -9999989980000⟩
            (.node ⟨-1224489104, -1209862413, 60389, 74507519808657, 0, -9999989980000⟩
              (.node ⟨-1224489104, -1219515043, 75631, 93171183947133, 0, -9999989980000⟩
                (.node ⟨-1224489104, -1222272938, 83358, 102632811155804, 0, -9999989980000⟩
                  (.node ⟨-1224489104, -1223553389, 88167, 108521380202368, 0, -9999989980000⟩
                    (.leaf ⟨-1224489104, 56184937, 999998998⟩
                      [
                        ⟨-1224439855, 56636735, 999998998⟩,
                        ⟨-1224242863, 58431868, 999998998⟩,
                        ⟨-1224045870, 60189524, 999998998⟩
                      ])
                    (.node ⟨-1224045870, -1223553389, 86203, 106118321371610, 0, -9999989980000⟩
                      (.leaf ⟨-1224045870, 60189524, 999998998⟩
                        [⟨-1223848878, 61909234, 999998998⟩, ⟨-1223750382, 62759631, 999998998⟩])
                      (.leaf ⟨-1223750382, 62759631, 999998998⟩
                        [⟨-1223651885, 63593346, 999998998⟩, ⟨-1223553389, 64434878, 999998998⟩])))
                  (.node ⟨-1223553389, -1222272938, 79843, 98336521778734, 0, -9999989980000⟩
                    (.leaf ⟨-1223553389, 64434878, 999998998⟩
                      [
                        ⟨-1223454893, 65259437, 999998998⟩,
                        ⟨-1223257900, 66891451, 999998998⟩,
                        ⟨-1223060908, 68498286, 999998998⟩
                      ])
                    (.node ⟨-1223060908, -1222272938, 78176, 96298992403808, 0, -9999989980000⟩
                      (.leaf ⟨-1223060908, 68498286, 999998998⟩
                        [⟨-1222863915, 70074603, 999998998⟩, ⟨-1222666923, 71629145, 999998998⟩])
                      (.leaf ⟨-1222666923, 71629145, 999998998⟩
                        [⟨-1222469930, 73155985, 999998998⟩, ⟨-1222272938, 74658359, 999998998⟩]))))
                (.node ⟨-1222272938, -1219515043, 69422, 85599215045146, 0, -9999989980000⟩
                  (.node ⟨-1222272938, -1221090983, 72899, 89849058329717, 0, -9999989980000⟩
                    (.leaf ⟨-1222272938, 74658359, 999998998⟩
                      [
                        ⟨-1222174442, 75407134, 999998998⟩,
                        ⟨-1222075945, 76143826, 999998998⟩,
                        ⟨-1221878953, 77611363, 999998998⟩
                      ])
                    (.node ⟨-1221878953, -1221090983, 71872, 88594997740016, 0, -9999989980000⟩
                      (.leaf ⟨-1221878953, 77611363, 999998998⟩
                        [⟨-1221681960, 79056603, 999998998⟩, ⟨-1221484968, 80479965, 999998998⟩])
                      (.leaf ⟨-1221484968, 80479965, 999998998⟩
                        [⟨-1221287975, 81885659, 999998998⟩, ⟨-1221090983, 83274676, 999998998⟩])))
                  (.node ⟨-1221090983, -1219515043, 66814, 82418719698162, 0, -9999989980000⟩
                    (.leaf ⟨-1221090983, 83274676, 999998998⟩
                      [
                        ⟨-1220893990, 84644588, 999998998⟩,
                        ⟨-1220696998, 85997645, 999998998⟩,
                        ⟨-1220500005, 87336919, 999998998⟩
                      ])
                    (.node ⟨-1220500005, -1219515043, 65660, 81011399453380, 0, -9999989980000⟩
                      (.leaf ⟨-1220500005, 87336919, 999998998⟩
                        [⟨-1220303013, 88659841, 999998998⟩, ⟨-1220106020, 89968382, 999998998⟩])
                      (.leaf ⟨-1220106020, 89968382, 999998998⟩
                        [⟨-1219712035, 92539682, 999998998⟩,
                         ⟨-1219515043, 93804173, 999998998⟩])))))
              (.node ⟨-1219515043, -1209862413, 52535, 65005260416955, 0, -9999989980000⟩
                (.node ⟨-1219515043, -1215378202, 58018, 71691865494774, 0, -9999989980000⟩
                  (.node ⟨-1219515043, -1218136096, 61698, 76179680853014, 0, -9999989980000⟩
                    (.leaf ⟨-1219515043, 93804173, 999998998⟩
                      [
                        ⟨-1219318050, 95055795, 999998998⟩,
                        ⟨-1219121058, 96294791, 999998998⟩,
                        ⟨-1218924065, 97518368, 999998998⟩
                      ])
                    (.node ⟨-1218924065, -1218136096, 60836, 75129647746256, 0, -9999989980000⟩
                      (.leaf ⟨-1218924065, 97518368, 999998998⟩
                        [⟨-1218727073, 98735773, 999998998⟩, ⟨-1218530081, 99938130, 999998998⟩])
                      (.leaf ⟨-1218530081, 99938130, 999998998⟩
                        [⟨-1218333089, 101130464, 999998998⟩,
                         ⟨-1218136096, 102312021, 999998998⟩])))
                  (.node ⟨-1218136096, -1215378202, 56178, 69455569811088, 0, -9999989980000⟩
                    (.leaf ⟨-1218136096, 102312021, 999998998⟩
                      [
                        ⟨-1217742111, 104641271, 999998998⟩,
                        ⟨-1217348126, 106926572, 999998998⟩,
                        ⟨-1216954141, 109173215, 999998998⟩
                      ])
                    (.node ⟨-1216954141, -1215378202, 54775, 67750395223275, 0, -9999989980000⟩
                      (.leaf ⟨-1216954141, 109173215, 999998998⟩
                        [⟨-1216560156, 111383401, 999998998⟩, ⟨-1216166171, 113557755, 999998998⟩])
                      (.leaf ⟨-1216166171, 113557755, 999998998⟩
                        [⟨-1215772186, 115697901, 999998998⟩,
                         ⟨-1215378202, 117805436, 999998998⟩]))))
                (.node ⟨-1215378202, -1209862413, 48422, 60029096312286, 0, -9999989980000⟩
                  (.node ⟨-1215378202, -1212620307, 50557, 62623929230999, 0, -9999989980000⟩
                    (.leaf ⟨-1215378202, 117805436, 999998998⟩
                      [
                        ⟨-1214984217, 119881738, 999998998⟩,
                        ⟨-1214590232, 121927950, 999998998⟩,
                        ⟨-1214196247, 123945253, 999998998⟩
                      ])
                    (.node ⟨-1214196247, -1212620307, 49514, 61359165503958, 0, -9999989980000⟩
                      (.leaf ⟨-1214196247, 123945253, 999998998⟩
                        [⟨-1213802262, 125934737, 999998998⟩, ⟨-1213408277, 127897415, 999998998⟩])
                      (.leaf ⟨-1213408277, 127897415, 999998998⟩
                        [⟨-1213014292, 129834547, 999998998⟩,
                         ⟨-1212620307, 131748437, 999998998⟩])))
                  (.node ⟨-1212620307, -1209862413, 46287, 57446040060531, 0, -9999989980000⟩
                    (.leaf ⟨-1212620307, 131748437, 999998998⟩
                      [
                        ⟨-1212226323, 133638329, 999998998⟩,
                        ⟨-1211832338, 135504943, 999998998⟩,
                        ⟨-1211438353, 137348943, 999998998⟩
                      ])
                    (.node ⟨-1211438353, -1209862413, 45464, 56450322710792, 0, -9999989980000⟩
                      (.leaf ⟨-1211438353, 137348943, 999998998⟩
                        [⟨-1211044368, 139170989, 999998998⟩, ⟨-1210650383, 140972500, 999998998⟩])
                      (.leaf ⟨-1210650383, 140972500, 999998998⟩
                        [⟨-1210256398, 142753292, 999998998⟩,
                         ⟨-1209862413, 144513855, 999998998⟩]))))))
            (.node ⟨-1209862413, -1171645876, 31742, 39848576525992, 0, -9999989980000⟩
              (.node ⟨-1209862413, -1194497001, 37565, 46893619442565, 0, -9999989980000⟩
                (.node ⟨-1209862413, -1203952639, 41320, 51436650613480, 0, -9999989980000⟩
                  (.node ⟨-1209862413, -1207104518, 42889, 53334926992502, 0, -9999989980000⟩
                    (.leaf ⟨-1209862413, 144513855, 999998998⟩
                      [
                        ⟨-1209468428, 146255676, 999998998⟩,
                        ⟨-1209074443, 147981141, 999998998⟩,
                        ⟨-1208680458, 149687733, 999998998⟩
                      ])
                    (.node ⟨-1208680458, -1207104518, 42225, 52533409592550, 0, -9999989980000⟩
                      (.leaf ⟨-1208680458, 149687733, 999998998⟩
                        [⟨-1208286473, 151376353, 999998998⟩, ⟨-1207892488, 153048300, 999998998⟩])
                      (.leaf ⟨-1207892488, 153048300, 999998998⟩
                        [⟨-1207498503, 154702586, 999998998⟩,
                         ⟨-1207104518, 156342132, 999998998⟩])))
                  (.node ⟨-1207104518, -1203952639, 39946, 49782418396028, 0, -9999989980000⟩
                    (.leaf ⟨-1207104518, 156342132, 999998998⟩
                      [
                        ⟨-1206710533, 157966775, 999998998⟩,
                        ⟨-1206316548, 159574948, 999998998⟩,
                        ⟨-1205922564, 161169014, 999998998⟩
                      ])
                    (.node ⟨-1205922564, -1203952639, 39411, 49138304309804, 0, -9999989980000⟩
                      (.leaf ⟨-1205922564, 161169014, 999998998⟩
                        [⟨-1205528579, 162746902, 999998998⟩, ⟨-1205134594, 164313222, 999998998⟩])
                      (.leaf ⟨-1205134594, 164313222, 999998998⟩
                        [⟨-1204740609, 165867923, 999998998⟩,
                         ⟨-1203952639, 168932757, 999998998⟩]))))
                (.node ⟨-1203952639, -1194497001, 35218, 44090131610302, 0, -9999989980000⟩
                  (.node ⟨-1203952639, -1199618806, 36873, 46082671423638, 0, -9999989980000⟩
                    (.leaf ⟨-1203952639, 168932757, 999998998⟩
                      [
                        ⟨-1203558654, 170439506, 999998998⟩,
                        ⟨-1203164669, 171941993, 999998998⟩,
                        ⟨-1202376700, 174906931, 999998998⟩
                      ])
                    (.node ⟨-1202376700, -1199618806, 36281, 45372497090486, 0, -9999989980000⟩
                      (.leaf ⟨-1202376700, 174906931, 999998998⟩
                        [⟨-1201588730, 177820389, 999998998⟩, ⟨-1200800760, 180693048, 999998998⟩])
                      (.leaf ⟨-1200800760, 180693048, 999998998⟩
                        [⟨-1200012790, 183517735, 999998998⟩,
                         ⟨-1199618806, 184912719, 999998998⟩])))
                  (.node ⟨-1199618806, -1194497001, 33819, 42419033676819, 0, -9999989980000⟩
                    (.leaf ⟨-1199618806, 184912719, 999998998⟩
                      [
                        ⟨-1199224821, 186303450, 999998998⟩,
                        ⟨-1198436851, 189052065, 999998998⟩,
                        ⟨-1197648881, 191758820, 999998998⟩
                      ])
                    (.node ⟨-1197648881, -1194497001, 33235, 41721447428235, 0, -9999989980000⟩
                      (.leaf ⟨-1197648881, 191758820, 999998998⟩
                        [⟨-1196860911, 194430632, 999998998⟩, ⟨-1196072941, 197065714, 999998998⟩])
                      (.leaf ⟨-1196072941, 197065714, 999998998⟩
                        [⟨-1195284971, 199665873, 999998998⟩,
                         ⟨-1194497001, 202233960, 999998998⟩])))))
              (.node ⟨-1194497001, -1171645876, 27826, 35260411275576, 0, -9999989980000⟩
                (.node ⟨-1194497001, -1183465424, 29894, 37730628515056, 0, -9999989980000⟩
                  (.node ⟨-1194497001, -1188981213, 31051, 39112664594863, 0, -9999989980000⟩
                    (.leaf ⟨-1194497001, 202233960, 999998998⟩
                      [
                        ⟨-1193709031, 204769480, 999998998⟩,
                        ⟨-1192921062, 207273517, 999998998⟩,
                        ⟨-1192133092, 209747299, 999998998⟩
                      ])
                    (.node ⟨-1192133092, -1188981213, 30501, 38458724429092, 0, -9999989980000⟩
                      (.leaf ⟨-1192133092, 209747299, 999998998⟩
                        [⟨-1191345122, 212192828, 999998998⟩, ⟨-1190557152, 214609294, 999998998⟩])
                      (.leaf ⟨-1190557152, 214609294, 999998998⟩
                        [⟨-1189769183, 216998501, 999998998⟩,
                         ⟨-1188981213, 219360895, 999998998⟩])))
                  (.node ⟨-1188981213, -1183465424, 28736, 36360173086768, 0, -9999989980000⟩
                    (.leaf ⟨-1188981213, 219360895, 999998998⟩
                      [
                        ⟨-1188193243, 221697652, 999998998⟩,
                        ⟨-1187405273, 224009157, 999998998⟩,
                        ⟨-1186617304, 226295694, 999998998⟩
                      ])
                    (.node ⟨-1186617304, -1183465424, 28287, 35828799578688, 0, -9999989980000⟩
                      (.leaf ⟨-1186617304, 226295694, 999998998⟩
                        [⟨-1185829334, 228558775, 999998998⟩, ⟨-1185041364, 230798849, 999998998⟩])
                      (.leaf ⟨-1185041364, 230798849, 999998998⟩
                        [⟨-1184253394, 233016064, 999998998⟩,
                         ⟨-1183465424, 235211313, 999998998⟩]))))
                (.node ⟨-1183465424, -1171645876, 25896, 32999133749904, 0, -9999989980000⟩
                  (.node ⟨-1183465424, -1177949635, 26818, 34090287541430, 0, -9999989980000⟩
                    (.leaf ⟨-1183465424, 235211313, 999998998⟩
                      [
                        ⟨-1182677454, 237385054, 999998998⟩,
                        ⟨-1181889484, 239537599, 999998998⟩,
                        ⟨-1181101514, 241669492, 999998998⟩
                      ])
                    (.node ⟨-1181101514, -1177949635, 26441, 33646200051674, 0, -9999989980000⟩
                      (.leaf ⟨-1181101514, 241669492, 999998998⟩
                        [⟨-1180313545, 243781255, 999998998⟩, ⟨-1179525575, 245874239, 999998998⟩])
                      (.leaf ⟨-1179525575, 245874239, 999998998⟩
                        [⟨-1178737605, 247948196, 999998998⟩,
                         ⟨-1177949635, 250003423, 999998998⟩])))
                  (.node ⟨-1177949635, -1171645876, 25090, 32054788158840, 0, -9999989980000⟩
                    (.node ⟨-1177949635, -1174797755, 25515, 32555418888825, 0, -9999989980000⟩
                      (.leaf ⟨-1177949635, 250003423, 999998998⟩
                        [⟨-1177161665, 252040353, 999998998⟩, ⟨-1176373695, 254059395, 999998998⟩])
                      (.leaf ⟨-1176373695, 254059395, 999998998⟩
                        [⟨-1175585725, 256060952, 999998998⟩, ⟨-1174797755, 258045417, 999998998⟩]))
                    (.node ⟨-1174797755, -1171645876, 24664, 31555665999320, 0, -9999989980000⟩
                      (.leaf ⟨-1174797755, 258045417, 999998998⟩
                        [⟨-1174009786, 260013164, 999998998⟩, ⟨-1173221816, 261964508, 999998998⟩])
                      (.leaf ⟨-1173221816, 261964508, 999998998⟩
                        [⟨-1172433846, 263899780, 999998998⟩,
                         ⟨-1171645876, 265819313, 999998998⟩]))))))))
        (.node ⟨-1171645876, -613763230, 7142, 11026087976392, 0, -9999989980000⟩
          (.node ⟨-1171645876, -973077477, 13538, 18519856423626, 0, -9999989980000⟩
            (.node ⟨-1171645876, -1094424832, 18132, 23902476153632, 0, -9999989980000⟩
              (.node ⟨-1171645876, -1138551143, 20995, 27256887937285, 0, -9999989980000⟩
                (.node ⟨-1171645876, -1160614299, 23008, 29615421445008, 0, -9999989980000⟩
                  (.node ⟨-1171645876, -1166130087, 23607, 30317236563809, 0, -9999989980000⟩
                    (.leaf ⟨-1171645876, 265819313, 999998998⟩
                      [
                        ⟨-1170857906, 267723423, 999998998⟩,
                        ⟨-1170069936, 269612411, 999998998⟩,
                        ⟨-1169281966, 271486570, 999998998⟩
                      ])
                    (.node ⟨-1169281966, -1166130087, 23331, 29995383248746, 0, -9999989980000⟩
                      (.leaf ⟨-1169281966, 271486570, 999998998⟩
                        [⟨-1168493996, 273346181, 999998998⟩, ⟨-1167706027, 275191510, 999998998⟩])
                      (.leaf ⟨-1167706027, 275191510, 999998998⟩
                        [⟨-1166918057, 277022822, 999998998⟩,
                         ⟨-1166130087, 278840360, 999998998⟩])))
                  (.node ⟨-1166130087, -1160614299, 22410, 28921377740590, 0, -9999989980000⟩
                    (.leaf ⟨-1166130087, 278840360, 999998998⟩
                      [
                        ⟨-1165342117, 280644371, 999998998⟩,
                        ⟨-1164554148, 282435081, 999998998⟩,
                        ⟨-1163766178, 284212716, 999998998⟩
                      ])
                    (.node ⟨-1163766178, -1160614299, 22172, 28645150858616, 0, -9999989980000⟩
                      (.leaf ⟨-1163766178, 284212716, 999998998⟩
                        [⟨-1162978208, 285977485, 999998998⟩, ⟨-1162190238, 287729601, 999998998⟩])
                      (.leaf ⟨-1162190238, 287729601, 999998998⟩
                        [⟨-1161402269, 289469256, 999998998⟩,
                         ⟨-1160614299, 291201130, 999998998⟩]))))
                (.node ⟨-1160614299, -1138551143, 19988, 26110366936284, 0, -9999989980000⟩
                  (.node ⟨-1160614299, -1149582720, 20856, 27117780278320, 0, -9999989980000⟩
                    (.leaf ⟨-1160614299, 291201130, 999998998⟩
                      [
                        ⟨-1159038359, 294621326, 999998998⟩,
                        ⟨-1157462419, 297993733, 999998998⟩,
                        ⟨-1155886479, 301320968, 999998998⟩
                      ])
                    (.node ⟨-1155886479, -1149582720, 20444, 26644152197680, 0, -9999989980000⟩
                      (.leaf ⟨-1155886479, 301320968, 999998998⟩
                        [⟨-1154310540, 304604510, 999998998⟩, ⟨-1152734600, 307846619, 999998998⟩])
                      (.leaf ⟨-1152734600, 307846619, 999998998⟩
                        [⟨-1151158660, 311048346, 999998998⟩,
                         ⟨-1149582720, 314208307, 999998998⟩])))
                  (.node ⟨-1149582720, -1138551143, 19120, 25122104544160, 0, -9999989980000⟩
                    (.leaf ⟨-1149582720, 314208307, 999998998⟩
                      [
                        ⟨-1148006781, 317329564, 999998998⟩,
                        ⟨-1146430841, 320413712, 999998998⟩,
                        ⟨-1144854901, 323462176, 999998998⟩
                      ])
                    (.node ⟨-1144854901, -1138551143, 18780, 24734996800780, 0, -9999989980000⟩
                      (.leaf ⟨-1144854901, 323462176, 999998998⟩
                        [⟨-1143278961, 326472356, 999998998⟩, ⟨-1141703022, 329448732, 999998998⟩])
                      (.leaf ⟨-1141703022, 329448732, 999998998⟩
                        [⟨-1140127082, 332392626, 999998998⟩,
                         ⟨-1138551143, 335300669, 999998998⟩])))))
              (.node ⟨-1138551143, -1094424832, 15985, 21552746710855, 0, -9999989980000⟩
                (.node ⟨-1138551143, -1116487987, 17061, 22777827740723, 0, -9999989980000⟩
                  (.node ⟨-1138551143, -1127519565, 17677, 23479174770505, 0, -9999989980000⟩
                    (.leaf ⟨-1138551143, 335300669, 999998998⟩
                      [
                        ⟨-1136975203, 338177718, 999998998⟩,
                        ⟨-1135399264, 341023990, 999998998⟩,
                        ⟨-1133823324, 343837250, 999998998⟩
                      ])
                    (.node ⟨-1133823324, -1127519565, 17393, 23158959214045, 0, -9999989980000⟩
                      (.leaf ⟨-1133823324, 343837250, 999998998⟩
                        [⟨-1132247384, 346622427, 999998998⟩, ⟨-1130671444, 349376895, 999998998⟩])
                      (.leaf ⟨-1130671444, 349376895, 999998998⟩
                        [⟨-1129095505, 352102684, 999998998⟩,
                         ⟨-1127519565, 354801142, 999998998⟩])))
                  (.node ⟨-1127519565, -1116487987, 16445, 22090070666425, 0, -9999989980000⟩
                    (.leaf ⟨-1127519565, 354801142, 999998998⟩
                      [
                        ⟨-1125943625, 357470239, 999998998⟩,
                        ⟨-1124367685, 360114727, 999998998⟩,
                        ⟨-1122791746, 362730051, 999998998⟩
                      ])
                    (.node ⟨-1122791746, -1116487987, 16201, 21817649586946, 0, -9999989980000⟩
                      (.leaf ⟨-1122791746, 362730051, 999998998⟩
                        [⟨-1121215806, 365322023, 999998998⟩, ⟨-1119639866, 367886312, 999998998⟩])
                      (.leaf ⟨-1119639866, 367886312, 999998998⟩
                        [⟨-1118063926, 370427775, 999998998⟩,
                         ⟨-1116487987, 372942853, 999998998⟩]))))
                (.node ⟨-1116487987, -1094424832, 14910, 20376259425120, 0, -9999989980000⟩
                  (.node ⟨-1116487987, -1105456409, 15380, 20901011750420, 0, -9999989980000⟩
                    (.leaf ⟨-1116487987, 372942853, 999998998⟩
                      [
                        ⟨-1114912047, 375435897, 999998998⟩,
                        ⟨-1113336108, 377903432, 999998998⟩,
                        ⟨-1111760168, 380350087, 999998998⟩
                      ])
                    (.node ⟨-1111760168, -1105456409, 15164, 20662232057552, 0, -9999989980000⟩
                      (.leaf ⟨-1111760168, 380350087, 999998998⟩
                        [⟨-1110184229, 382771869, 999998998⟩, ⟨-1108608289, 385173387, 999998998⟩])
                      (.leaf ⟨-1108608289, 385173387, 999998998⟩
                        [⟨-1107032349, 387551563, 999998998⟩,
                         ⟨-1105456409, 389909218, 999998998⟩])))
                  (.node ⟨-1105456409, -1094424832, 14440, 19861879754080, 0, -9999989980000⟩
                    (.leaf ⟨-1105456409, 389909218, 999998998⟩
                      [
                        ⟨-1103880470, 392245360, 999998998⟩,
                        ⟨-1102304530, 394560540, 999998998⟩,
                        ⟨-1100728591, 396856101, 999998998⟩
                      ])
                    (.node ⟨-1100728591, -1094424832, 14249, 19652842703159, 0, -9999989980000⟩
                      (.leaf ⟨-1100728591, 396856101, 999998998⟩
                        [⟨-1099152651, 399130385, 999998998⟩, ⟨-1097576712, 401386305, 999998998⟩])
                      (.leaf ⟨-1097576712, 401386305, 999998998⟩
                        [⟨-1096000772, 403621980, 999998998⟩,
                         ⟨-1094424832, 405838518, 999998998⟩]))))))
            (.node ⟨-1094424832, -973077477, 10614, 15674577880878, 0, -9999989980000⟩
              (.node ⟨-1094424832, -1050298521, 12539, 17781367504819, 0, -9999989980000⟩
                (.node ⟨-1094424832, -1072361677, 13226, 18533248008032, 0, -9999989980000⟩
                  (.node ⟨-1094424832, -1083393255, 13603, 18945846169696, 0, -9999989980000⟩
                    (.leaf ⟨-1094424832, 405838518, 999998998⟩
                      [
                        ⟨-1092848892, 408036966, 999998998⟩,
                        ⟨-1091272953, 410215888, 999998998⟩,
                        ⟨-1089697013, 412377294, 999998998⟩
                      ])
                    (.node ⟨-1089697013, -1083393255, 13433, 18761672894415, 0, -9999989980000⟩
                      (.leaf ⟨-1089697013, 412377294, 999998998⟩
                        [⟨-1088121074, 414520658, 999998998⟩, ⟨-1086545134, 416645709, 999998998⟩])
                      (.leaf ⟨-1086545134, 416645709, 999998998⟩
                        [⟨-1084969195, 418754195, 999998998⟩,
                         ⟨-1083393255, 420845130, 999998998⟩])))
                  (.node ⟨-1083393255, -1072361677, 12849, 18128971233495, 0, -9999989980000⟩
                    (.leaf ⟨-1083393255, 420845130, 999998998⟩
                      [
                        ⟨-1081817315, 422918664, 999998998⟩,
                        ⟨-1080241375, 424976300, 999998998⟩,
                        ⟨-1078665436, 427017118, 999998998⟩
                      ])
                    (.node ⟨-1078665436, -1072361677, 12695, 17963828890020, 0, -9999989980000⟩
                      (.leaf ⟨-1078665436, 427017118, 999998998⟩
                        [⟨-1077089496, 429041355, 999998998⟩, ⟨-1075513556, 431050080, 999998998⟩])
                      (.leaf ⟨-1075513556, 431050080, 999998998⟩
                        [⟨-1073937616, 433042851, 999998998⟩,
                         ⟨-1072361677, 435019840, 999998998⟩]))))
                (.node ⟨-1072361677, -1050298521, 11851, 17058756634127, 0, -9999989980000⟩
                  (.node ⟨-1072361677, -1061330099, 12165, 17395475074335, 0, -9999989980000⟩
                    (.leaf ⟨-1072361677, 435019840, 999998998⟩
                      [
                        ⟨-1070785737, 436981473, 999998998⟩,
                        ⟨-1069209797, 438928225, 999998998⟩,
                        ⟨-1067633857, 440859688, 999998998⟩
                      ])
                    (.node ⟨-1067633857, -1061330099, 12024, 17245826376568, 0, -9999989980000⟩
                      (.leaf ⟨-1067633857, 440859688, 999998998⟩
                        [⟨-1066057918, 442776143, 999998998⟩, ⟨-1064481978, 444678443, 999998998⟩])
                      (.leaf ⟨-1064481978, 444678443, 999998998⟩
                        [⟨-1062906039, 446566101, 999998998⟩,
                         ⟨-1061330099, 448439442, 999998998⟩])))
                  (.node ⟨-1061330099, -1050298521, 11538, 16730018685298, 0, -9999989980000⟩
                    (.leaf ⟨-1061330099, 448439442, 999998998⟩
                      [
                        ⟨-1059754160, 450298442, 999998998⟩,
                        ⟨-1058178220, 452144070, 999998998⟩,
                        ⟨-1056602280, 453975596, 999998998⟩
                      ])
                    (.node ⟨-1056602280, -1050298521, 11409, 16594530176089, 0, -9999989980000⟩
                      (.leaf ⟨-1056602280, 453975596, 999998998⟩
                        [⟨-1055026340, 455793598, 999998998⟩, ⟨-1053450401, 457597936, 999998998⟩])
                      (.leaf ⟨-1053450401, 457597936, 999998998⟩
                        [⟨-1051874461, 459389358, 999998998⟩,
                         ⟨-1050298521, 461167435, 999998998⟩])))))
              (.node ⟨-1050298521, -973077477, 9514, 14604192656178, 0, -9999989980000⟩
                (.node ⟨-1050298521, -1020355667, 10509, 15649261507189, 0, -9999989980000⟩
                  (.node ⟨-1050298521, -1036115064, 10885, 16044171751640, 0, -9999989980000⟩
                    (.leaf ⟨-1050298521, 461167435, 999998998⟩
                      [
                        ⟨-1048722581, 462932529, 999998998⟩,
                        ⟨-1047146642, 464684740, 999998998⟩,
                        ⟨-1045570702, 466424247, 999998998⟩
                      ])
                    (.node ⟨-1045570702, -1036115064, 10768, 15922946289152, 0, -9999989980000⟩
                      (.leaf ⟨-1045570702, 466424247, 999998998⟩
                        [⟨-1043994762, 468151315, 999998998⟩, ⟨-1042418822, 469870565, 999998998⟩])
                      (.leaf ⟨-1042418822, 469870565, 999998998⟩
                        [⟨-1039266943, 473261885, 999998998⟩,
                         ⟨-1036115064, 476605928, 999998998⟩])))
                  (.node ⟨-1036115064, -1020355667, 10172, 15305414904724, 0, -9999989980000⟩
                    (.leaf ⟨-1036115064, 476605928, 999998998⟩
                      [
                        ⟨-1034539125, 478256256, 999998998⟩,
                        ⟨-1032963185, 479902978, 999998998⟩,
                        ⟨-1029811305, 483153037, 999998998⟩
                      ])
                    (.node ⟨-1029811305, -1020355667, 10029, 15159504044343, 0, -9999989980000⟩
                      (.leaf ⟨-1029811305, 483153037, 999998998⟩
                        [⟨-1026659426, 486358571, 999998998⟩, ⟨-1025083486, 487940285, 999998998⟩])
                      (.leaf ⟨-1025083486, 487940285, 999998998⟩
                        [⟨-1023507546, 489519157, 999998998⟩,
                         ⟨-1020355667, 492635706, 999998998⟩]))))
                (.node ⟨-1020355667, -973077477, 8883, 13990176449961, 0, -9999989980000⟩
                  (.node ⟨-1020355667, -998292512, 9364, 14480967525788, 0, -9999989980000⟩
                    (.leaf ⟨-1020355667, 492635706, 999998998⟩
                      [
                        ⟨-1017203787, 495709993, 999998998⟩,
                        ⟨-1014051908, 498742636, 999998998⟩,
                        ⟨-1010900029, 501732515, 999998998⟩
                      ])
                    (.node ⟨-1010900029, -998292512, 9172, 14289295520064, 0, -9999989980000⟩
                      (.leaf ⟨-1010900029, 501732515, 999998998⟩
                        [⟨-1007748150, 504682326, 999998998⟩, ⟨-1004596270, 507592842, 999998998⟩])
                      (.leaf ⟨-1004596270, 507592842, 999998998⟩
                        [⟨-1001444391, 510464087, 999998998⟩, ⟨-998292512, 513295660, 999998998⟩])))
                  (.node ⟨-998292512, -973077477, 8462, 13580507836544, 0, -9999989980000⟩
                    (.node ⟨-998292512, -985684995, 8689, 13807120236768, 0, -9999989980000⟩
                      (.leaf ⟨-998292512, 513295660, 999998998⟩
                        [⟨-995140633, 516089619, 999998998⟩, ⟨-991988753, 518846551, 999998998⟩])
                      (.leaf ⟨-991988753, 518846551, 999998998⟩
                        [⟨-988836874, 521566984, 999998998⟩, ⟨-985684995, 524250957, 999998998⟩]))
                    (.node ⟨-985684995, -973077477, 8235, 13359625503825, 0, -9999989980000⟩
                      (.leaf ⟨-985684995, 524250957, 999998998⟩
                        [⟨-982533116, 526898590, 999998998⟩, ⟨-979381236, 529511248, 999998998⟩])
                      (.leaf ⟨-979381236, 529511248, 999998998⟩
                        [⟨-976229357, 532089157, 999998998⟩,
                         ⟨-973077477, 534633354, 999998998⟩])))))))
          (.node ⟨-973077477, -613763230, 3608, 8857171753840, 0, -9999989980000⟩
            (.node ⟨-973077477, -793420355, 5529, 10726478910333, 0, -9999989980000⟩
              (.node ⟨-973077477, -884824856, 6681, 11847449032936, 0, -9999989980000⟩
                (.node ⟨-973077477, -928951166, 7313, 12462449129301, 0, -9999989980000⟩
                  (.node ⟨-973077477, -951014322, 7655, 12795241626435, 0, -9999989980000⟩
                    (.leaf ⟨-973077477, 534633354, 999998998⟩
                      [
                        ⟨-969925598, 537143907, 999998998⟩,
                        ⟨-966773718, 539621255, 999998998⟩,
                        ⟨-963621839, 542065698, 999998998⟩
                      ])
                    (.node ⟨-963621839, -951014322, 7501, 12648784394339, 0, -9999989980000⟩
                      (.leaf ⟨-963621839, 542065698, 999998998⟩
                        [⟨-960469960, 544477509, 999998998⟩, ⟨-957318081, 546857380, 999998998⟩])
                      (.leaf ⟨-957318081, 546857380, 999998998⟩
                        [⟨-954166201, 549205748, 999998998⟩, ⟨-951014322, 551523010, 999998998⟩])))
                  (.node ⟨-951014322, -928951166, 6971, 12144750938662, 0, -9999989980000⟩
                    (.leaf ⟨-951014322, 551523010, 999998998⟩
                      [
                        ⟨-947862442, 553809506, 999998998⟩,
                        ⟨-944710563, 556065626, 999998998⟩,
                        ⟨-941558683, 558291742, 999998998⟩
                      ])
                    (.node ⟨-941558683, -928951166, 6831, 12014703614946, 0, -9999989980000⟩
                      (.leaf ⟨-941558683, 558291742, 999998998⟩
                        [⟨-938406804, 560488301, 999998998⟩, ⟨-935254925, 562655693, 999998998⟩])
                      (.leaf ⟨-935254925, 562655693, 999998998⟩
                        [⟨-932103046, 564794088, 999998998⟩, ⟨-928951166, 566903820, 999998998⟩]))))
                (.node ⟨-928951166, -884824856, 6048, 11287334851968, 0, -9999989980000⟩
                  (.node ⟨-928951166, -906888011, 6341, 11559517543606, 0, -9999989980000⟩
                    (.leaf ⟨-928951166, 566903820, 999998998⟩
                      [
                        ⟨-925799287, 568985205, 999998998⟩,
                        ⟨-922647407, 571038540, 999998998⟩,
                        ⟨-919495528, 573064124, 999998998⟩
                      ])
                    (.node ⟨-919495528, -906888011, 6211, 11441627926321, 0, -9999989980000⟩
                      (.leaf ⟨-919495528, 573064124, 999998998⟩
                        [⟨-916343648, 575062251, 999998998⟩, ⟨-913191769, 577033199, 999998998⟩])
                      (.leaf ⟨-913191769, 577033199, 999998998⟩
                        [⟨-910039890, 578977243, 999998998⟩, ⟨-906888011, 580894649, 999998998⟩])))
                  (.node ⟨-906888011, -884824856, 5756, 11028986041136, 0, -9999989980000⟩
                    (.leaf ⟨-906888011, 580894649, 999998998⟩
                      [
                        ⟨-903736131, 582785700, 999998998⟩,
                        ⟨-900584252, 584650855, 999998998⟩,
                        ⟨-897432373, 586490151, 999998998⟩
                      ])
                    (.node ⟨-897432373, -884824856, 5634, 10921035499482, 0, -9999989980000⟩
                      (.leaf ⟨-897432373, 586490151, 999998998⟩
                        [⟨-894280494, 588303818, 999998998⟩, ⟨-891128614, 590092087, 999998998⟩])
                      (.leaf ⟨-891128614, 590092087, 999998998⟩
                        [⟨-887976735, 591855226, 999998998⟩,
                         ⟨-884824856, 593593417, 999998998⟩])))))
              (.node ⟨-884824856, -793420355, 4418, 9845065838390, 0, -9999989980000⟩
                (.node ⟨-884824856, -840698544, 4946, 10312277907776, 0, -9999989980000⟩
                  (.node ⟨-884824856, -862761700, 5206, 10542323800200, 0, -9999989980000⟩
                    (.leaf ⟨-884824856, 593593417, 999998998⟩
                      [
                        ⟨-881672977, 595306864, 999998998⟩,
                        ⟨-878521097, 596995758, 999998998⟩,
                        ⟨-875369218, 598660226, 999998998⟩
                      ])
                    (.node ⟨-875369218, -862761700, 5091, 10443106204700, 0, -9999989980000⟩
                      (.leaf ⟨-875369218, 598660226, 999998998⟩
                        [⟨-872217338, 600300533, 999998998⟩, ⟨-869065459, 601916922, 999998998⟩])
                      (.leaf ⟨-869065459, 601916922, 999998998⟩
                        [⟨-865913579, 603509586, 999998998⟩, ⟨-862761700, 605078639, 999998998⟩])))
                  (.node ⟨-862761700, -840698544, 4687, 10094550477900, 0, -9999989980000⟩
                    (.leaf ⟨-862761700, 605078639, 999998998⟩
                      [
                        ⟨-859609821, 606624765, 999998998⟩,
                        ⟨-856457942, 608147705, 999998998⟩,
                        ⟨-853306062, 609647708, 999998998⟩
                      ])
                    (.node ⟨-853306062, -840698544, 4578, 10002912231836, 0, -9999989980000⟩
                      (.leaf ⟨-853306062, 609647708, 999998998⟩
                        [⟨-850154183, 611124813, 999998998⟩, ⟨-847002303, 612579003, 999998998⟩])
                      (.leaf ⟨-847002303, 612579003, 999998998⟩
                        [⟨-843850424, 614010507, 999998998⟩, ⟨-840698544, 615419740, 999998998⟩]))))
                (.node ⟨-840698544, -793420355, 3924, 9453098486656, 0, -9999989980000⟩
                  (.node ⟨-840698544, -818635389, 4193, 9679246394992, 0, -9999989980000⟩
                    (.leaf ⟨-840698544, 615419740, 999998998⟩
                      [
                        ⟨-837546665, 616806666, 999998998⟩,
                        ⟨-834394786, 618172082, 999998998⟩,
                        ⟨-831242907, 619515548, 999998998⟩
                      ])
                    (.node ⟨-831242907, -818635389, 4090, 9594936591010, 0, -9999989980000⟩
                      (.leaf ⟨-831242907, 619515548, 999998998⟩
                        [⟨-828091027, 620837271, 999998998⟩, ⟨-824939148, 622136992, 999998998⟩])
                      (.leaf ⟨-824939148, 622136992, 999998998⟩
                        [⟨-821787268, 623415026, 999998998⟩, ⟨-818635389, 624671785, 999998998⟩])))
                  (.node ⟨-818635389, -793420355, 3689, 9266662399595, 0, -9999989980000⟩
                    (.node ⟨-818635389, -806027872, 3821, 9374721928912, 0, -9999989980000⟩
                      (.leaf ⟨-818635389, 624671785, 999998998⟩
                        [⟨-815483509, 625907584, 999998998⟩, ⟨-812331630, 627122422, 999998998⟩])
                      (.leaf ⟨-812331630, 627122422, 999998998⟩
                        [⟨-809179751, 628316369, 999998998⟩, ⟨-806027872, 629488943, 999998998⟩]))
                    (.node ⟨-806027872, -793420355, 3557, 9161930570704, 0, -9999989980000⟩
                      (.leaf ⟨-806027872, 629488943, 999998998⟩
                        [⟨-802875992, 630640626, 999998998⟩, ⟨-799724113, 631771695, 999998998⟩])
                      (.leaf ⟨-799724113, 631771695, 999998998⟩
                        [⟨-796572234, 632882748, 999998998⟩,
                         ⟨-793420355, 633973471, 999998998⟩]))))))
            (.node ⟨-793420355, -613763230, 1686, 7677441428530, 0, -9999989980000⟩
              (.node ⟨-793420355, -705167733, 2556, 8367717137380, 0, -9999989980000⟩
                (.node ⟨-793420355, -749294044, 2985, 8708094469675, 0, -9999989980000⟩
                  (.node ⟨-793420355, -771357199, 3204, 8881847835596, 0, -9999989980000⟩
                    (.leaf ⟨-793420355, 633973471, 999998998⟩
                      [
                        ⟨-790268475, 635043543, 999998998⟩,
                        ⟨-787116596, 636092968, 999998998⟩,
                        ⟨-783964717, 637122408, 999998998⟩
                      ])
                    (.node ⟨-783964717, -771357199, 3109, 8808568901691, 0, -9999989980000⟩
                      (.leaf ⟨-783964717, 637122408, 999998998⟩
                        [⟨-780812838, 638132261, 999998998⟩, ⟨-777660958, 639122352, 999998998⟩])
                      (.leaf ⟨-777660958, 639122352, 999998998⟩
                        [⟨-774509079, 640092203, 999998998⟩, ⟨-771357199, 641041937, 999998998⟩])))
                  (.node ⟨-771357199, -749294044, 2767, 8544764009748, 0, -9999989980000⟩
                    (.leaf ⟨-771357199, 641041937, 999998998⟩
                      [
                        ⟨-768205320, 641972187, 999998998⟩,
                        ⟨-765053440, 642883230, 999998998⟩,
                        ⟨-761901561, 643775051, 999998998⟩
                      ])
                    (.node ⟨-761901561, -749294044, 2674, 8475075284114, 0, -9999989980000⟩
                      (.leaf ⟨-761901561, 643775051, 999998998⟩
                        [⟨-758749682, 644646624, 999998998⟩, ⟨-755597803, 645498927, 999998998⟩])
                      (.leaf ⟨-755597803, 645498927, 999998998⟩
                        [⟨-752445923, 646332275, 999998998⟩, ⟨-749294044, 647146739, 999998998⟩]))))
                (.node ⟨-749294044, -705167733, 2127, 8065215821588, 0, -9999989980000⟩
                  (.node ⟨-749294044, -727230888, 2340, 8224815452960, 0, -9999989980000⟩
                    (.leaf ⟨-749294044, 647146739, 999998998⟩
                      [
                        ⟨-746142164, 647941726, 999998998⟩,
                        ⟨-742990285, 648717240, 999998998⟩,
                        ⟨-739838405, 649474074, 999998998⟩
                      ])
                    (.node ⟨-739838405, -727230888, 2250, 8159372368000, 0, -9999989980000⟩
                      (.leaf ⟨-739838405, 649474074, 999998998⟩
                        [⟨-736686526, 650212342, 999998998⟩, ⟨-733534647, 650931484, 999998998⟩])
                      (.leaf ⟨-733534647, 650931484, 999998998⟩
                        [⟨-730382768, 651630388, 999998998⟩, ⟨-727230888, 652310287, 999998998⟩])))
                  (.node ⟨-727230888, -705167733, 1914, 7915022789632, 0, -9999989980000⟩
                    (.leaf ⟨-727230888, 652310287, 999998998⟩
                      [
                        ⟨-724079009, 652971296, 999998998⟩,
                        ⟨-720927129, 653613209, 999998998⟩,
                        ⟨-717775250, 654235023, 999998998⟩
                      ])
                    (.node ⟨-717775250, -705167733, 1823, 7850854510750, 0, -9999989980000⟩
                      (.leaf ⟨-717775250, 654235023, 999998998⟩
                        [⟨-714623370, 654838083, 999998998⟩, ⟨-711471491, 655422471, 999998998⟩])
                      (.leaf ⟨-711471491, 655422471, 999998998⟩
                        [⟨-708319612, 655987999, 999998998⟩,
                         ⟨-705167733, 656533605, 999998998⟩])))))
              (.node ⟨-705167733, -613763230, 847, 7162571475810, 0, -9999989980000⟩
                (.node ⟨-705167733, -661041421, 1286, 7472181754638, 0, -9999989980000⟩
                  (.node ⟨-705167733, -683104577, 1494, 7618850398038, 0, -9999989980000⟩
                    (.leaf ⟨-705167733, 656533605, 999998998⟩
                      [
                        ⟨-702015853, 657060683, 999998998⟩,
                        ⟨-698863974, 657569274, 999998998⟩,
                        ⟨-695712094, 658059079, 999998998⟩
                      ])
                    (.node ⟨-695712094, -683104577, 1404, 7557370569976, 0, -9999989980000⟩
                      (.leaf ⟨-695712094, 658059079, 999998998⟩
                        [⟨-692560215, 658529247, 999998998⟩, ⟨-689408335, 658981069, 999998998⟩])
                      (.leaf ⟨-689408335, 658981069, 999998998⟩
                        [⟨-686256456, 659414574, 999998998⟩, ⟨-683104577, 659829216, 999998998⟩])))
                  (.node ⟨-683104577, -661041421, 1079, 7335361998583, 0, -9999989980000⟩
                    (.leaf ⟨-683104577, 659829216, 999998998⟩
                      [
                        ⟨-679952698, 660224600, 999998998⟩,
                        ⟨-676800818, 660601782, 999998998⟩,
                        ⟨-673648939, 660960799, 999998998⟩
                      ])
                    (.node ⟨-673648939, -661041421, 991, 7277191668211, 0, -9999989980000⟩
                      (.leaf ⟨-673648939, 660960799, 999998998⟩
                        [⟨-670497059, 661300747, 999998998⟩, ⟨-667345180, 661621895, 999998998⟩])
                      (.leaf ⟨-667345180, 661621895, 999998998⟩
                        [⟨-664193300, 661924941, 999998998⟩, ⟨-661041421, 662209962, 999998998⟩]))))
                (.node ⟨-661041421, -613763230, 436, 6910313679556, 0, -9999989980000⟩
                  (.node ⟨-661041421, -638978265, 669, 7064330009285, 0, -9999989980000⟩
                    (.leaf ⟨-661041421, 662209962, 999998998⟩
                      [
                        ⟨-657889542, 662475610, 999998998⟩,
                        ⟨-654737663, 662722946, 999998998⟩,
                        ⟨-651585783, 662952308, 999998998⟩
                      ])
                    (.node ⟨-651585783, -638978265, 581, 7008094419923, 0, -9999989980000⟩
                      (.leaf ⟨-651585783, 662952308, 999998998⟩
                        [⟨-648433904, 663163609, 999998998⟩, ⟨-645282024, 663355430, 999998998⟩])
                      (.leaf ⟨-645282024, 663355430, 999998998⟩
                        [⟨-642130145, 663529368, 999998998⟩, ⟨-638978265, 663685355, 999998998⟩])))
                  (.node ⟨-638978265, -613763230, 232, 6785096507480, 0, -9999989980000⟩
                    (.node ⟨-638978265, -626370748, 349, 6859852221052, 0, -9999989980000⟩
                      (.leaf ⟨-638978265, 663685355, 999998998⟩
                        [⟨-635826386, 663822849, 999998998⟩, ⟨-632674507, 663941398, 999998998⟩])
                      (.leaf ⟨-632674507, 663941398, 999998998⟩
                        [⟨-629522628, 664042072, 999998998⟩, ⟨-626370748, 664124883, 999998998⟩]))
                    (.node ⟨-626370748, -613763230, 116, 6713907836768, 0, -9999989980000⟩
                      (.leaf ⟨-626370748, 664124883, 999998998⟩
                        [⟨-623218869, 664188676, 999998998⟩, ⟨-620066989, 664234115, 999998998⟩])
                      (.leaf ⟨-620066989, 664234115, 999998998⟩
                        [⟨-616915110, 664261651, 999998998⟩,
                         ⟨-613763230, 664271402, 999998998⟩]))))))))))
    (.node ⟨-613763230, 999998997, -4116, 457910109996, 6197, -12283785594367⟩
      (.node ⟨-613763230, 278218624, -7447, 528607250907, 76, -10014807231912⟩
        (.node ⟨-613763230, -56668557, -7118, 2273867531274, 0, -9999989980000⟩
          (.node ⟨-613763230, -257600865, -3569, 4452061622815, 0, -9999989980000⟩
            (.node ⟨-613763230, -437257987, -1656, 5626322111120, 0, -9999989980000⟩
              (.node ⟨-613763230, -525510609, -817, 6141264672447, 0, -9999989980000⟩
                (.node ⟨-613763230, -569636920, -407, 6392912385390, 0, -9999989980000⟩
                  (.node ⟨-613763230, -591700076, -203, 6518113384572, 0, -9999989980000⟩
                    (.leaf ⟨-613763230, 664271402, 999998998⟩
                      [
                        ⟨-610611351, 664261651, 999998998⟩,
                        ⟨-607459472, 664234115, 999998998⟩,
                        ⟨-604307593, 664188675, 999998998⟩
                      ])
                    (.node ⟨-604307593, -591700076, -290, 6466635477960, 0, -9999989980000⟩
                      (.leaf ⟨-604307593, 664188675, 999998998⟩
                        [⟨-601155713, 664124884, 999998998⟩, ⟨-598003834, 664042072, 999998998⟩])
                      (.leaf ⟨-598003834, 664042072, 999998998⟩
                        [⟨-594851955, 663941399, 999998998⟩, ⟨-591700076, 663822850, 999998998⟩])))
                  (.node ⟨-591700076, -569636920, -611, 6276699753564, 0, -9999989980000⟩
                    (.leaf ⟨-591700076, 663822850, 999998998⟩
                      [
                        ⟨-588548196, 663685355, 999998998⟩,
                        ⟨-585396317, 663529368, 999998998⟩,
                        ⟨-582244438, 663355430, 999998998⟩
                      ])
                    (.node ⟨-582244438, -569636920, -698, 6227147682276, 0, -9999989980000⟩
                      (.leaf ⟨-582244438, 663355430, 999998998⟩
                        [⟨-579092559, 663163609, 999998998⟩, ⟨-575940679, 662952308, 999998998⟩])
                      (.leaf ⟨-575940679, 662952308, 999998998⟩
                        [⟨-572788800, 662722946, 999998998⟩, ⟨-569636920, 662475610, 999998998⟩]))))
                (.node ⟨-569636920, -525510609, -1227, 5925805322757, 0, -9999989980000⟩
                  (.node ⟨-569636920, -547573765, -1020, 6043720759700, 0, -9999989980000⟩
                    (.leaf ⟨-569636920, 662475610, 999998998⟩
                      [
                        ⟨-566485041, 662209963, 999998998⟩,
                        ⟨-563333161, 661924941, 999998998⟩,
                        ⟨-560181282, 661621895, 999998998⟩
                      ])
                    (.node ⟨-560181282, -547573765, -1108, 5995534268380, 0, -9999989980000⟩
                      (.leaf ⟨-560181282, 661621895, 999998998⟩
                        [⟨-557029403, 661300747, 999998998⟩, ⟨-553877524, 660960799, 999998998⟩])
                      (.leaf ⟨-553877524, 660960799, 999998998⟩
                        [⟨-550725644, 660601782, 999998998⟩, ⟨-547573765, 660224600, 999998998⟩])))
                  (.node ⟨-547573765, -525510609, -1434, 5817024626694, 0, -9999989980000⟩
                    (.leaf ⟨-547573765, 660224600, 999998998⟩
                      [
                        ⟨-544421885, 659829217, 999998998⟩,
                        ⟨-541270006, 659414575, 999998998⟩,
                        ⟨-538118126, 658981069, 999998998⟩
                      ])
                    (.node ⟨-538118126, -525510609, -1523, 5770254182493, 0, -9999989980000⟩
                      (.leaf ⟨-538118126, 658981069, 999998998⟩
                        [⟨-534966247, 658529247, 999998998⟩, ⟨-531814368, 658059080, 999998998⟩])
                      (.leaf ⟨-531814368, 658059080, 999998998⟩
                        [⟨-528662489, 657569276, 999998998⟩,
                         ⟨-525510609, 657060684, 999998998⟩])))))
              (.node ⟨-525510609, -437257987, -2495, 5259457870545, 0, -9999989980000⟩
                (.node ⟨-525510609, -481384299, -2067, 5484376411197, 0, -9999989980000⟩
                  (.node ⟨-525510609, -503447454, -1853, 5596824827738, 0, -9999989980000⟩
                    (.leaf ⟨-525510609, 657060684, 999998998⟩
                      [
                        ⟨-522358730, 656533606, 999998998⟩,
                        ⟨-519206850, 655988000, 999998998⟩,
                        ⟨-516054971, 655422472, 999998998⟩
                      ])
                    (.node ⟨-516054971, -503447454, -1944, 5551011109424, 0, -9999989980000⟩
                      (.leaf ⟨-516054971, 655422472, 999998998⟩
                        [⟨-512903091, 654838084, 999998998⟩, ⟨-509751212, 654235023, 999998998⟩])
                      (.leaf ⟨-509751212, 654235023, 999998998⟩
                        [⟨-506599333, 653613209, 999998998⟩, ⟨-503447454, 652971296, 999998998⟩])))
                  (.node ⟨-503447454, -481384299, -2280, 5381852764880, 0, -9999989980000⟩
                    (.leaf ⟨-503447454, 652971296, 999998998⟩
                      [
                        ⟨-500295574, 652310288, 999998998⟩,
                        ⟨-497143695, 651630389, 999998998⟩,
                        ⟨-493991816, 650931485, 999998998⟩
                      ])
                    (.node ⟨-493991816, -481384299, -2371, 5338055097071, 0, -9999989980000⟩
                      (.leaf ⟨-493991816, 650931485, 999998998⟩
                        [⟨-490839937, 650212344, 999998998⟩, ⟨-487688057, 649474074, 999998998⟩])
                      (.leaf ⟨-487688057, 649474074, 999998998⟩
                        [⟨-484536178, 648717241, 999998998⟩, ⟨-481384299, 647941727, 999998998⟩]))))
                (.node ⟨-481384299, -437257987, -2923, 5072330333999, 0, -9999989980000⟩
                  (.node ⟨-481384299, -459321143, -2706, 5176791356906, 0, -9999989980000⟩
                    (.leaf ⟨-481384299, 647941727, 999998998⟩
                      [
                        ⟨-478232420, 647146740, 999998998⟩,
                        ⟨-475080540, 646332276, 999998998⟩,
                        ⟨-471928661, 645498929, 999998998⟩
                      ])
                    (.node ⟨-471928661, -459321143, -2797, 5135000643029, 0, -9999989980000⟩
                      (.leaf ⟨-471928661, 645498929, 999998998⟩
                        [⟨-468776781, 644646625, 999998998⟩, ⟨-465624902, 643775052, 999998998⟩])
                      (.leaf ⟨-465624902, 643775052, 999998998⟩
                        [⟨-462473022, 642883230, 999998998⟩, ⟨-459321143, 641972188, 999998998⟩])))
                  (.node ⟨-459321143, -437257987, -3140, 4977445350820, 0, -9999989980000⟩
                    (.leaf ⟨-459321143, 641972188, 999998998⟩
                      [
                        ⟨-456169264, 641041938, 999998998⟩,
                        ⟨-453017385, 640092205, 999998998⟩,
                        ⟨-449865505, 639122353, 999998998⟩
                      ])
                    (.node ⟨-449865505, -437257987, -3235, 4935905842055, 0, -9999989980000⟩
                      (.leaf ⟨-449865505, 639122353, 999998998⟩
                        [⟨-446713626, 638132263, 999998998⟩, ⟨-443561746, 637122409, 999998998⟩])
                      (.leaf ⟨-443561746, 637122409, 999998998⟩
                        [⟨-440409867, 636092969, 999998998⟩,
                         ⟨-437257987, 635043543, 999998998⟩]))))))
            (.node ⟨-437257987, -257600865, -5449, 3967771996615, 0, -9999989980000⟩
              (.node ⟨-437257987, -349005366, -4311, 4465395477174, 0, -9999989980000⟩
                (.node ⟨-437257987, -393131677, -3823, 4678778438829, 0, -9999989980000⟩
                  (.node ⟨-437257987, -415194832, -3590, 4780674783120, 0, -9999989980000⟩
                    (.leaf ⟨-437257987, 635043543, 999998998⟩
                      [
                        ⟨-434106108, 633973472, 999998998⟩,
                        ⟨-430954229, 632882750, 999998998⟩,
                        ⟨-427802350, 631771696, 999998998⟩
                      ])
                    (.node ⟨-427802350, -415194832, -3688, 4739981893200, 0, -9999989980000⟩
                      (.leaf ⟨-427802350, 631771696, 999998998⟩
                        [⟨-424650470, 630640628, 999998998⟩, ⟨-421498591, 629488945, 999998998⟩])
                      (.leaf ⟨-421498591, 629488945, 999998998⟩
                        [⟨-418346711, 628316370, 999998998⟩, ⟨-415194832, 627122423, 999998998⟩])))
                  (.node ⟨-415194832, -393131677, -4057, 4586778796576, 0, -9999989980000⟩
                    (.leaf ⟨-415194832, 627122423, 999998998⟩
                      [
                        ⟨-412042952, 625907585, 999998998⟩,
                        ⟨-408891073, 624671786, 999998998⟩,
                        ⟨-405739194, 623415028, 999998998⟩
                      ])
                    (.node ⟨-405739194, -393131677, -4159, 4546680972154, 0, -9999989980000⟩
                      (.leaf ⟨-405739194, 623415028, 999998998⟩
                        [⟨-402587315, 622136993, 999998998⟩, ⟨-399435435, 620837272, 999998998⟩])
                      (.leaf ⟨-399435435, 620837272, 999998998⟩
                        [⟨-396283556, 619515549, 999998998⟩, ⟨-393131677, 618172084, 999998998⟩]))))
                (.node ⟨-393131677, -349005366, -4799, 4295080858566, 0, -9999989980000⟩
                  (.node ⟨-393131677, -371068522, -4543, 4395712784554, 0, -9999989980000⟩
                    (.leaf ⟨-393131677, 618172084, 999998998⟩
                      [
                        ⟨-389979798, 616806668, 999998998⟩,
                        ⟨-386827918, 615419742, 999998998⟩,
                        ⟨-383676039, 614010508, 999998998⟩
                      ])
                    (.node ⟨-383676039, -371068522, -4650, 4356008452700, 0, -9999989980000⟩
                      (.leaf ⟨-383676039, 614010508, 999998998⟩
                        [⟨-380524160, 612579006, 999998998⟩, ⟨-377372281, 611124816, 999998998⟩])
                      (.leaf ⟨-377372281, 611124816, 999998998⟩
                        [⟨-374220401, 609647710, 999998998⟩, ⟨-371068522, 608147708, 999998998⟩])))
                  (.node ⟨-371068522, -349005366, -5055, 4205725701290, 0, -9999989980000⟩
                    (.leaf ⟨-371068522, 608147708, 999998998⟩
                      [
                        ⟨-367916642, 606624767, 999998998⟩,
                        ⟨-364764763, 605078641, 999998998⟩,
                        ⟨-361612883, 603509588, 999998998⟩
                      ])
                    (.node ⟨-361612883, -349005366, -5167, 4166642113539, 0, -9999989980000⟩
                      (.leaf ⟨-361612883, 603509588, 999998998⟩
                        [⟨-358461004, 601916924, 999998998⟩, ⟨-355309125, 600300535, 999998998⟩])
                      (.leaf ⟨-355309125, 600300535, 999998998⟩
                        [⟨-352157246, 598660229, 999998998⟩,
                         ⟨-349005366, 596995761, 999998998⟩])))))
              (.node ⟨-349005366, -257600865, -6548, 3684668645980, 0, -9999989980000⟩
                (.node ⟨-349005366, -304879055, -5882, 3917086818490, 0, -9999989980000⟩
                  (.node ⟨-349005366, -326942211, -5595, 4017266909455, 0, -9999989980000⟩
                    (.leaf ⟨-349005366, 596995761, 999998998⟩
                      [
                        ⟨-345853487, 595306867, 999998998⟩,
                        ⟨-342701607, 593593419, 999998998⟩,
                        ⟨-339549728, 591855229, 999998998⟩
                      ])
                    (.node ⟨-339549728, -326942211, -5714, 3978360786346, 0, -9999989980000⟩
                      (.leaf ⟨-339549728, 591855229, 999998998⟩
                        [⟨-336397848, 590092089, 999998998⟩, ⟨-333245969, 588303821, 999998998⟩])
                      (.leaf ⟨-333245969, 588303821, 999998998⟩
                        [⟨-330094090, 586490153, 999998998⟩, ⟨-326942211, 584650858, 999998998⟩])))
                  (.node ⟨-326942211, -304879055, -6170, 3829275138130, 0, -9999989980000⟩
                    (.leaf ⟨-326942211, 584650858, 999998998⟩
                      [
                        ⟨-323790331, 582785702, 999998998⟩,
                        ⟨-320638452, 580894651, 999998998⟩,
                        ⟨-317486572, 578977245, 999998998⟩
                      ])
                    (.node ⟨-317486572, -304879055, -6297, 3790559506116, 0, -9999989980000⟩
                      (.leaf ⟨-317486572, 578977245, 999998998⟩
                        [⟨-314334693, 577033201, 999998998⟩, ⟨-311182813, 575062252, 999998998⟩])
                      (.leaf ⟨-311182813, 575062252, 999998998⟩
                        [⟨-308030934, 573064126, 999998998⟩, ⟨-304879055, 571038542, 999998998⟩]))))
                (.node ⟨-304879055, -257600865, -7169, 3524698508815, 0, -9999989980000⟩
                  (.node ⟨-304879055, -282815900, -6786, 3641467592600, 0, -9999989980000⟩
                    (.leaf ⟨-304879055, 571038542, 999998998⟩
                      [
                        ⟨-301727176, 568985207, 999998998⟩,
                        ⟨-298575296, 566903822, 999998998⟩,
                        ⟨-295423417, 564794091, 999998998⟩
                      ])
                    (.node ⟨-295423417, -282815900, -6923, 3602721814300, 0, -9999989980000⟩
                      (.leaf ⟨-295423417, 564794091, 999998998⟩
                        [⟨-292271538, 562655696, 999998998⟩, ⟨-289119659, 560488304, 999998998⟩])
                      (.leaf ⟨-289119659, 560488304, 999998998⟩
                        [⟨-285967779, 558291744, 999998998⟩, ⟨-282815900, 556065629, 999998998⟩])))
                  (.node ⟨-282815900, -257600865, -7504, 3438402219040, 0, -9999989980000⟩
                    (.node ⟨-282815900, -270208383, -7304, 3494968956400, 0, -9999989980000⟩
                      (.leaf ⟨-282815900, 556065629, 999998998⟩
                        [⟨-279664021, 553809510, 999998998⟩, ⟨-276512142, 551523013, 999998998⟩])
                      (.leaf ⟨-276512142, 551523013, 999998998⟩
                        [⟨-273360262, 549205751, 999998998⟩, ⟨-270208383, 546857384, 999998998⟩]))
                    (.node ⟨-270208383, -257600865, -7705, 3386618248985, 0, -9999989980000⟩
                      (.leaf ⟨-270208383, 546857384, 999998998⟩
                        [⟨-267056503, 544477512, 999998998⟩, ⟨-263904624, 542065701, 999998998⟩])
                      (.leaf ⟨-263904624, 542065701, 999998998⟩
                        [⟨-260752744, 539621257, 999998998⟩,
                         ⟨-257600865, 537143911, 999998998⟩])))))))
          (.node ⟨-257600865, -56668557, -13409, 1917269111215, 0, -9999989980000⟩
            (.node ⟨-257600865, -136253510, -10460, 2676934062100, 0, -9999989980000⟩
              (.node ⟨-257600865, -180379822, -9383, 2954343590174, 0, -9999989980000⟩
                (.node ⟨-257600865, -213474554, -8703, 3129538781905, 0, -9999989980000⟩
                  (.node ⟨-257600865, -235537709, -8293, 3235151319263, 0, -9999989980000⟩
                    (.leaf ⟨-257600865, 537143911, 999998998⟩
                      [
                        ⟨-254448986, 534633358, 999998998⟩,
                        ⟨-251297107, 532089160, 999998998⟩,
                        ⟨-248145227, 529511252, 999998998⟩
                      ])
                    (.node ⟨-248145227, -235537709, -8459, 3196052044807, 0, -9999989980000⟩
                      (.leaf ⟨-248145227, 529511252, 999998998⟩
                        [⟨-244993348, 526898594, 999998998⟩, ⟨-241841468, 524250961, 999998998⟩])
                      (.leaf ⟨-241841468, 524250961, 999998998⟩
                        [⟨-238689589, 521566987, 999998998⟩, ⟨-235537709, 518846554, 999998998⟩])))
                  (.node ⟨-235537709, -213474554, -9112, 3042245935592, 0, -9999989980000⟩
                    (.leaf ⟨-235537709, 518846554, 999998998⟩
                      [
                        ⟨-232385830, 516089624, 999998998⟩,
                        ⟨-229233951, 513295664, 999998998⟩,
                        ⟨-226082072, 510464091, 999998998⟩
                      ])
                    (.node ⟨-226082072, -213474554, -9297, 3002753461462, 0, -9999989980000⟩
                      (.leaf ⟨-226082072, 510464091, 999998998⟩
                        [⟨-222930192, 507592845, 999998998⟩, ⟨-219778313, 504682330, 999998998⟩])
                      (.leaf ⟨-219778313, 504682330, 999998998⟩
                        [⟨-216626433, 501732518, 999998998⟩, ⟨-213474554, 498742639, 999998998⟩]))))
                (.node ⟨-213474554, -180379822, -10291, 2790558711798, 0, -9999989980000⟩
                  (.node ⟨-213474554, -194563278, -9962, 2860790454564, 0, -9999989980000⟩
                    (.leaf ⟨-213474554, 498742639, 999998998⟩
                      [
                        ⟨-210322674, 495709996, 999998998⟩,
                        ⟨-207170795, 492635708, 999998998⟩,
                        ⟨-204018916, 489519160, 999998998⟩
                      ])
                    (.node ⟨-204018916, -194563278, -10170, 2820319224280, 0, -9999989980000⟩
                      (.leaf ⟨-204018916, 489519160, 999998998⟩
                        [⟨-202442977, 487940289, 999998998⟩, ⟨-200867037, 486358575, 999998998⟩])
                      (.leaf ⟨-200867037, 486358575, 999998998⟩
                        [⟨-197715157, 483153041, 999998998⟩, ⟨-194563278, 479902983, 999998998⟩])))
                  (.node ⟨-194563278, -180379822, -10730, 2711365857060, 0, -9999989980000⟩
                    (.leaf ⟨-194563278, 479902983, 999998998⟩
                      [
                        ⟨-192987339, 478256262, 999998998⟩,
                        ⟨-191411399, 476605932, 999998998⟩,
                        ⟨-188259520, 473261889, 999998998⟩
                      ])
                    (.node ⟨-188259520, -180379822, -10885, 2683413097530, 0, -9999989980000⟩
                      (.leaf ⟨-188259520, 473261889, 999998998⟩
                        [⟨-185107640, 469870568, 999998998⟩, ⟨-183531701, 468151319, 999998998⟩])
                      (.leaf ⟨-183531701, 468151319, 999998998⟩
                        [⟨-181955761, 466424251, 999998998⟩,
                         ⟨-180379822, 464684746, 999998998⟩])))))
              (.node ⟨-180379822, -136253510, -12344, 2420238937232, 0, -9999989980000⟩
                (.node ⟨-180379822, -158316666, -11674, 2541093417972, 0, -9999989980000⟩
                  (.node ⟨-180379822, -169348244, -11368, 2596289643504, 0, -9999989980000⟩
                    (.leaf ⟨-180379822, 464684746, 999998998⟩
                      [
                        ⟨-178803882, 462932534, 999998998⟩,
                        ⟨-177227943, 461167442, 999998998⟩,
                        ⟨-175652003, 459389363, 999998998⟩
                      ])
                    (.node ⟨-175652003, -169348244, -11494, 2574949507518, 0, -9999989980000⟩
                      (.leaf ⟨-175652003, 459389363, 999998998⟩
                        [⟨-174076063, 457597942, 999998998⟩, ⟨-172500123, 455793603, 999998998⟩])
                      (.leaf ⟨-172500123, 455793603, 999998998⟩
                        [⟨-170924184, 453975603, 999998998⟩, ⟨-169348244, 452144075, 999998998⟩])))
                  (.node ⟨-169348244, -158316666, -11980, 2492648641320, 0, -9999989980000⟩
                    (.leaf ⟨-169348244, 452144075, 999998998⟩
                      [
                        ⟨-167772304, 450298448, 999998998⟩,
                        ⟨-166196364, 448439447, 999998998⟩,
                        ⟨-164620425, 446566107, 999998998⟩
                      ])
                    (.node ⟨-164620425, -158316666, -12116, 2471117574744, 0, -9999989980000⟩
                      (.leaf ⟨-164620425, 446566107, 999998998⟩
                        [⟨-163044485, 444678448, 999998998⟩, ⟨-161468545, 442776148, 999998998⟩])
                      (.leaf ⟨-161468545, 442776148, 999998998⟩
                        [⟨-159892605, 440859692, 999998998⟩, ⟨-158316666, 438928230, 999998998⟩]))))
                (.node ⟨-158316666, -136253510, -13014, 2328949208676, 0, -9999989980000⟩
                  (.node ⟨-158316666, -147285088, -12647, 2387048532064, 0, -9999989980000⟩
                    (.leaf ⟨-158316666, 438928230, 999998998⟩
                      [
                        ⟨-156740726, 436981479, 999998998⟩,
                        ⟨-155164787, 435019846, 999998998⟩,
                        ⟨-153588847, 433042857, 999998998⟩
                      ])
                    (.node ⟨-153588847, -147285088, -12796, 2365103053952, 0, -9999989980000⟩
                      (.leaf ⟨-153588847, 433042857, 999998998⟩
                        [⟨-152012908, 431050085, 999998998⟩, ⟨-150436968, 429041361, 999998998⟩])
                      (.leaf ⟨-150436968, 429041361, 999998998⟩
                        [⟨-148861028, 427017124, 999998998⟩, ⟨-147285088, 424976304, 999998998⟩])))
                  (.node ⟨-147285088, -136253510, -13380, 2279086966200, 0, -9999989980000⟩
                    (.leaf ⟨-147285088, 424976304, 999998998⟩
                      [
                        ⟨-145709149, 422918671, 999998998⟩,
                        ⟨-144133209, 420845138, 999998998⟩,
                        ⟨-142557269, 418754202, 999998998⟩
                      ])
                    (.node ⟨-142557269, -136253510, -13545, 2256603811395, 0, -9999989980000⟩
                      (.leaf ⟨-142557269, 418754202, 999998998⟩
                        [⟨-140981329, 416645716, 999998998⟩, ⟨-139405390, 414520664, 999998998⟩])
                      (.leaf ⟨-139405390, 414520664, 999998998⟩
                        [⟨-137829450, 412377299, 999998998⟩,
                         ⟨-136253510, 410215893, 999998998⟩]))))))
            (.node ⟨-136253510, -56668557, -17904, 1662640475472, 0, -9999989980000⟩
              (.node ⟨-136253510, -92127200, -15680, 1965685514000, 0, -9999989980000⟩
                (.node ⟨-136253510, -114190355, -14645, 2106716631025, 0, -9999989980000⟩
                  (.node ⟨-136253510, -125221933, -14191, 2168581028797, 0, -9999989980000⟩
                    (.leaf ⟨-136253510, 410215893, 999998998⟩
                      [
                        ⟨-134677570, 408036970, 999998998⟩,
                        ⟨-133101631, 405838523, 999998998⟩,
                        ⟨-131525691, 403621987, 999998998⟩
                      ])
                    (.node ⟨-131525691, -125221933, -14375, 2145538061875, 0, -9999989980000⟩
                      (.leaf ⟨-131525691, 403621987, 999998998⟩
                        [⟨-129949752, 401386312, 999998998⟩, ⟨-128373812, 399130391, 999998998⟩])
                      (.leaf ⟨-128373812, 399130391, 999998998⟩
                        [⟨-126797873, 396856108, 999998998⟩, ⟨-125221933, 394560548, 999998998⟩])))
                  (.node ⟨-125221933, -114190355, -15099, 2054874209855, 0, -9999989980000⟩
                    (.leaf ⟨-125221933, 394560548, 999998998⟩
                      [
                        ⟨-123645993, 392245366, 999998998⟩,
                        ⟨-122070053, 389909222, 999998998⟩,
                        ⟨-120494114, 387551569, 999998998⟩
                      ])
                    (.node ⟨-120494114, -114190355, -15305, 2031350996725, 0, -9999989980000⟩
                      (.leaf ⟨-120494114, 387551569, 999998998⟩
                        [⟨-118918174, 385173394, 999998998⟩, ⟨-117342234, 382771876, 999998998⟩])
                      (.leaf ⟨-117342234, 382771876, 999998998⟩
                        [⟨-115766294, 380350092, 999998998⟩, ⟨-114190355, 377903438, 999998998⟩]))))
                (.node ⟨-114190355, -92127200, -16715, 1870333862000, 0, -9999989980000⟩
                  (.node ⟨-114190355, -103158777, -16125, 1937712040875, 0, -9999989980000⟩
                    (.leaf ⟨-114190355, 377903438, 999998998⟩
                      [
                        ⟨-112614415, 375435902, 999998998⟩,
                        ⟨-111038475, 372942857, 999998998⟩,
                        ⟨-109462535, 370427779, 999998998⟩
                      ])
                    (.node ⟨-109462535, -103158777, -16360, 1913469728280, 0, -9999989980000⟩
                      (.leaf ⟨-109462535, 370427779, 999998998⟩
                        [⟨-107886596, 367886316, 999998998⟩, ⟨-106310656, 365322027, 999998998⟩])
                      (.leaf ⟨-106310656, 365322027, 999998998⟩
                        [⟨-104734717, 362730058, 999998998⟩, ⟨-103158777, 360114732, 999998998⟩])))
                  (.node ⟨-103158777, -92127200, -17306, 1815881525238, 0, -9999989980000⟩
                    (.leaf ⟨-103158777, 360114732, 999998998⟩
                      [
                        ⟨-101582838, 357470246, 999998998⟩,
                        ⟨-100006898, 354801150, 999998998⟩,
                        ⟨-98430958, 352102691, 999998998⟩
                      ])
                    (.node ⟨-98430958, -92127200, -17575, 1791102823150, 0, -9999989980000⟩
                      (.leaf ⟨-98430958, 352102691, 999998998⟩
                        [⟨-96855018, 349376900, 999998998⟩, ⟨-95279079, 346622434, 999998998⟩])
                      (.leaf ⟨-95279079, 346622434, 999998998⟩
                        [⟨-93703139, 343837259, 999998998⟩, ⟨-92127200, 341024001, 999998998⟩])))))
              (.node ⟨-92127200, -56668557, -20672, 1505781909696, 0, -9999989980000⟩
                (.node ⟨-92127200, -70064045, -19503, 1613478370365, 0, -9999989980000⟩
                  (.node ⟨-92127200, -81095622, -18683, 1689027532400, 0, -9999989980000⟩
                    (.leaf ⟨-92127200, 341024001, 999998998⟩
                      [
                        ⟨-90551260, 338177727, 999998998⟩,
                        ⟨-88975321, 335300679, 999998998⟩,
                        ⟨-87399381, 332392636, 999998998⟩
                      ])
                    (.node ⟨-87399381, -81095622, -19003, 1663075922857, 0, -9999989980000⟩
                      (.leaf ⟨-87399381, 332392636, 999998998⟩
                        [⟨-85823441, 329448739, 999998998⟩, ⟨-84247501, 326472362, 999998998⟩])
                      (.leaf ⟨-84247501, 326472362, 999998998⟩
                        [⟨-82671562, 323462184, 999998998⟩, ⟨-81095622, 320413720, 999998998⟩])))
                  (.node ⟨-81095622, -70064045, -20323, 1556025853465, 0, -9999989980000⟩
                    (.leaf ⟨-81095622, 320413720, 999998998⟩
                      [
                        ⟨-79519683, 317329574, 999998998⟩,
                        ⟨-77943743, 314208315, 999998998⟩,
                        ⟨-76367804, 311048356, 999998998⟩
                      ])
                    (.node ⟨-76367804, -70064045, -20709, 1528981132095, 0, -9999989980000⟩
                      (.leaf ⟨-76367804, 311048356, 999998998⟩
                        [⟨-74791864, 307846629, 999998998⟩, ⟨-73215924, 304604523, 999998998⟩])
                      (.leaf ⟨-73215924, 304604523, 999998998⟩
                        [⟨-71639984, 301320976, 999998998⟩, ⟨-70064045, 297993744, 999998998⟩]))))
                (.node ⟨-70064045, -56668557, -22597, 1396694937471, 0, -9999989980000⟩
                  (.node ⟨-70064045, -62972316, -21939, 1442801279276, 0, -9999989980000⟩
                    (.leaf ⟨-70064045, 297993744, 999998998⟩
                      [
                        ⟨-68488105, 294621339, 999998998⟩,
                        ⟨-66912165, 291201143, 999998998⟩,
                        ⟨-66124195, 289469267, 999998998⟩
                      ])
                    (.node ⟨-66124195, -62972316, -22317, 1418997743828, 0, -9999989980000⟩
                      (.leaf ⟨-66124195, 289469267, 999998998⟩
                        [⟨-65336225, 287729609, 999998998⟩, ⟨-64548256, 285977498, 999998998⟩])
                      (.leaf ⟨-64548256, 285977498, 999998998⟩
                        [⟨-63760286, 284212727, 999998998⟩, ⟨-62972316, 282435092, 999998998⟩])))
                  (.node ⟨-62972316, -56668557, -23338, 1354703009192, 0, -9999989980000⟩
                    (.node ⟨-62972316, -59820436, -22982, 1377121153688, 0, -9999989980000⟩
                      (.leaf ⟨-62972316, 282435092, 999998998⟩
                        [⟨-62184346, 280644381, 999998998⟩, ⟨-61396376, 278840369, 999998998⟩])
                      (.leaf ⟨-61396376, 278840369, 999998998⟩
                        [⟨-60608406, 277022831, 999998998⟩, ⟨-59820436, 275191519, 999998998⟩]))
                    (.node ⟨-59820436, -56668557, -23694, 1334529530442, 0, -9999989980000⟩
                      (.leaf ⟨-59820436, 275191519, 999998998⟩
                        [⟨-59032466, 273346188, 999998998⟩, ⟨-58244497, 271486581, 999998998⟩])
                      (.leaf ⟨-58244497, 271486581, 999998998⟩
                        [⟨-57456527, 269612420, 999998998⟩,
                         ⟨-56668557, 267723432, 999998998⟩]))))))))
        (.node ⟨-56668557, 278218624, -7994, 528396127828, 202, -10040016381040⟩
          (.node ⟨-56668557, -3086608, -39395, 444770797840, 0, -9999989980000⟩
            (.node ⟨-56668557, -18452020, -31333, 901638423519, 0, -9999989980000⟩
              (.node ⟨-56668557, -34605401, -27399, 1124572526757, 0, -9999989980000⟩
                (.node ⟨-56668557, -45636980, -25550, 1229351281000, 0, -9999989980000⟩
                  (.node ⟨-56668557, -51152769, -24773, 1273384157439, 0, -9999989980000⟩
                    (.leaf ⟨-56668557, 267723432, 999998998⟩
                      [
                        ⟨-55880587, 265819323, 999998998⟩,
                        ⟨-55092618, 263899792, 999998998⟩,
                        ⟨-54304648, 261964519, 999998998⟩
                      ])
                    (.node ⟨-54304648, -51152769, -25081, 1257630313512, 0, -9999989980000⟩
                      (.leaf ⟨-54304648, 261964519, 999998998⟩
                        [⟨-53516678, 260013179, 999998998⟩, ⟨-52728708, 258045428, 999998998⟩])
                      (.leaf ⟨-52728708, 258045428, 999998998⟩
                        [⟨-51940739, 256060965, 999998998⟩, ⟨-51152769, 254059407, 999998998⟩])))
                  (.node ⟨-51152769, -45636980, -26328, 1193843967768, 0, -9999989980000⟩
                    (.leaf ⟨-51152769, 254059407, 999998998⟩
                      [
                        ⟨-50364799, 252040366, 999998998⟩,
                        ⟨-49576829, 250003436, 999998998⟩,
                        ⟨-48788859, 247948209, 999998998⟩
                      ])
                    (.node ⟨-48788859, -45636980, -26684, 1177598945680, 0, -9999989980000⟩
                      (.leaf ⟨-48788859, 247948209, 999998998⟩
                        [⟨-48000889, 245874253, 999998998⟩, ⟨-47212919, 243781267, 999998998⟩])
                      (.leaf ⟨-47212919, 243781267, 999998998⟩
                        [⟨-46424949, 241669504, 999998998⟩, ⟨-45636980, 239537612, 999998998⟩]))))
                (.node ⟨-45636980, -34605401, -29247, 1060631126953, 0, -9999989980000⟩
                  (.node ⟨-45636980, -40121190, -28153, 1110558222060, 0, -9999989980000⟩
                    (.leaf ⟨-45636980, 239537612, 999998998⟩
                      [
                        ⟨-44849010, 237385067, 999998998⟩,
                        ⟨-44061040, 235211327, 999998998⟩,
                        ⟨-43273070, 233016078, 999998998⟩
                      ])
                    (.node ⟨-43273070, -40121190, -28576, 1093588584560, 0, -9999989980000⟩
                      (.leaf ⟨-43273070, 233016078, 999998998⟩
                        [⟨-42485100, 230798863, 999998998⟩, ⟨-41697130, 228558789, 999998998⟩])
                      (.leaf ⟨-41697130, 228558789, 999998998⟩
                        [⟨-40909160, 226295708, 999998998⟩, ⟨-40121190, 224009171, 999998998⟩])))
                  (.node ⟨-40121190, -34605401, -30341, 1022772818259, 0, -9999989980000⟩
                    (.leaf ⟨-40121190, 224009171, 999998998⟩
                      [
                        ⟨-39333221, 221697667, 999998998⟩,
                        ⟨-38545251, 219360911, 999998998⟩,
                        ⟨-37757281, 216998518, 999998998⟩
                      ])
                    (.node ⟨-37757281, -34605401, -30855, 1004984274745, 0, -9999989980000⟩
                      (.leaf ⟨-37757281, 216998518, 999998998⟩
                        [⟨-36969311, 214609306, 999998998⟩, ⟨-36181341, 212192844, 999998998⟩])
                      (.leaf ⟨-36181341, 212192844, 999998998⟩
                        [⟨-35393371, 209747312, 999998998⟩, ⟨-34605401, 207273529, 999998998⟩])))))
              (.node ⟨-34605401, -18452020, -36706, 802509440894, 0, -9999989980000⟩
                (.node ⟨-34605401, -24361794, -34491, 879157443146, 0, -9999989980000⟩
                  (.node ⟨-34605401, -29089613, -33035, 929545474545, 0, -9999989980000⟩
                    (.leaf ⟨-34605401, 207273529, 999998998⟩
                      [
                        ⟨-33817431, 204769491, 999998998⟩,
                        ⟨-33029462, 202233972, 999998998⟩,
                        ⟨-32241492, 199665886, 999998998⟩
                      ])
                    (.node ⟨-32241492, -29089613, -33675, 910926616900, 0, -9999989980000⟩
                      (.leaf ⟨-32241492, 199665886, 999998998⟩
                        [⟨-31453522, 197065727, 999998998⟩, ⟨-30665552, 194430649, 999998998⟩])
                      (.leaf ⟨-30665552, 194430649, 999998998⟩
                        [⟨-29877583, 191758841, 999998998⟩, ⟨-29089613, 189052084, 999998998⟩])))
                  (.node ⟨-29089613, -24361794, -36190, 837766755140, 0, -9999989980000⟩
                    (.leaf ⟨-29089613, 189052084, 999998998⟩
                      [
                        ⟨-28301643, 186303467, 999998998⟩,
                        ⟨-27907658, 184912737, 999998998⟩,
                        ⟨-27513673, 183517749, 999998998⟩
                      ])
                    (.node ⟨-27513673, -24361794, -36726, 824708833556, 0, -9999989980000⟩
                      (.leaf ⟨-27513673, 183517749, 999998998⟩
                        [⟨-26725704, 180693066, 999998998⟩, ⟨-25937734, 177820408, 999998998⟩])
                      (.leaf ⟨-25937734, 177820408, 999998998⟩
                        [⟨-25149764, 174906951, 999998998⟩, ⟨-24361794, 171942008, 999998998⟩]))))
                (.node ⟨-24361794, -18452020, -40544, 731692881120, 0, -9999989980000⟩
                  (.node ⟨-24361794, -21209914, -39237, 763536204382, 0, -9999989980000⟩
                    (.leaf ⟨-24361794, 171942008, 999998998⟩
                      [
                        ⟨-23967809, 170439522, 999998998⟩,
                        ⟨-23573824, 168932776, 999998998⟩,
                        ⟨-22785854, 165867943, 999998998⟩
                      ])
                    (.node ⟨-22785854, -21209914, -39932, 748794708072, 0, -9999989980000⟩
                      (.leaf ⟨-22785854, 165867943, 999998998⟩
                        [⟨-22391869, 164313237, 999998998⟩, ⟨-21997884, 162746918, 999998998⟩])
                      (.leaf ⟨-21997884, 162746918, 999998998⟩
                        [⟨-21603899, 161169030, 999998998⟩, ⟨-21209914, 159574960, 999998998⟩])))
                  (.node ⟨-21209914, -18452020, -42039, 704106025354, 0, -9999989980000⟩
                    (.leaf ⟨-21209914, 159574960, 999998998⟩
                      [
                        ⟨-20815930, 157966792, 999998998⟩,
                        ⟨-20421945, 156342149, 999998998⟩,
                        ⟨-20027960, 154702603, 999998998⟩
                      ])
                    (.node ⟨-20027960, -18452020, -42650, 692832927000, 0, -9999989980000⟩
                      (.leaf ⟨-20027960, 154702603, 999998998⟩
                        [⟨-19633975, 153048317, 999998998⟩, ⟨-19239990, 151376369, 999998998⟩])
                      (.leaf ⟨-19239990, 151376369, 999998998⟩
                        [⟨-18846005, 149687750, 999998998⟩, ⟨-18452020, 147981158, 999998998⟩]))))))
            (.node ⟨-18452020, -3086608, -59448, 382875047616, 0, -9999989980000⟩
              (.node ⟨-18452020, -8405404, -51447, 530510507060, 0, -9999989980000⟩
                (.node ⟨-18452020, -12936231, -47234, 608248867320, 0, -9999989980000⟩
                  (.node ⟨-18452020, -15694125, -45238, 645078843250, 0, -9999989980000⟩
                    (.leaf ⟨-18452020, 147981158, 999998998⟩
                      [
                        ⟨-18058035, 146255694, 999998998⟩,
                        ⟨-17664050, 144513873, 999998998⟩,
                        ⟨-17270065, 142753310, 999998998⟩
                      ])
                    (.node ⟨-17270065, -15694125, -45994, 633213730390, 0, -9999989980000⟩
                      (.leaf ⟨-17270065, 142753310, 999998998⟩
                        [⟨-16876080, 140972518, 999998998⟩, ⟨-16482095, 139171006, 999998998⟩])
                      (.leaf ⟨-16482095, 139171006, 999998998⟩
                        [⟨-16088110, 137348963, 999998998⟩, ⟨-15694125, 135504967, 999998998⟩])))
                  (.node ⟨-15694125, -12936231, -49230, 582427896250, 0, -9999989980000⟩
                    (.leaf ⟨-15694125, 135504967, 999998998⟩
                      [
                        ⟨-15300140, 133638347, 999998998⟩,
                        ⟨-14906155, 131748451, 999998998⟩,
                        ⟨-14512171, 129834567, 999998998⟩
                      ])
                    (.node ⟨-14512171, -12936231, -50171, 570255538759, 0, -9999989980000⟩
                      (.leaf ⟨-14512171, 129834567, 999998998⟩
                        [⟨-14118186, 127897435, 999998998⟩, ⟨-13724201, 125934757, 999998998⟩])
                      (.leaf ⟨-13724201, 125934757, 999998998⟩
                        [⟨-13330216, 123945273, 999998998⟩, ⟨-12936231, 121927971, 999998998⟩]))))
                (.node ⟨-12936231, -8405404, -56575, 487412368700, 0, -9999989980000⟩
                  (.node ⟨-12936231, -10178336, -54394, 515625481616, 0, -9999989980000⟩
                    (.leaf ⟨-12936231, 121927971, 999998998⟩
                      [
                        ⟨-12542246, 119881759, 999998998⟩,
                        ⟨-12148261, 117805457, 999998998⟩,
                        ⟨-11754276, 115697917, 999998998⟩
                      ])
                    (.node ⟨-11754276, -10178336, -55658, 502759676392, 0, -9999989980000⟩
                      (.leaf ⟨-11754276, 115697917, 999998998⟩
                        [⟨-11360291, 113557772, 999998998⟩, ⟨-10966306, 111383417, 999998998⟩])
                      (.leaf ⟨-10966306, 111383417, 999998998⟩
                        [⟨-10572321, 109173236, 999998998⟩, ⟨-10178336, 106926589, 999998998⟩])))
                  (.node ⟨-10178336, -8405404, -59967, 458901238332, 0, -9999989980000⟩
                    (.leaf ⟨-10178336, 106926589, 999998998⟩
                      [
                        ⟨-9784351, 104641289, 999998998⟩,
                        ⟨-9390366, 102312039, 999998998⟩,
                        ⟨-9193374, 101130487, 999998998⟩
                      ])
                    (.node ⟨-9193374, -8405404, -61369, 447116700994, 0, -9999989980000⟩
                      (.leaf ⟨-9193374, 101130487, 999998998⟩
                        [⟨-8996381, 99938148, 999998998⟩, ⟨-8799389, 98735791, 999998998⟩])
                      (.leaf ⟨-8799389, 98735791, 999998998⟩
                        [⟨-8602396, 97518380, 999998998⟩, ⟨-8405404, 96294810, 999998998⟩])))))
              (.node ⟨-8405404, -3086608, -74562, 336224054304, 0, -9999989980000⟩
                (.node ⟨-8405404, -5450517, -68195, 389740513185, 0, -9999989980000⟩
                  (.node ⟨-8405404, -6829465, -65340, 413739002640, 0, -9999989980000⟩
                    (.leaf ⟨-8405404, 96294810, 999998998⟩
                      [
                        ⟨-8208412, 95055813, 999998998⟩,
                        ⟨-8011420, 93804199, 999998998⟩,
                        ⟨-7814427, 92539708, 999998998⟩
                      ])
                    (.node ⟨-7814427, -6829465, -66419, 406370494165, 0, -9999989980000⟩
                      (.leaf ⟨-7814427, 92539708, 999998998⟩
                        [⟨-7420442, 89968410, 999998998⟩, ⟨-7223450, 88659869, 999998998⟩])
                      (.leaf ⟨-7223450, 88659869, 999998998⟩
                        [⟨-7026457, 87336938, 999998998⟩, ⟨-6829465, 85997673, 999998998⟩])))
                  (.node ⟨-6829465, -5450517, -71459, 371949990565, 0, -9999989980000⟩
                    (.leaf ⟨-6829465, 85997673, 999998998⟩
                      [
                        ⟨-6632472, 84644615, 999998998⟩,
                        ⟨-6435480, 83274711, 999998998⟩,
                        ⟨-6238487, 81885681, 999998998⟩
                      ])
                    (.node ⟨-6238487, -5450517, -72869, 364264500797, 0, -9999989980000⟩
                      (.leaf ⟨-6238487, 81885681, 999998998⟩
                        [⟨-6041495, 80479993, 999998998⟩, ⟨-5844502, 79056626, 999998998⟩])
                      (.leaf ⟨-5844502, 79056626, 999998998⟩
                        [⟨-5647510, 77611400, 999998998⟩, ⟨-5450517, 76143852, 999998998⟩]))))
                (.node ⟨-5450517, -3086608, -82520, 311660827840, 0, -9999989980000⟩
                  (.node ⟨-5450517, -4268563, -78280, 334771818360, 0, -9999989980000⟩
                    (.leaf ⟨-5450517, 76143852, 999998998⟩
                      [
                        ⟨-5352021, 75407164, 999998998⟩,
                        ⟨-5253525, 74658390, 999998998⟩,
                        ⟨-5056533, 73156016, 999998998⟩
                      ])
                    (.node ⟨-5056533, -4268563, -79502, 329555634374, 0, -9999989980000⟩
                      (.leaf ⟨-5056533, 73156016, 999998998⟩
                        [⟨-4859541, 71629183, 999998998⟩, ⟨-4662548, 70074638, 999998998⟩])
                      (.leaf ⟨-4662548, 70074638, 999998998⟩
                        [⟨-4465556, 68498336, 999998998⟩, ⟨-4268563, 66891493, 999998998⟩])))
                  (.node ⟨-4268563, -3086608, -86761, 298570135557, 0, -9999989980000⟩
                    (.node ⟨-4268563, -3776082, -83898, 310791012364, 0, -9999989980000⟩
                      (.leaf ⟨-4268563, 66891493, 999998998⟩
                        [⟨-4071571, 65259479, 999998998⟩, ⟨-3973075, 64434920, 999998998⟩])
                      (.leaf ⟨-3973075, 64434920, 999998998⟩
                        [⟨-3874578, 63593380, 999998998⟩, ⟨-3776082, 62759674, 999998998⟩]))
                    (.node ⟨-3776082, -3086608, -88805, 292261496560, 0, -9999989980000⟩
                      (.leaf ⟨-3776082, 62759674, 999998998⟩
                        [⟨-3677586, 61909276, 999998998⟩, ⟨-3480593, 60189559, 999998998⟩])
                      (.leaf ⟨-3480593, 60189559, 999998998⟩
                        [⟨-3283601, 58431914, 999998998⟩, ⟨-3086608, 56636772, 999998998⟩])))))))
          (.node ⟨-3086608, 278218624, -2013, 298002860807, 241, -10047981301400⟩
            (.node ⟨-3086608, 98561501, -4579, 478123746147, 0, -9999989980000⟩
              (.node ⟨-3086608, 26068275, -6963, 526783390780, 0, -9999989980000⟩
                (.node ⟨-3086608, 4005121, -9489, 524056400930, 0, -9999989980000⟩
                  (.node ⟨-3086608, -2914240, -84916, 303000147472, 0, -9999989980000⟩
                    (.leaf ⟨-3086608, 56636772, 999998998⟩
                      [
                        ⟨-3037360, 56184983, 999998998⟩,
                        ⟨-2988112, 55722971, 999998998⟩,
                        ⟨-2938864, 55261129, 999998998⟩
                      ])
                    (.node ⟨-2938864, -2914240, -35752, 447115528240, 0, -9999989980000⟩
                      (.leaf ⟨-2938864, 55261129, 999998998⟩
                        [⟨-2932708, 55203398, 999998998⟩, ⟨-2929630, 55185566, 999998998⟩])
                      (.leaf ⟨-2929630, 55185566, 999998998⟩
                        [⟨-2926552, 55183072, 999998998⟩, ⟨-2914240, 55173093, 999998998⟩])))
                  (.node ⟨-2914240, 4005121, -7610, 528757434010, 0, -9999989980000⟩
                    (.leaf ⟨-2914240, 55173093, 999998998⟩
                      [
                        ⟨-2889616, 55153136, 999998998⟩,
                        ⟨-2692623, 54993830, 999998998⟩,
                        ⟨-2298638, 54677144, 999998998⟩
                      ])
                    (.node ⟨-2298638, 4005121, -7566, 528719891406, 0, -9999989980000⟩
                      (.leaf ⟨-2298638, 54677144, 999998998⟩
                        [⟨-722699, 53433989, 999998998⟩, ⟨853241, 52226427, 999998998⟩])
                      (.leaf ⟨853241, 52226427, 999998998⟩
                        [⟨2429181, 51051714, 999998998⟩, ⟨4005121, 49907642, 999998998⟩]))))
                (.node ⟨4005121, 26068275, -6151, 518689079398, 0, -9999989980000⟩
                  (.node ⟨4005121, 15036698, -6606, 524098515034, 0, -9999989980000⟩
                    (.leaf ⟨4005121, 49907642, 999998998⟩
                      [
                        ⟨5581060, 48792247, 999998998⟩,
                        ⟨7157000, 47703800, 999998998⟩,
                        ⟨8732939, 46640872, 999998998⟩
                      ])
                    (.node ⟨8732939, 15036698, -6379, 521677314022, 0, -9999989980000⟩
                      (.leaf ⟨8732939, 46640872, 999998998⟩
                        [⟨10308879, 45602085, 999998998⟩, ⟨11884818, 44586406, 999998998⟩])
                      (.leaf ⟨11884818, 44586406, 999998998⟩
                        [⟨13460758, 43592591, 999998998⟩, ⟨15036698, 42619835, 999998998⟩])))
                  (.node ⟨15036698, 26068275, -5697, 510794083349, 0, -9999989980000⟩
                    (.leaf ⟨15036698, 42619835, 999998998⟩
                      [
                        ⟨16612638, 41667247, 999998998⟩,
                        ⟨18188577, 40734061, 999998998⟩,
                        ⟨19764517, 39819563, 999998998⟩
                      ])
                    (.node ⟨19764517, 26068275, -5527, 507097890692, 0, -9999989980000⟩
                      (.leaf ⟨19764517, 39819563, 999998998⟩
                        [⟨21340456, 38922979, 999998998⟩, ⟨22916396, 38043897, 999998998⟩])
                      (.leaf ⟨22916396, 38043897, 999998998⟩
                        [⟨24492335, 37181581, 999998998⟩, ⟨26068275, 36335565, 999998998⟩])))))
              (.node ⟨26068275, 98561501, -3620, 431028925380, 0, -9999989980000⟩
                (.node ⟨26068275, 51283310, -4615, 479516074695, 0, -9999989980000⟩
                  (.node ⟨26068275, 37099853, -4988, 492519076872, 0, -9999989980000⟩
                    (.leaf ⟨26068275, 36335565, 999998998⟩
                      [
                        ⟨27644215, 35505392, 999998998⟩,
                        ⟨29220155, 34690622, 999998998⟩,
                        ⟨30796094, 33890816, 999998998⟩
                      ])
                    (.node ⟨30796094, 37099853, -4850, 487991753900, 0, -9999989980000⟩
                      (.leaf ⟨30796094, 33890816, 999998998⟩
                        [⟨32372034, 33105550, 999998998⟩, ⟨33947974, 32334408, 999998998⟩])
                      (.leaf ⟨33947974, 32334408, 999998998⟩
                        [⟨35523914, 31577131, 999998998⟩, ⟨37099853, 30833346, 999998998⟩])))
                  (.node ⟨37099853, 51283310, -4325, 467591291900, 0, -9999989980000⟩
                    (.leaf ⟨37099853, 30833346, 999998998⟩
                      [
                        ⟨38675793, 30102729, 999998998⟩,
                        ⟨40251733, 29384951, 999998998⟩,
                        ⟨41827673, 28679869, 999998998⟩
                      ])
                    (.node ⟨41827673, 51283310, -4209, 462382144368, 0, -9999989980000⟩
                      (.leaf ⟨41827673, 28679869, 999998998⟩
                        [⟨43403612, 27987067, 999998998⟩, ⟨44979552, 27306321, 999998998⟩])
                      (.leaf ⟨44979552, 27306321, 999998998⟩
                        [⟨48131431, 25980114, 999998998⟩, ⟨51283310, 24699524, 999998998⟩]))))
                (.node ⟨51283310, 98561501, -3089, 395455883474, 0, -9999989980000⟩
                  (.node ⟨51283310, 73346466, -3540, 426169809460, 0, -9999989980000⟩
                    (.leaf ⟨51283310, 24699524, 999998998⟩
                      [
                        ⟨54435190, 23462881, 999998998⟩,
                        ⟨57587069, 22268574, 999998998⟩,
                        ⟨60738949, 21115393, 999998998⟩
                      ])
                    (.node ⟨60738949, 73346466, -3352, 413997667216, 0, -9999989980000⟩
                      (.leaf ⟨60738949, 21115393, 999998998⟩
                        [⟨63890828, 20001920, 999998998⟩, ⟨67042708, 18927051, 999998998⟩])
                      (.leaf ⟨67042708, 18927051, 999998998⟩
                        [⟨70194587, 17889714, 999998998⟩, ⟨73346466, 16888865, 999998998⟩])))
                  (.node ⟨73346466, 98561501, -2695, 363969876880, 0, -9999989980000⟩
                    (.node ⟨73346466, 85953984, -2900, 380914832500, 0, -9999989980000⟩
                      (.leaf ⟨73346466, 16888865, 999998998⟩
                        [⟨76498345, 15923483, 999998998⟩, ⟨79650225, 14992918, 999998998⟩])
                      (.leaf ⟨79650225, 14992918, 999998998⟩
                        [⟨82802104, 14096031, 999998998⟩, ⟨85953984, 13232389, 999998998⟩]))
                    (.node ⟨85953984, 98561501, -2489, 345642822327, 0, -9999989980000⟩
                      (.leaf ⟨85953984, 13232389, 999998998⟩
                        [⟨89105863, 12401037, 999998998⟩, ⟨92257743, 11601330, 999998998⟩])
                      (.leaf ⟨92257743, 11601330, 999998998⟩
                        [⟨95409622, 10832644, 999998998⟩, ⟨98561501, 10094372, 999998998⟩]))))))
            (.node ⟨98561501, 278218624, -562, 100730044016, 377, -10076348192566⟩
              (.node ⟨98561501, 186814124, -1139, 189305319007, 0, -9999989980000⟩
                (.node ⟨98561501, 142687813, -1681, 260104618417, 0, -9999989980000⟩
                  (.node ⟨98561501, 120624657, -1977, 294114243803, 0, -9999989980000⟩
                    (.leaf ⟨98561501, 10094372, 999998998⟩
                      [
                        ⟨101713380, 9385917, 999998998⟩,
                        ⟨104865260, 8706699, 999998998⟩,
                        ⟨108017139, 8056436, 999998998⟩
                      ])
                    (.node ⟨108017139, 120624657, -1843, 279094695014, 0, -9999989980000⟩
                      (.leaf ⟨108017139, 8056436, 999998998⟩
                        [⟨111169019, 7434364, 999998998⟩, ⟨114320898, 6840128, 999998998⟩])
                      (.leaf ⟨114320898, 6840128, 999998998⟩
                        [⟨117472778, 6273290, 999998998⟩, ⟨120624657, 5733457, 999998998⟩])))
                  (.node ⟨120624657, 142687813, -1385, 222879248575, 0, -9999989980000⟩
                    (.leaf ⟨120624657, 5733457, 999998998⟩
                      [
                        ⟨123776536, 5220091, 999998998⟩,
                        ⟨126928415, 4733024, 999998998⟩,
                        ⟨130080295, 4271804, 999998998⟩
                      ])
                    (.node ⟨130080295, 142687813, -1264, 206643564256, 0, -9999989980000⟩
                      (.leaf ⟨130080295, 4271804, 999998998⟩
                        [⟨133232174, 3836036, 999998998⟩, ⟨136384054, 3425412, 999998998⟩])
                      (.leaf ⟨136384054, 3425412, 999998998⟩
                        [⟨139535933, 3039627, 999998998⟩, ⟨142687813, 2678390, 999998998⟩]))))
                (.node ⟨142687813, 186814124, -598, 106661078864, 0, -9999989980000⟩
                  (.node ⟨142687813, 164750968, -845, 145951745250, 0, -9999989980000⟩
                    (.leaf ⟨142687813, 2678390, 999998998⟩
                      [
                        ⟨145839692, 2341404, 999998998⟩,
                        ⟨148991571, 2028386, 999998998⟩,
                        ⟨152143450, 1739053, 999998998⟩
                      ])
                    (.node ⟨152143450, 164750968, -734, 128605871406, 0, -9999989980000⟩
                      (.leaf ⟨152143450, 1739053, 999998998⟩
                        [⟨155295330, 1473129, 999998998⟩, ⟨158447209, 1230562, 999998998⟩])
                      (.leaf ⟨158447209, 1230562, 999998998⟩
                        [⟨161599089, 1010953, 999998998⟩, ⟨164750968, 814000, 999998998⟩])))
                  (.node ⟨164750968, 186814124, -351, 64723708706, 0, -9999989980000⟩
                    (.leaf ⟨164750968, 814000, 999998998⟩
                      [
                        ⟨167902848, 639668, 999998998⟩,
                        ⟨171054727, 487693, 999998998⟩,
                        ⟨174206606, 357719, 999998998⟩
                      ])
                    (.node ⟨174206606, 186814124, -252, 47077371980, 0, -9999989980000⟩
                      (.leaf ⟨174206606, 357719, 999998998⟩
                        [⟨177358485, 248320, 999998998⟩, ⟨180510365, 158876, 999998998⟩])
                      (.leaf ⟨180510365, 158876, 999998998⟩
                        [⟨183662244, 89365, 999998998⟩, ⟨186814124, 39720, 999998998⟩])))))
              (.node ⟨186814124, 278218624, -4, 772491532, 742, -10157341272028⟩
                (.node ⟨186814124, 230940434, -9, 1738080947, 317, -10063721217443⟩
                  (.node ⟨186814124, 208877279, -18, 3476141894, 113, -10022127585433⟩
                    (.leaf ⟨186814124, 39720, 999998998⟩
                      [
                        ⟨189966003, 9932, 999998998⟩,
                        ⟨193117883, 2, 999998998⟩,
                        ⟨196269762, 2, 999989073⟩
                      ])
                    (.node ⟨196269762, 208877279, 0, 20000, 189, -10037382925280⟩
                      (.leaf ⟨196269762, 2, 999989073⟩
                        [⟨199421641, 2, 999959294⟩, ⟨202573520, 2, 999909653⟩])
                      (.leaf ⟨202573520, 2, 999909653⟩
                        [⟨205725400, 2, 999840148⟩, ⟨208877279, 2, 999750712⟩])))
                  (.node ⟨208877279, 230940434, 0, 20000, 522, -10107626652674⟩
                    (.leaf ⟨208877279, 2, 999750712⟩
                      [
                        ⟨212029158, 2, 999641320⟩,
                        ⟨215181037, 2, 999512693⟩,
                        ⟨218332917, 2, 999365687⟩
                      ])
                    (.node ⟨218332917, 230940434, 0, 20000, 609, -10126982665075⟩
                      (.leaf ⟨218332917, 2, 999365687⟩
                        [⟨221484796, 2, 999200720⟩, ⟨224636675, 2, 999017893⟩])
                      (.leaf ⟨224636675, 2, 999017893⟩
                        [⟨227788554, 2, 998817058⟩, ⟨230940434, 2, 998598347⟩]))))
                (.node ⟨230940434, 278218624, 0, 20000, 1138, -10253657804282⟩
                  (.node ⟨230940434, 253003589, 0, 20000, 918, -10199046279936⟩
                    (.leaf ⟨230940434, 2, 998598347⟩
                      [
                        ⟨234092313, 2, 998362030⟩,
                        ⟨237244193, 2, 998107875⟩,
                        ⟨240396072, 2, 997836102⟩
                      ])
                    (.node ⟨240396072, 253003589, 0, 20000, 1001, -10219346000831⟩
                      (.leaf ⟨240396072, 2, 997836102⟩
                        [⟨243547952, 2, 997546926⟩, ⟨246699831, 2, 997239947⟩])
                      (.leaf ⟨246699831, 2, 997239947⟩
                        [⟨249851710, 2, 996915751⟩, ⟨253003589, 2, 996573972⟩])))
                  (.node ⟨253003589, 278218624, 0, 20000, 1330, -10303603622310⟩
                    (.node ⟨253003589, 265611107, 0, 20000, 1221, -10274999911908⟩
                      (.leaf ⟨253003589, 2, 996573972⟩
                        [⟨256155469, 2, 996214949⟩, ⟨259307348, 2, 995838564⟩])
                      (.leaf ⟨259307348, 2, 995838564⟩
                        [⟨262459228, 2, 995444937⟩, ⟨265611107, 2, 995034085⟩]))
                    (.node ⟨265611107, 278218624, 0, 20000, 1439, -10332894262174⟩
                      (.leaf ⟨265611107, 2, 995034085⟩
                        [⟨268762987, 2, 994606065⟩, ⟨271914866, 2, 994160877⟩])
                      (.leaf ⟨271914866, 2, 994160877⟩
                        [⟨275066745, 2, 993698664⟩, ⟨278218624, 2, 993219260⟩])))))))))
      (.node ⟨278218624, 999998997, 0, 20000, 13761, -17420607812180⟩
        (.node ⟨278218624, 884955399, 0, 20000, 8298, -13521793053318⟩
          (.node ⟨278218624, 634380991, 0, 20000, 4701, -11532575169826⟩
            (.node ⟨278218624, 454723867, 0, 20000, 3047, -10846202216562⟩
              (.node ⟨278218624, 366471246, 0, 20000, 2296, -10587426520760⟩
                (.node ⟨278218624, 322344935, 0, 20000, 1923, -10471329052940⟩
                  (.node ⟨278218624, 300281780, 0, 20000, 1736, -10416195540568⟩
                    (.leaf ⟨278218624, 2, 993219260⟩
                      [
                        ⟨281370504, 2, 992723043⟩,
                        ⟨284522383, 2, 992209532⟩,
                        ⟨287674263, 2, 991679302⟩
                      ])
                    (.node ⟨287674263, 300281780, 0, 20000, 1817, -10439835655974⟩
                      (.leaf ⟨287674263, 2, 991679302⟩
                        [⟨290826142, 2, 991131966⟩, ⟨293978022, 2, 990567759⟩])
                      (.leaf ⟨293978022, 2, 990567759⟩
                        [⟨297129901, 2, 989986820⟩, ⟨300281780, 2, 989388719⟩])))
                  (.node ⟨300281780, 322344935, 0, 20000, 2111, -10528795895967⟩
                    (.leaf ⟨300281780, 2, 989388719⟩
                      [
                        ⟨303433659, 2, 988773965⟩,
                        ⟨306585539, 2, 988142406⟩,
                        ⟨309737418, 2, 987493849⟩
                      ])
                    (.node ⟨309737418, 322344935, 0, 20000, 2190, -10553597385440⟩
                      (.leaf ⟨309737418, 2, 987493849⟩
                        [⟨312889297, 2, 986828659⟩, ⟨316041176, 2, 986146721⟩])
                      (.leaf ⟨316041176, 2, 986146721⟩
                        [⟨319193056, 2, 985447799⟩, ⟨322344935, 2, 984732255⟩]))))
                (.node ⟨322344935, 366471246, 0, 20000, 2669, -10711770194879⟩
                  (.node ⟨322344935, 344408091, 0, 20000, 2483, -10648712768316⟩
                    (.leaf ⟨322344935, 2, 984732255⟩
                      [
                        ⟨325496814, 2, 984000087⟩,
                        ⟨328648693, 2, 983250912⟩,
                        ⟨331800573, 2, 982485062⟩
                      ])
                    (.node ⟨331800573, 344408091, 0, 20000, 2562, -10675257608584⟩
                      (.leaf ⟨331800573, 2, 982485062⟩
                        [⟨334952452, 2, 981702583⟩, ⟨338104332, 2, 980903431⟩])
                      (.leaf ⟨338104332, 2, 980903431⟩
                        [⟨341256211, 2, 980087287⟩, ⟨344408091, 2, 979254500⟩])))
                  (.node ⟨344408091, 366471246, 0, 20000, 2855, -10776840590840⟩
                    (.leaf ⟨344408091, 2, 979254500⟩
                      [
                        ⟨347559970, 2, 978405061⟩,
                        ⟨350711849, 2, 977538958⟩,
                        ⟨353863728, 2, 976655910⟩
                      ])
                    (.node ⟨353863728, 366471246, 0, 20000, 2934, -10805127386858⟩
                      (.leaf ⟨353863728, 2, 976655910⟩
                        [⟨357015608, 2, 975756103⟩, ⟨360167487, 2, 974839598⟩])
                      (.leaf ⟨360167487, 2, 974839598⟩
                        [⟨363319367, 2, 973906380⟩, ⟨366471246, 2, 972956433⟩])))))
              (.node ⟨366471246, 454723867, 0, 20000, 3797, -11137867073929⟩
                (.node ⟨366471246, 410597557, 0, 20000, 3416, -10985580717232⟩
                  (.node ⟨366471246, 388534402, 0, 20000, 3228, -10913545286964⟩
                    (.leaf ⟨366471246, 2, 972956433⟩
                      [
                        ⟨369623126, 2, 971989535⟩,
                        ⟨372775005, 2, 971005781⟩,
                        ⟨375926884, 2, 970005243⟩
                      ])
                    (.node ⟨375926884, 388534402, 0, 20000, 3308, -10943956297044⟩
                      (.leaf ⟨375926884, 2, 970005243⟩
                        [⟨379078763, 2, 968987904⟩, ⟨382230643, 2, 967953733⟩])
                      (.leaf ⟨382230643, 2, 967953733⟩
                        [⟨385382522, 2, 966902709⟩, ⟨388534402, 2, 965834720⟩])))
                  (.node ⟨388534402, 410597557, 0, 20000, 3604, -11059644026076⟩
                    (.leaf ⟨388534402, 2, 965834720⟩
                      [
                        ⟨391686281, 2, 964749676⟩,
                        ⟨394838161, 2, 963647705⟩,
                        ⟨397990040, 2, 962528775⟩
                      ])
                    (.node ⟨397990040, 410597557, 0, 20000, 3685, -11092221745630⟩
                      (.leaf ⟨397990040, 2, 962528775⟩
                        [⟨401141919, 2, 961392855⟩, ⟨404293798, 2, 960239910⟩])
                      (.leaf ⟨404293798, 2, 960239910⟩
                        [⟨407445678, 2, 959069907⟩, ⟨410597557, 2, 957882815⟩]))))
                (.node ⟨410597557, 454723867, 0, 20000, 4179, -11298993365448⟩
                  (.node ⟨410597557, 432660712, 0, 20000, 3985, -11216095399890⟩
                    (.leaf ⟨410597557, 2, 957882815⟩
                      [
                        ⟨413749436, 2, 956678589⟩,
                        ⟨416901315, 2, 955457080⟩,
                        ⟨420053195, 2, 954218320⟩
                      ])
                    (.node ⟨420053195, 432660712, 0, 20000, 4067, -11250884037851⟩
                      (.leaf ⟨420053195, 2, 954218320⟩
                        [⟨423205074, 2, 952962318⟩, ⟨426356953, 2, 951689031⟩])
                      (.leaf ⟨426356953, 2, 951689031⟩
                        [⟨429508832, 2, 950398415⟩, ⟨432660712, 2, 949090425⟩])))
                  (.node ⟨432660712, 454723867, 0, 20000, 4372, -11383550301560⟩
                    (.leaf ⟨432660712, 2, 949090425⟩
                      [
                        ⟨435812591, 2, 947765013⟩,
                        ⟨438964471, 2, 946422131⟩,
                        ⟨442116350, 2, 945061732⟩
                      ])
                    (.node ⟨442116350, 454723867, 0, 20000, 4456, -11421041655704⟩
                      (.leaf ⟨442116350, 2, 945061732⟩
                        [⟨445268230, 2, 943683760⟩, ⟨448420109, 2, 942288165⟩])
                      (.leaf ⟨448420109, 2, 942288165⟩
                        [⟨451571988, 2, 940874892⟩, ⟨454723867, 2, 939443884⟩]))))))
            (.node ⟨454723867, 634380991, 0, 20000, 6327, -12354491826990⟩
              (.node ⟨454723867, 542976490, 0, 20000, 5388, -11862921784452⟩
                (.node ⟨454723867, 498850179, 0, 20000, 4970, -11658881334310⟩
                  (.node ⟨454723867, 476787023, 0, 20000, 4768, -11563648953680⟩
                    (.leaf ⟨454723867, 2, 939443884⟩
                      [
                        ⟨457875747, 2, 937995083⟩,
                        ⟨461027626, 2, 936528430⟩,
                        ⟨464179506, 2, 935043865⟩
                      ])
                    (.node ⟨464179506, 476787023, 0, 20000, 4853, -11603461745045⟩
                      (.leaf ⟨464179506, 2, 935043865⟩
                        [⟨467331385, 2, 933541291⟩, ⟨470483265, 2, 932020646⟩])
                      (.leaf ⟨470483265, 2, 932020646⟩
                        [⟨473635144, 2, 930481899⟩, ⟨476787023, 2, 928924983⟩])))
                  (.node ⟨476787023, 498850179, 0, 20000, 5173, -11756779860593⟩
                    (.leaf ⟨476787023, 2, 928924983⟩
                      [
                        ⟨479938902, 2, 927349827⟩,
                        ⟨483090782, 2, 925756358⟩,
                        ⟨486242661, 2, 924144504⟩
                      ])
                    (.node ⟨486242661, 498850179, 0, 20000, 5261, -11799940105620⟩
                      (.leaf ⟨486242661, 2, 924144504⟩
                        [⟨489394541, 2, 922514190⟩, ⟨492546420, 2, 920865339⟩])
                      (.leaf ⟨492546420, 2, 920865339⟩
                        [⟨495698300, 2, 919197870⟩, ⟨498850179, 2, 917511702⟩]))))
                (.node ⟨498850179, 542976490, 0, 20000, 5806, -12076200123010⟩
                  (.node ⟨498850179, 520913335, 0, 20000, 5590, -11964832080640⟩
                    (.leaf ⟨498850179, 2, 917511702⟩
                      [
                        ⟨502002058, 2, 915806755⟩,
                        ⟨505153937, 2, 914082939⟩,
                        ⟨508305817, 2, 912340170⟩
                      ])
                    (.node ⟨508305817, 520913335, 0, 20000, 5681, -12011471081256⟩
                      (.leaf ⟨508305817, 2, 912340170⟩
                        [⟨511457696, 2, 910578356⟩, ⟨514609576, 2, 908797408⟩])
                      (.leaf ⟨514609576, 2, 908797408⟩
                        [⟨517761455, 2, 906997233⟩, ⟨520913335, 2, 905177730⟩])))
                  (.node ⟨520913335, 542976490, 0, 20000, 6022, -12189907400744⟩
                    (.leaf ⟨520913335, 2, 905177730⟩
                      [
                        ⟨524065214, 2, 903338808⟩,
                        ⟨527217093, 2, 901480360⟩,
                        ⟨530368972, 2, 899602289⟩
                      ])
                    (.node ⟨530368972, 542976490, 0, 20000, 6116, -12240158822796⟩
                      (.leaf ⟨530368972, 2, 899602289⟩
                        [⟨533520852, 2, 897704483⟩, ⟨536672731, 2, 895786840⟩])
                      (.leaf ⟨536672731, 2, 895786840⟩
                        [⟨539824611, 2, 893849248⟩, ⟨542976490, 2, 891891592⟩])))))
              (.node ⟨542976490, 634380991, 0, 20000, 7234, -12870247012354⟩
                (.node ⟨542976490, 587102801, 0, 20000, 6704, -12564188546784⟩
                  (.node ⟨542976490, 565039646, 0, 20000, 6470, -12433208715290⟩
                    (.leaf ⟨542976490, 2, 891891592⟩
                      [
                        ⟨546128370, 2, 889913763⟩,
                        ⟨549280249, 2, 887915638⟩,
                        ⟨552432128, 2, 885897096⟩
                      ])
                    (.node ⟨552432128, 565039646, 0, 20000, 6568, -12487760045816⟩
                      (.leaf ⟨552432128, 2, 885897096⟩
                        [⟨555584007, 2, 883858019⟩, ⟨558735887, 2, 881798274⟩])
                      (.leaf ⟨558735887, 2, 881798274⟩
                        [⟨561887766, 2, 879717737⟩, ⟨565039646, 2, 877616276⟩])))
                  (.node ⟨565039646, 587102801, 0, 20000, 6938, -12697700406894⟩
                    (.leaf ⟨565039646, 2, 877616276⟩
                      [
                        ⟨568191525, 2, 875493755⟩,
                        ⟨571343405, 2, 873350034⟩,
                        ⟨574495284, 2, 871184978⟩
                      ])
                    (.node ⟨574495284, 587102801, 0, 20000, 7041, -12757308764722⟩
                      (.leaf ⟨574495284, 2, 871184978⟩
                        [⟨577647163, 2, 868998439⟩, ⟨580799042, 2, 866790271⟩])
                      (.leaf ⟨580799042, 2, 866790271⟩
                        [⟨583950922, 2, 864560322⟩, ⟨587102801, 2, 862308439⟩]))))
                (.node ⟨587102801, 634380991, 0, 20000, 7728, -13166833636608⟩
                  (.node ⟨587102801, 609165957, 0, 20000, 7429, -12986031709851⟩
                    (.leaf ⟨587102801, 2, 862308439⟩
                      [
                        ⟨590254681, 2, 860034465⟩,
                        ⟨593406560, 2, 857738241⟩,
                        ⟨596558440, 2, 855419601⟩
                      ])
                    (.node ⟨596558440, 609165957, 0, 20000, 7537, -13050916316326⟩
                      (.leaf ⟨596558440, 2, 855419601⟩
                        [⟨599710319, 2, 853078375⟩, ⟨602862198, 2, 850714393⟩])
                      (.leaf ⟨602862198, 2, 850714393⟩
                        [⟨606014077, 2, 848327482⟩, ⟨609165957, 2, 845917458⟩])))
                  (.node ⟨609165957, 634380991, 0, 20000, 7990, -13328395207260⟩
                    (.node ⟨609165957, 621773474, 0, 20000, 7833, -13231247637595⟩
                      (.leaf ⟨609165957, 2, 845917458⟩
                        [⟨612317836, 2, 843484140⟩, ⟨615469715, 2, 841027336⟩])
                      (.leaf ⟨615469715, 2, 841027336⟩
                        [⟨618621594, 2, 838546862⟩, ⟨621773474, 2, 836042515⟩]))
                    (.node ⟨621773474, 634380991, 0, 20000, 8148, -13427185636336⟩
                      (.leaf ⟨621773474, 2, 836042515⟩
                        [⟨624925353, 2, 833514101⟩, ⟨628077232, 2, 830961235⟩])
                      (.leaf ⟨628077232, 2, 830961235⟩
                        [⟨631229111, 2, 828379921⟩, ⟨634380991, 2, 825769959⟩])))))))
          (.node ⟨634380991, 884955399, 0, 20000, 13409, -17146939965347⟩
            (.node ⟨634380991, 795126838, 0, 20000, 11098, -15419653942834⟩
              (.node ⟨634380991, 722633613, 0, 20000, 9723, -14457791017346⟩
                (.node ⟨634380991, 678507302, 0, 20000, 8998, -13973391155708⟩
                  (.node ⟨634380991, 656444146, 0, 20000, 8657, -13751335132413⟩
                    (.leaf ⟨634380991, 2, 825769959⟩
                      [
                        ⟨637532870, 2, 823130607⟩,
                        ⟨640684750, 2, 820461925⟩,
                        ⟨643836629, 2, 817763724⟩
                      ])
                    (.node ⟨643836629, 656444146, 0, 20000, 8799, -13843361804012⟩
                      (.leaf ⟨643836629, 2, 817763724⟩
                        [⟨646988509, 2, 815035561⟩, ⟨650140388, 2, 812277653⟩])
                      (.leaf ⟨650140388, 2, 812277653⟩
                        [⟨653292267, 2, 809489199⟩, ⟨656444146, 2, 806670673⟩])))
                  (.node ⟨656444146, 678507302, 0, 20000, 9339, -14199138820096⟩
                    (.leaf ⟨656444146, 2, 806670673⟩
                      [
                        ⟨659596026, 2, 803821056⟩,
                        ⟨662747905, 2, 800940948⟩,
                        ⟨665899785, 2, 798029244⟩
                      ])
                    (.node ⟨665899785, 678507302, 0, 20000, 9489, -14299656959016⟩
                      (.leaf ⟨665899785, 2, 798029244⟩
                        [⟨669051664, 2, 795086533⟩, ⟨672203544, 2, 792111753⟩])
                      (.leaf ⟨672203544, 2, 792111753⟩
                        [⟨675355423, 2, 789105358⟩, ⟨678507302, 2, 786066452⟩]))))
                (.node ⟨678507302, 722633613, 0, 20000, 10449, -14958930145642⟩
                  (.node ⟨678507302, 700570458, 0, 20000, 10062, -14689829168840⟩
                    (.leaf ⟨678507302, 2, 786066452⟩
                      [
                        ⟨681659181, 2, 782995222⟩,
                        ⟨684811061, 2, 779891064⟩,
                        ⟨687962940, 2, 776753791⟩
                      ])
                    (.node ⟨687962940, 700570458, 0, 20000, 10222, -14800579957178⟩
                      (.leaf ⟨687962940, 2, 776753791⟩
                        [⟨691114820, 2, 773583185⟩, ⟨694266699, 2, 770378576⟩])
                      (.leaf ⟨694266699, 2, 770378576⟩
                        [⟨697418579, 2, 767140250⟩, ⟨700570458, 2, 763866943⟩])))
                  (.node ⟨700570458, 722633613, 0, 20000, 10836, -15232226697100⟩
                    (.leaf ⟨700570458, 2, 763866943⟩
                      [
                        ⟨703722337, 2, 760559407⟩,
                        ⟨706874216, 2, 757216086⟩,
                        ⟨710026096, 2, 753837657⟩
                      ])
                    (.node ⟨710026096, 722633613, 0, 20000, 11008, -15355080262832⟩
                      (.leaf ⟨710026096, 2, 753837657⟩
                        [⟨713177975, 2, 750423016⟩, ⟨716329854, 2, 746972123⟩])
                      (.leaf ⟨716329854, 2, 746972123⟩
                        [⟨719481733, 2, 743484567⟩, ⟨722633613, 2, 739959531⟩])))))
              (.node ⟨722633613, 795126838, 0, 20000, 12771, -16657625623215⟩
                (.node ⟨722633613, 766759924, 0, 20000, 12131, -16175966442608⟩
                  (.node ⟨722633613, 744696768, 0, 20000, 11673, -15837260130490⟩
                    (.leaf ⟨722633613, 2, 739959531⟩
                      [
                        ⟨725785492, 2, 736397356⟩,
                        ⟨728937371, 2, 732796407⟩,
                        ⟨732089250, 2, 729157517⟩
                      ])
                    (.node ⟨732089250, 744696768, 0, 20000, 11860, -15974954886740⟩
                      (.leaf ⟨732089250, 2, 729157517⟩
                        [⟨735241130, 2, 725479042⟩, ⟨738393009, 2, 721761380⟩])
                      (.leaf ⟨738393009, 2, 721761380⟩
                        [⟨741544889, 2, 718003490⟩, ⟨744696768, 2, 714204995⟩])))
                  (.node ⟨744696768, 766759924, 0, 20000, 12589, -16519641343865⟩
                    (.leaf ⟨744696768, 2, 714204995⟩
                      [
                        ⟨747848648, 2, 710365551⟩,
                        ⟨751000527, 2, 706484023⟩,
                        ⟨754152406, 2, 702560724⟩
                      ])
                    (.node ⟨754152406, 766759924, 0, 20000, 12795, -16675876571175⟩
                      (.leaf ⟨754152406, 2, 702560724⟩
                        [⟨757304285, 2, 698593770⟩, ⟨760456165, 2, 694583994⟩])
                      (.leaf ⟨760456165, 2, 694583994⟩
                        [⟨763608044, 2, 690529046⟩, ⟨766759924, 2, 686429910⟩]))))
                (.node ⟨766759924, 795126838, 0, 20000, 13766, -17424512529080⟩
                  (.node ⟨766759924, 784095260, 0, 20000, 13490, -17209682741380⟩
                    (.leaf ⟨766759924, 2, 686429910⟩
                      [
                        ⟨769911803, 2, 682284273⟩,
                        ⟨773063683, 2, 678092904⟩,
                        ⟨776215562, 2, 673853481⟩
                      ])
                    (.node ⟨776215562, 784095260, 0, 20000, 13719, -17387809923079⟩
                      (.leaf ⟨776215562, 2, 673853481⟩
                        [⟨779367441, 2, 669566800⟩, ⟨780943380, 2, 667404596⟩])
                      (.leaf ⟨780943380, 2, 667404596⟩
                        [⟨782519320, 2, 665230269⟩, ⟨784095260, 2, 663043698⟩])))
                  (.node ⟨784095260, 795126838, 0, 20000, 14200, -17765367569800⟩
                    (.leaf ⟨784095260, 2, 663043698⟩
                      [
                        ⟨785671200, 2, 660844775⟩,
                        ⟨787247139, 2, 658632679⟩,
                        ⟨788823079, 2, 656407772⟩
                      ])
                    (.node ⟨788823079, 795126838, 0, 20000, 14323, -17862654167757⟩
                      (.leaf ⟨788823079, 2, 656407772⟩
                        [⟨790399019, 2, 654170150⟩, ⟨791974959, 2, 651919683⟩])
                      (.leaf ⟨791974959, 2, 651919683⟩
                        [⟨793550898, 2, 649656055⟩, ⟨795126838, 2, 647378633⟩]))))))
            (.node ⟨795126838, 884955399, 0, 20000, 17545, -20501394926260⟩
              (.node ⟨795126838, 839253148, 0, 20000, 15809, -19059224649337⟩
                (.node ⟨795126838, 817189993, 0, 20000, 15117, -18497251769555⟩
                  (.node ⟨795126838, 806158415, 0, 20000, 14797, -18240117823809⟩
                    (.leaf ⟨795126838, 2, 647378633⟩
                      [
                        ⟨796702778, 2, 645087975⟩,
                        ⟨798278718, 2, 642783950⟩,
                        ⟨799854657, 2, 640466418⟩
                      ])
                    (.node ⟨799854657, 806158415, 0, 20000, 14929, -18345975675944⟩
                      (.leaf ⟨799854657, 2, 640466418⟩
                        [⟨801430597, 2, 638134928⟩, ⟨803006536, 2, 635789110⟩])
                      (.leaf ⟨803006536, 2, 635789110⟩
                        [⟨804582476, 2, 633429349⟩, ⟨806158415, 2, 631055501⟩])))
                  (.node ⟨806158415, 817189993, 0, 20000, 15436, -18755310827864⟩
                    (.leaf ⟨806158415, 2, 631055501⟩
                      [
                        ⟨807734355, 2, 628667411⟩,
                        ⟨809310295, 2, 626264870⟩,
                        ⟨810886235, 2, 623847027⟩
                      ])
                    (.node ⟨810886235, 817189993, 0, 20000, 15578, -18870756029892⟩
                      (.leaf ⟨810886235, 2, 623847027⟩
                        [⟨812462174, 2, 621414471⟩, ⟨814038114, 2, 618967029⟩])
                      (.leaf ⟨814038114, 2, 618967029⟩
                        [⟨815614053, 2, 616504531⟩, ⟨817189993, 2, 614026805⟩]))))
                (.node ⟨817189993, 839253148, 0, 20000, 16501, -19628850486570⟩
                  (.node ⟨817189993, 828221570, 0, 20000, 16127, -19320061798504⟩
                    (.leaf ⟨817189993, 2, 614026805⟩
                      [
                        ⟨818765932, 2, 611533602⟩,
                        ⟨820341872, 2, 609024166⟩,
                        ⟨821917812, 2, 606498964⟩
                      ])
                    (.node ⟨821917812, 828221570, 0, 20000, 16280, -19446139559480⟩
                      (.leaf ⟨821917812, 2, 606498964⟩
                        [⟨823493752, 2, 603957806⟩, ⟨825069691, 2, 601400499⟩])
                      (.leaf ⟨825069691, 2, 601400499⟩
                        [⟨826645631, 2, 598826843⟩, ⟨828221570, 2, 596236636⟩])))
                  (.node ⟨828221570, 839253148, 0, 20000, 16875, -19939658846875⟩
                    (.leaf ⟨828221570, 2, 596236636⟩
                      [
                        ⟨829797510, 2, 593629670⟩,
                        ⟨831373449, 2, 591005188⟩,
                        ⟨832949389, 2, 588363487⟩
                      ])
                    (.node ⟨832949389, 839253148, 0, 20000, 17042, -20079114576298⟩
                      (.leaf ⟨832949389, 2, 588363487⟩
                        [⟨834525329, 2, 585704392⟩, ⟨836101269, 2, 583027675⟩])
                      (.leaf ⟨836101269, 2, 583027675⟩
                        [⟨837677208, 2, 580333107⟩, ⟨839253148, 2, 577620446⟩])))))
              (.node ⟨839253148, 884955399, 0, 20000, 19222, -21932289394946⟩
                (.node ⟨839253148, 861316304, 0, 20000, 18142, -21006899079092⟩
                  (.node ⟨839253148, 850284726, 0, 20000, 17692, -20625432188644⟩
                    (.leaf ⟨839253148, 2, 577620446⟩
                      [
                        ⟨840829088, 2, 574889449⟩,
                        ⟨842405028, 2, 572139871⟩,
                        ⟨843980967, 2, 569371456⟩
                      ])
                    (.node ⟨843980967, 850284726, 0, 20000, 17875, -20780268900125⟩
                      (.leaf ⟨843980967, 2, 569371456⟩
                        [⟨845556907, 2, 566583939⟩, ⟨847132847, 2, 563776926⟩])
                      (.leaf ⟨847132847, 2, 563776926⟩
                        [⟨848708787, 2, 560950088⟩, ⟨850284726, 2, 558103358⟩])))
                  (.node ⟨850284726, 861316304, 0, 20000, 18591, -21389953236044⟩
                    (.leaf ⟨850284726, 2, 558103358⟩
                      [
                        ⟨851860666, 2, 555236445⟩,
                        ⟨853436605, 2, 552349063⟩,
                        ⟨855012545, 2, 549440907⟩
                      ])
                    (.node ⟨855012545, 861316304, 0, 20000, 18793, -21563094380232⟩
                      (.leaf ⟨855012545, 2, 549440907⟩
                        [⟨856588484, 2, 546511673⟩, ⟨858164424, 2, 543561036⟩])
                      (.leaf ⟨858164424, 2, 543561036⟩
                        [⟨859740364, 2, 540588680⟩, ⟨861316304, 2, 537594272⟩]))))
                (.node ⟨861316304, 884955399, 0, 20000, 20230, -22807501679060⟩
                  (.node ⟨861316304, 872347882, 0, 20000, 19588, -22248833334044⟩
                    (.leaf ⟨861316304, 2, 537594272⟩
                      [
                        ⟨862892243, 2, 534577470⟩,
                        ⟨864468183, 2, 531537924⟩,
                        ⟨866044123, 2, 528475274⟩
                      ])
                    (.node ⟨866044123, 872347882, 0, 20000, 19812, -22443303111624⟩
                      (.leaf ⟨866044123, 2, 528475274⟩
                        [⟨867620063, 2, 525389154⟩, ⟨869196002, 2, 522279192⟩])
                      (.leaf ⟨869196002, 2, 522279192⟩
                        [⟨870771942, 2, 519144990⟩, ⟨872347882, 2, 515986153⟩])))
                  (.node ⟨872347882, 884955399, 0, 20000, 20791, -23298998777240⟩
                    (.node ⟨872347882, 878651640, 0, 20000, 20450, -22999899502450⟩
                      (.leaf ⟨872347882, 2, 515986153⟩
                        [⟨873923822, 2, 512802276⟩, ⟨875499761, 2, 509592939⟩])
                      (.leaf ⟨875499761, 2, 509592939⟩
                        [⟨877075701, 2, 506357351⟩, ⟨878651640, 2, 503095253⟩]))
                    (.node ⟨878651640, 884955399, 0, 20000, 21133, -23600053907027⟩
                      (.leaf ⟨878651640, 2, 503095253⟩
                        [⟨880227580, 2, 499806298⟩, ⟨881803519, 2, 496490014⟩])
                      (.leaf ⟨881803519, 2, 496490014⟩
                        [⟨883379459, 2, 493145914⟩, ⟨884955399, 2, 489773504⟩]))))))))
        (.node ⟨884955399, 999998997, 0, 20000, 42573, -43662645141889⟩
          (.node ⟨884955399, 980693735, 0, 20000, 32164, -33716878556472⟩
            (.node ⟨884955399, 947205017, 0, 20000, 26516, -28455395195152⟩
              (.node ⟨884955399, 925141861, 0, 20000, 24316, -26447484936340⟩
                (.node ⟨884955399, 907018554, 0, 20000, 22905, -25175820018185⟩
                  (.node ⟨884955399, 895986977, 0, 20000, 22163, -24512866978754⟩
                    (.leaf ⟨884955399, 2, 489773504⟩
                      [
                        ⟨886531339, 2, 486372273⟩,
                        ⟨888107278, 2, 482941695⟩,
                        ⟨889683218, 2, 479481061⟩
                      ])
                    (.node ⟨889683218, 895986977, 0, 20000, 22458, -24775949400884⟩
                      (.leaf ⟨889683218, 2, 479481061⟩
                        [⟨891259158, 2, 475989026⟩, ⟨892835098, 2, 472465877⟩])
                      (.leaf ⟨892835098, 2, 472465877⟩
                        [⟨894411037, 2, 468911019⟩, ⟨895986977, 2, 465323831⟩])))
                  (.node ⟨895986977, 907018554, 0, 20000, 23647, -25842808264192⟩
                    (.leaf ⟨895986977, 2, 465323831⟩
                      [
                        ⟨897562917, 2, 461703691⟩,
                        ⟨899138857, 2, 458048459⟩,
                        ⟨900714796, 2, 454358736⟩
                      ])
                    (.node ⟨900714796, 907018554, 0, 20000, 23988, -26150686879900⟩
                      (.leaf ⟨900714796, 2, 454358736⟩
                        [⟨902290736, 2, 450633923⟩, ⟨903866675, 2, 446873308⟩])
                      (.leaf ⟨903866675, 2, 446873308⟩
                        [⟨905442615, 2, 443074231⟩, ⟨907018554, 2, 439237566⟩]))))
                (.node ⟨907018554, 925141861, 0, 20000, 26034, -28013154470562⟩
                  (.node ⟨907018554, 918050133, 0, 20000, 25383, -27417792700879⟩
                    (.leaf ⟨907018554, 2, 439237566⟩
                      [
                        ⟨908594494, 2, 435362662⟩,
                        ⟨910170434, 2, 431447173⟩,
                        ⟨911746374, 2, 427490683⟩
                      ])
                    (.node ⟨911746374, 918050133, 0, 20000, 25785, -27785168843605⟩
                      (.leaf ⟨911746374, 2, 427490683⟩
                        [⟨913322313, 2, 423493243⟩, ⟨914898253, 2, 419451739⟩])
                      (.leaf ⟨914898253, 2, 419451739⟩
                        [⟨916474193, 2, 415366533⟩, ⟨918050133, 2, 411236635⟩])))
                  (.node ⟨918050133, 925141861, 0, 20000, 27049, -28945945893118⟩
                    (.leaf ⟨918050133, 2, 411236635⟩
                      [
                        ⟨919626072, 2, 407059027⟩,
                        ⟨921202012, 2, 402835165⟩,
                        ⟨921989982, 2, 400703887⟩
                      ])
                    (.node ⟨921989982, 925141861, 0, 20000, 27442, -29308542171524⟩
                      (.leaf ⟨921989982, 2, 400703887⟩
                        [⟨922777952, 2, 398560338⟩, ⟨923565922, 2, 396404614⟩])
                      (.leaf ⟨923565922, 2, 396404614⟩
                        [⟨924353892, 2, 394236566⟩, ⟨925141861, 2, 392054514⟩])))))
              (.node ⟨925141861, 947205017, 0, 20000, 30521, -32173199334089⟩
                (.node ⟨925141861, 936173439, 0, 20000, 29036, -30786587305400⟩
                  (.node ⟨925141861, 930657650, 0, 20000, 28379, -30175984445209⟩
                    (.leaf ⟨925141861, 2, 392054514⟩
                      [
                        ⟨925929831, 2, 389859185⟩,
                        ⟨926717801, 2, 387651004⟩,
                        ⟨927505771, 2, 385429817⟩
                      ])
                    (.node ⟨927505771, 930657650, 0, 20000, 28645, -30422977872950⟩
                      (.leaf ⟨927505771, 2, 385429817⟩
                        [⟨928293740, 2, 383193348⟩, ⟨929081710, 2, 380943229⟩])
                      (.leaf ⟨929081710, 2, 380943229⟩
                        [⟨929869680, 2, 378679532⟩, ⟨930657650, 2, 376401178⟩])))
                  (.node ⟨930657650, 936173439, 0, 20000, 29692, -31398039209828⟩
                    (.leaf ⟨930657650, 2, 376401178⟩
                      [
                        ⟨931445619, 2, 374107178⟩,
                        ⟨932233589, 2, 371798993⟩,
                        ⟨933021559, 2, 369476308⟩
                      ])
                    (.node ⟨933021559, 936173439, 0, 20000, 29990, -31676394435010⟩
                      (.leaf ⟨933021559, 2, 369476308⟩
                        [⟨933809529, 2, 367136341⟩, ⟨934597499, 2, 364781544⟩])
                      (.leaf ⟨934597499, 2, 364781544⟩
                        [⟨935385469, 2, 362411713⟩, ⟨936173439, 2, 360023709⟩]))))
                (.node ⟨936173439, 947205017, 0, 20000, 32007, -33568978630596⟩
                  (.node ⟨936173439, 941689228, 0, 20000, 31166, -32778079600788⟩
                    (.leaf ⟨936173439, 2, 360023709⟩
                      [
                        ⟨936961409, 2, 357620017⟩,
                        ⟨937749378, 2, 355200476⟩,
                        ⟨938537348, 2, 352761715⟩
                      ])
                    (.node ⟨938537348, 941689228, 0, 20000, 31500, -33091909882000⟩
                      (.leaf ⟨938537348, 2, 352761715⟩
                        [⟨939325318, 2, 350306674⟩, ⟨940113288, 2, 347834131⟩])
                      (.leaf ⟨940113288, 2, 347834131⟩
                        [⟨940901258, 2, 345342182⟩, ⟨941689228, 2, 342833151⟩])))
                  (.node ⟨941689228, 947205017, 0, 20000, 32847, -34361209611039⟩
                    (.leaf ⟨941689228, 2, 342833151⟩
                      [
                        ⟨942477198, 2, 340304196⟩,
                        ⟨943265168, 2, 337756270⟩,
                        ⟨944053137, 2, 335189622⟩
                      ])
                    (.node ⟨944053137, 947205017, 0, 20000, 33232, -34725089516864⟩
                      (.leaf ⟨944053137, 2, 335189622⟩
                        [⟨944841107, 2, 332601319⟩, ⟨945629077, 2, 329994403⟩])
                      (.leaf ⟨945629077, 2, 329994403⟩
                        [⟨946417047, 2, 327364912⟩, ⟨947205017, 2, 324715346⟩]))))))
            (.node ⟨947205017, 980693735, 0, 20000, 42663, -43749595608259⟩
              (.node ⟨947205017, 969268172, 0, 20000, 38675, -39910830962700⟩
                (.node ⟨947205017, 958236594, 0, 20000, 35919, -37276071400714⟩
                  (.node ⟨947205017, 952720806, 0, 20000, 34784, -36196144510464⟩
                    (.leaf ⟨947205017, 2, 324715346⟩
                      [
                        ⟨947992987, 2, 322043462⟩,
                        ⟨948780957, 2, 319349528⟩,
                        ⟨949568927, 2, 316633137⟩
                      ])
                    (.node ⟨949568927, 952720806, 0, 20000, 35229, -36619181164314⟩
                      (.leaf ⟨949568927, 2, 316633137⟩
                        [⟨950356896, 2, 313893024⟩, ⟨951144866, 2, 311129868⟩])
                      (.leaf ⟨951144866, 2, 311129868⟩
                        [⟨951932836, 2, 308341636⟩, ⟨952720806, 2, 305529277⟩])))
                  (.node ⟨952720806, 958236594, 0, 20000, 37053, -38358122757305⟩
                    (.leaf ⟨952720806, 2, 305529277⟩
                      [
                        ⟨953508775, 2, 302690879⟩,
                        ⟨954296745, 2, 299826727⟩,
                        ⟨955084715, 2, 296935964⟩
                      ])
                    (.node ⟨955084715, 958236594, 0, 20000, 37579, -38861068386666⟩
                      (.leaf ⟨955084715, 2, 296935964⟩
                        [⟨955872685, 2, 294017216⟩, ⟨956660654, 2, 291071767⟩])
                      (.leaf ⟨956660654, 2, 291071767⟩
                        [⟨957448624, 2, 288095418⟩, ⟨958236594, 2, 285091443⟩]))))
                (.node ⟨958236594, 969268172, 0, 20000, 41432, -42561744202456⟩
                  (.node ⟨958236594, 963752383, 0, 20000, 39769, -40961044582506⟩
                    (.leaf ⟨958236594, 2, 285091443⟩
                      [
                        ⟨959024564, 2, 282055595⟩,
                        ⟨959812534, 2, 278988942⟩,
                        ⟨960600504, 2, 275891605⟩
                      ])
                    (.node ⟨960600504, 963752383, 0, 20000, 40408, -41575556719152⟩
                      (.leaf ⟨960600504, 2, 275891605⟩
                        [⟨961388474, 2, 272758636⟩, ⟨962176444, 2, 269593097⟩])
                      (.leaf ⟨962176444, 2, 269593097⟩
                        [⟨962964413, 2, 266393611⟩, ⟨963752383, 2, 263155547⟩])))
                  (.node ⟨963752383, 969268172, 0, 20000, 43095, -44166976373985⟩
                    (.leaf ⟨963752383, 2, 263155547⟩
                      [
                        ⟨964540353, 2, 259881388⟩,
                        ⟨965328323, 2, 256569809⟩,
                        ⟨966116293, 2, 253217620⟩
                      ])
                    (.node ⟨966116293, 969268172, 0, 20000, 43886, -44932022617438⟩
                      (.leaf ⟨966116293, 2, 253217620⟩
                        [⟨966904263, 2, 249823716⟩, ⟨967692233, 2, 246388128⟩])
                      (.leaf ⟨967692233, 2, 246388128⟩
                        [⟨968480203, 2, 242909222⟩, ⟨969268172, 2, 239385291⟩])))))
              (.node ⟨969268172, 980693735, 0, 20000, 50364, -51226961042344⟩
                (.node ⟨969268172, 974783962, 0, 20000, 47326, -48268742006842⟩
                  (.node ⟨969268172, 972026067, 0, 20000, 46128, -47105010248336⟩
                    (.leaf ⟨969268172, 2, 239385291⟩
                      [
                        ⟨969662157, 2, 237605268⟩,
                        ⟨970056142, 2, 235812823⟩,
                        ⟨970450127, 2, 234008250⟩
                      ])
                    (.node ⟨970450127, 972026067, 0, 20000, 46605, -47568168770685⟩
                      (.leaf ⟨970450127, 2, 234008250⟩
                        [⟨970844112, 2, 232191305⟩, ⟨971238097, 2, 230361726⟩])
                      (.leaf ⟨971238097, 2, 230361726⟩
                        [⟨971632082, 2, 228519260⟩, ⟨972026067, 2, 226663636⟩])))
                  (.node ⟨972026067, 974783962, 0, 20000, 48523, -49433129105661⟩
                    (.leaf ⟨972026067, 2, 226663636⟩
                      [
                        ⟨972420052, 2, 224794584⟩,
                        ⟨972814037, 2, 222911801⟩,
                        ⟨973208022, 2, 221015005⟩
                      ])
                    (.node ⟨973208022, 974783962, 0, 20000, 49072, -49967712829424⟩
                      (.leaf ⟨973208022, 2, 221015005⟩
                        [⟨973602007, 2, 219103892⟩, ⟨973995992, 2, 217178151⟩])
                      (.leaf ⟨973995992, 2, 217178151⟩
                        [⟨974389977, 2, 215237462⟩, ⟨974783962, 2, 213281486⟩]))))
                (.node ⟨974783962, 980693735, 0, 20000, 53200, -53996588341200⟩
                  (.node ⟨974783962, 977541856, 0, 20000, 51307, -52147075230607⟩
                    (.leaf ⟨974783962, 2, 213281486⟩
                      [
                        ⟨975177946, 2, 211309897⟩,
                        ⟨975571931, 2, 209322321⟩,
                        ⟨975965916, 2, 207318410⟩
                      ])
                    (.node ⟨975965916, 977541856, 0, 20000, 51948, -52773011279928⟩
                      (.leaf ⟨975965916, 2, 207318410⟩
                        [⟨976359901, 2, 205297779⟩, ⟨976753886, 2, 203260041⟩])
                      (.leaf ⟨976753886, 2, 203260041⟩
                        [⟨977147871, 2, 201204811⟩, ⟨977541856, 2, 199131657⟩])))
                  (.node ⟨977541856, 980693735, 0, 20000, 54856, -55616997142520⟩
                    (.node ⟨977541856, 979117795, 0, 20000, 53812, -54595183412900⟩
                      (.leaf ⟨977541856, 2, 199131657⟩
                        [⟨977935841, 2, 197040160⟩, ⟨978329825, 2, 194929887⟩])
                      (.leaf ⟨978329825, 2, 194929887⟩
                        [⟨978723810, 2, 192800369⟩, ⟨979117795, 2, 190651138⟩]))
                    (.node ⟨979117795, 980693735, 0, 20000, 55899, -56638656237735⟩
                      (.leaf ⟨979117795, 2, 190651138⟩
                        [⟨979511780, 2, 188481711⟩, ⟨979905765, 2, 186290388⟩])
                      (.leaf ⟨979905765, 2, 186290388⟩
                        [⟨980299750, 2, 184077063⟩, ⟨980693735, 2, 181841766⟩])))))))
          (.node ⟨980693735, 999998997, 0, 20000, 94193, -94484063863829⟩
            (.node ⟨980693735, 995468169, 0, 20000, 75581, -76030041850143⟩
              (.node ⟨980693735, 989952380, 0, 20000, 65975, -66543526705525⟩
                (.node ⟨980693735, 985815539, 0, 20000, 61320, -61960456340280⟩
                  (.node ⟨980693735, 983451629, 0, 20000, 59181, -59858392716994⟩
                    (.leaf ⟨980693735, 2, 181841766⟩
                      [
                        ⟨981087720, 2, 179583925⟩,
                        ⟨981481704, 2, 177302951⟩,
                        ⟨981875689, 2, 174998220⟩
                      ])
                    (.node ⟨981875689, 983451629, 0, 20000, 60142, -60802496469578⟩
                      (.leaf ⟨981875689, 2, 174998220⟩
                        [⟨982269674, 2, 172669114⟩, ⟨982663659, 2, 170313869⟩])
                      (.leaf ⟨982663659, 2, 170313869⟩
                        [⟨983057644, 2, 167930415⟩, ⟨983451629, 2, 165520245⟩])))
                  (.node ⟨983451629, 985815539, 0, 20000, 63816, -64416570176544⟩
                    (.leaf ⟨983451629, 2, 165520245⟩
                      [
                        ⟨983845614, 2, 163082581⟩,
                        ⟨984239599, 2, 160616656⟩,
                        ⟨984633584, 2, 158119338⟩
                      ])
                    (.node ⟨984633584, 985815539, 0, 20000, 65017, -65599496972537⟩
                      (.leaf ⟨984633584, 2, 158119338⟩
                        [⟨985027569, 2, 155589268⟩, ⟨985224561, 2, 154315169⟩])
                      (.leaf ⟨985224561, 2, 154315169⟩
                        [⟨985421554, 2, 153028016⟩, ⟨985815539, 2, 150434652⟩]))))
                (.node ⟨985815539, 989952380, 0, 20000, 71738, -72230787580624⟩
                  (.node ⟨985815539, 988179448, 0, 20000, 69197, -69721598602318⟩
                    (.leaf ⟨985815539, 2, 150434652⟩
                      [
                        ⟨986209524, 2, 147803657⟩,
                        ⟨986603509, 2, 145136302⟩,
                        ⟨986997494, 2, 142433301⟩
                      ])
                    (.node ⟨986997494, 988179448, 0, 20000, 70699, -71204540751229⟩
                      (.leaf ⟨986997494, 2, 142433301⟩
                        [⟨987391479, 2, 139688922⟩, ⟨987588471, 2, 138302344⟩])
                      (.leaf ⟨987588471, 2, 138302344⟩
                        [⟨987785463, 2, 136902873⟩, ⟨988179448, 2, 134077034⟩])))
                  (.node ⟨988179448, 989952380, 0, 20000, 75125, -75578996637250⟩
                    (.leaf ⟨988179448, 2, 134077034⟩
                      [
                        ⟨988573433, 2, 131201536⟩,
                        ⟨988770425, 2, 129749248⟩,
                        ⟨988967418, 2, 128281936⟩
                      ])
                    (.node ⟨988967418, 989952380, 0, 20000, 76390, -76830461064050⟩
                      (.leaf ⟨988967418, 2, 128281936⟩
                        [⟨989361403, 2, 125311765⟩, ⟨989558395, 2, 123809527⟩])
                      (.leaf ⟨989558395, 2, 123809527⟩
                        [⟨989755388, 2, 122289684⟩, ⟨989952380, 2, 120757819⟩])))))
              (.node ⟨989952380, 995468169, 0, 20000, 91705, -92013125697620⟩
                (.node ⟨989952380, 992710275, 0, 20000, 83803, -84172791020384⟩
                  (.node ⟨989952380, 991331328, 0, 20000, 80733, -81130326581414⟩
                    (.leaf ⟨989952380, 2, 120757819⟩
                      [
                        ⟨990149373, 2, 119213470⟩,
                        ⟨990346365, 2, 117655655⟩,
                        ⟨990543358, 2, 116078966⟩
                      ])
                    (.node ⟨990543358, 991331328, 0, 20000, 81904, -82290567311072⟩
                      (.leaf ⟨990543358, 2, 116078966⟩
                        [⟨990740350, 2, 114488419⟩, ⟨990937343, 2, 112883517⟩])
                      (.leaf ⟨990937343, 2, 112883517⟩
                        [⟨991134335, 2, 111263713⟩, ⟨991331328, 2, 109625174⟩])))
                  (.node ⟨991331328, 992710275, 0, 20000, 86872, -87216347515856⟩
                    (.leaf ⟨991331328, 2, 109625174⟩
                      [
                        ⟨991528320, 2, 107968444⟩,
                        ⟨991725313, 2, 106295093⟩,
                        ⟨991922305, 2, 104604514⟩
                      ])
                    (.node ⟨991922305, 992710275, 0, 20000, 88310, -88643132129900⟩
                      (.leaf ⟨991922305, 2, 104604514⟩
                        [⟨992119298, 2, 102895986⟩, ⟨992316290, 2, 101168056⟩])
                      (.leaf ⟨992316290, 2, 101168056⟩
                        [⟨992513283, 2, 99417025⟩, ⟨992710275, 2, 97645951⟩]))))
                (.node ⟨992710275, 995468169, 0, 20000, 99608, -99865335024976⟩
                  (.node ⟨992710275, 993892230, 0, 20000, 93889, -94182100282917⟩
                    (.leaf ⟨992710275, 2, 97645951⟩
                      [
                        ⟨992907268, 2, 95853990⟩,
                        ⟨993005764, 2, 94953211⟩,
                        ⟨993104260, 2, 94040288⟩
                      ])
                    (.node ⟨993104260, 993892230, 0, 20000, 95075, -95360284323375⟩
                      (.leaf ⟨993104260, 2, 94040288⟩
                        [⟨993301253, 2, 92203894⟩, ⟨993498245, 2, 90343868⟩])
                      (.leaf ⟨993498245, 2, 90343868⟩
                        [⟨993695238, 2, 88459156⟩, ⟨993892230, 2, 86548667⟩])))
                  (.node ⟨993892230, 995468169, 0, 20000, 103898, -104131468015702⟩
                    (.node ⟨993892230, 994680199, 0, 20000, 100641, -100892380093174⟩
                      (.leaf ⟨993892230, 2, 86548667⟩
                        [⟨994089222, 2, 84609580⟩, ⟨994286214, 2, 82642123⟩])
                      (.leaf ⟨994286214, 2, 82642123⟩
                        [⟨994483207, 2, 80645527⟩, ⟨994680199, 2, 78618470⟩]))
                    (.node ⟨994680199, 995468169, 0, 20000, 107155, -107371844416520⟩
                      (.leaf ⟨994680199, 2, 78618470⟩
                        [⟨994877192, 2, 76559481⟩, ⟨995074184, 2, 74467023⟩])
                      (.leaf ⟨995074184, 2, 74467023⟩
                        [⟨995271177, 2, 72339446⟩, ⟨995468169, 2, 70175011⟩]))))))
            (.node ⟨995468169, 999998997, 0, 20000, 154883, -154952107804544⟩
              (.node ⟨995468169, 998423057, 0, 20000, 131736, -131858999223224⟩
                (.node ⟨995468169, 997339598, 0, 20000, 122290, -122443419442280⟩
                  (.node ⟨995468169, 996551628, 0, 20000, 116915, -117088637721505⟩
                    (.leaf ⟨995468169, 2, 70175011⟩
                      [
                        ⟨995665162, 2, 67971813⟩,
                        ⟨995862154, 2, 65727858⟩,
                        ⟨996059147, 2, 63438255⟩
                      ])
                    (.node ⟨996059147, 996551628, 0, 20000, 120421, -120581178504519⟩
                      (.leaf ⟨996059147, 2, 63438255⟩
                        [⟨996256139, 2, 61101799⟩, ⟨996354635, 2, 59915457⟩])
                      (.leaf ⟨996354635, 2, 59915457⟩
                        [⟨996453132, 2, 58716593⟩, ⟨996551628, 2, 57507765⟩])))
                  (.node ⟨996551628, 997339598, 0, 20000, 129680, -129809120263840⟩
                    (.leaf ⟨996551628, 2, 57507765⟩
                      [
                        ⟨996650124, 2, 56279885⟩,
                        ⟨996748620, 2, 55045087⟩,
                        ⟨996847117, 2, 53788636⟩
                      ])
                    (.node ⟨996847117, 997339598, 0, 20000, 131970, -132092307544730⟩
                      (.leaf ⟨996847117, 2, 53788636⟩
                        [⟨996945613, 2, 52521317⟩, ⟨997044109, 2, 51239648⟩])
                      (.leaf ⟨997044109, 2, 51239648⟩
                        [⟨997241102, 2, 48624622⟩, ⟨997339598, 2, 47289344⟩]))))
                (.node ⟨997339598, 998423057, 0, 20000, 148051, -148133475909325⟩
                  (.node ⟨997339598, 997930575, 0, 20000, 142200, -142295522117000⟩
                    (.leaf ⟨997339598, 2, 47289344⟩
                      [
                        ⟨997438094, 2, 45937175⟩,
                        ⟨997536590, 2, 44572098⟩,
                        ⟨997635087, 2, 43178544⟩
                      ])
                    (.node ⟨997635087, 997930575, 0, 20000, 145282, -145370467331278⟩
                      (.leaf ⟨997635087, 2, 43178544⟩
                        [⟨997684335, 2, 42480968⟩, ⟨997733583, 2, 41768664⟩])
                      (.leaf ⟨997733583, 2, 41768664⟩
                        [⟨997832079, 2, 40342723⟩, ⟨997930575, 2, 38885635⟩])))
                  (.node ⟨997930575, 998423057, 0, 20000, 155072, -155140761086608⟩
                    (.leaf ⟨997930575, 2, 38885635⟩
                      [
                        ⟨997979823, 2, 38154130⟩,
                        ⟨998029072, 2, 37408577⟩,
                        ⟨998127568, 2, 35911569⟩
                      ])
                    (.node ⟨998127568, 998423057, 0, 20000, 157804, -157867914693456⟩
                      (.leaf ⟨998127568, 2, 35911569⟩
                        [⟨998226064, 2, 34384889⟩, ⟨998324560, 2, 32829157⟩])
                      (.leaf ⟨998324560, 2, 32829157⟩
                        [⟨998373808, 2, 32047148⟩, ⟨998423057, 2, 31248637⟩])))))
              (.node ⟨998423057, 999998997, 0, 20000, 198285, -198302277467895⟩
                (.node ⟨998423057, 999408019, 0, 20000, 180926, -180958354848188⟩
                  (.node ⟨998423057, 998915538, 0, 20000, 170411, -170455811500139⟩
                    (.leaf ⟨998423057, 2, 31248637⟩
                      [
                        ⟨998521553, 2, 29641464⟩,
                        ⟨998620049, 2, 27997033⟩,
                        ⟨998718545, 2, 26317711⟩
                      ])
                    (.node ⟨998718545, 998915538, 0, 20000, 175716, -175754199634788⟩
                      (.leaf ⟨998718545, 2, 26317711⟩
                        [⟨998767793, 2, 25471812⟩, ⟨998817042, 2, 24605032⟩])
                      (.leaf ⟨998817042, 2, 24605032⟩
                        [⟨998866290, 2, 23738269⟩, ⟨998915538, 2, 22856222⟩])))
                  (.node ⟨998915538, 999408019, 0, 20000, 191441, -191463467069907⟩
                    (.leaf ⟨998915538, 2, 22856222⟩
                      [
                        ⟨999014034, 2, 21068263⟩,
                        ⟨999112530, 2, 19235472⟩,
                        ⟨999211027, 2, 17350885⟩
                      ])
                    (.node ⟨999211027, 999408019, 0, 20000, 199134, -199150712158698⟩
                      (.leaf ⟨999211027, 2, 17350885⟩
                        [⟨999309523, 2, 15416632⟩, ⟨999334147, 2, 14930613⟩])
                      (.leaf ⟨999334147, 2, 14930613⟩
                        [⟨999358771, 2, 14430569⟩, ⟨999408019, 2, 13428103⟩]))))
                (.node ⟨999408019, 999998997, 0, 20000, 227217, -227220505048644⟩
                  (.node ⟨999408019, 999728132, 0, 20000, 215558, -215565600940754⟩
                    (.leaf ⟨999408019, 2, 13428103⟩
                      [
                        ⟨999457267, 2, 12414901⟩,
                        ⟨999506515, 2, 11380047⟩,
                        ⟨999555763, 2, 10335978⟩
                      ])
                    (.node ⟨999555763, 999728132, 0, 20000, 220931, -220936488316060⟩
                      (.leaf ⟨999555763, 2, 10335978⟩
                        [⟨999605012, 2, 9266555⟩, ⟨999654260, 2, 8187300⟩])
                      (.leaf ⟨999654260, 2, 8187300⟩
                        [⟨999703508, 2, 7080972⟩, ⟨999728132, 2, 6527808⟩])))
                  (.node ⟨999728132, 999998997, 0, 20000, 240997, -240997651918244⟩
                    (.node ⟨999728132, 999851252, 0, 20000, 233742, -233743902201976⟩
                      (.leaf ⟨999728132, 2, 6527808⟩
                        [⟨999752756, 2, 5961489⟩, ⟨999802004, 2, 4815598⟩])
                      (.leaf ⟨999802004, 2, 4815598⟩
                        [⟨999826628, 2, 4242652⟩, ⟨999851252, 2, 3649974⟩]))
                    (.node ⟨999851252, 999998997, 0, 20000, 247042, -247042102853208⟩
                      (.leaf ⟨999851252, 2, 3649974⟩
                        [⟨999900500, 2, 2461591⟩, ⟨999925124, 2, 1860037⟩])
                      (.leaf ⟨999925124, 2, 1860037⟩
                        [⟨999949748, 2, 1242966⟩, ⟨999998997, 2, 51⟩]))))))))))

private def sides : List Band := outline.bands

-- Each pose records the rotation direction and inner corner on the integer grid.
private def route0 : RouteChunk :=
  ⟨firstPose,
  [
    ⟨999998823, 1533980, -4519, 2178648, true⟩,
    ⟨999995294, 3067957, -18071, 4356089, true⟩,
    ⟨999989411, 4601926, -40650, 6532290, true⟩,
    ⟨999981175, 6135885, -72253, 8707221, true⟩,
    ⟨999970586, 7669829, -112871, 10880850, true⟩,
    ⟨999957645, 9203755, -162500, 13053146, true⟩,
    ⟨999942350, 10737659, -221134, 15224078, true⟩,
    ⟨999924702, 12271538, -288766, 17393615, true⟩,
    ⟨999904701, 13805389, -365391, 19561724, true⟩,
    ⟨999882347, 15339206, -451002, 21728376, true⟩,
    ⟨999857641, 16872988, -545592, 23893540, true⟩,
    ⟨999830582, 18406730, -649156, 26057183, true⟩,
    ⟨999801170, 19940429, -761686, 28219274, true⟩,
    ⟨999769405, 21474080, -883176, 30379784, true⟩,
    ⟨999735288, 23007681, -1013620, 32538681, true⟩,
    ⟨999698819, 24541229, -1153009, 34695933, false⟩,
    ⟨999659997, 26074718, -1301338, 36851509, false⟩,
    ⟨999618822, 27608146, -1458600, 39005380, false⟩,
    ⟨999575296, 29141509, -1624786, 41157513, false⟩,
    ⟨999529418, 30674803, -1799890, 43307878, false⟩,
    ⟨999481187, 32208025, -1983905, 45456444, false⟩,
    ⟨999430605, 33741172, -2176822, 47603181, false⟩,
    ⟨999377670, 35274239, -2378635, 49748056, false⟩,
    ⟨999322385, 36807223, -2589335, 51891040, false⟩,
    ⟨999264747, 38340120, -2808915, 54032101, false⟩,
    ⟨999204759, 39872928, -3037019, 56171235, false⟩,
    ⟨999142419, 41405641, -3271182, 58308598, false⟩,
    ⟨999077728, 42938257, -3510919, 60444211, false⟩,
    ⟨999010686, 44470772, -3756227, 62578060, false⟩,
    ⟨998941293, 46003182, -4007100, 64710132, false⟩,
    ⟨998869550, 47535484, -4263532, 66840411, false⟩,
    ⟨998795456, 49067674, -4525520, 68968885, false⟩
  ]⟩

private def route1 : RouteChunk :=
  ⟨⟨998795456, 49067674, -4525520, 68968885, false⟩,
  [
    ⟨998719012, 50599749, -4793059, 71095540, false⟩,
    ⟨998640218, 52131705, -5066142, 73220362, false⟩,
    ⟨998559074, 53663538, -5344765, 75343336, false⟩,
    ⟨998475581, 55195244, -5628923, 77464450, false⟩,
    ⟨998389737, 56726821, -5918611, 79583690, false⟩,
    ⟨998301545, 58258265, -6213824, 81701041, false⟩,
    ⟨998211003, 59789571, -6514555, 83816490, false⟩,
    ⟨998118113, 61320736, -6820801, 85930023, false⟩,
    ⟨998022874, 62851758, -7132556, 88041626, false⟩,
    ⟨997925286, 64382631, -7449813, 90151286, false⟩,
    ⟨997825350, 65913353, -7772569, 92258990, false⟩,
    ⟨997723067, 67443920, -8100818, 94364722, false⟩,
    ⟨997618435, 68974328, -8434554, 96468470, false⟩,
    ⟨997511456, 70504573, -8773772, 98570220, false⟩,
    ⟨997402130, 72034653, -9118466, 100669959, false⟩,
    ⟨997290457, 73564564, -9468631, 102767672, false⟩,
    ⟨997176437, 75094301, -9824261, 104863346, false⟩,
    ⟨997060070, 76623861, -10185351, 106956967, false⟩,
    ⟨996941358, 78153242, -10551895, 109048522, false⟩,
    ⟨996820299, 79682438, -10923888, 111137997, false⟩,
    ⟨996696895, 81211447, -11301324, 113225379, false⟩,
    ⟨996571146, 82740265, -11684196, 115310653, false⟩,
    ⟨996443051, 84268888, -12072500, 117393807, false⟩,
    ⟨996312612, 85797312, -12466230, 119474827, false⟩,
    ⟨996179829, 87325535, -12865379, 121553700, false⟩,
    ⟨996044701, 88853553, -13269942, 123630411, false⟩,
    ⟨995907229, 90381361, -13679914, 125704947, false⟩,
    ⟨995767414, 91908956, -14095288, 127777295, false⟩,
    ⟨995625256, 93436336, -14516058, 129847441, false⟩,
    ⟨995480755, 94963495, -14942218, 131915372, false⟩,
    ⟨995333912, 96490431, -15373763, 133981075, false⟩,
    ⟨995184727, 98017140, -15810686, 136044535, false⟩
  ]⟩

private def route2 : RouteChunk :=
  ⟨⟨995184727, 98017140, -15810686, 136044535, false⟩,
  [
    ⟨995033199, 99543619, -16252982, 138105740, false⟩,
    ⟨994879331, 101069863, -16700644, 140164676, false⟩,
    ⟨994723121, 102595869, -17153666, 142221329, false⟩,
    ⟨994564571, 104121634, -17612042, 144275687, false⟩,
    ⟨994403680, 105647154, -18075766, 146327736, false⟩,
    ⟨994240449, 107172425, -18544831, 148377462, false⟩,
    ⟨994074879, 108697444, -19019232, 150424853, false⟩,
    ⟨993906970, 110222207, -19498962, 152469894, false⟩,
    ⟨993736722, 111746711, -19984015, 154512573, false⟩,
    ⟨993564136, 113270952, -20474384, 156552876, false⟩,
    ⟨993389211, 114794927, -20970063, 158590790, false⟩,
    ⟨993211949, 116318631, -21471047, 160626301, false⟩,
    ⟨993032350, 117842062, -21977327, 162659397, false⟩,
    ⟨992850414, 119365215, -22488899, 164690064, false⟩,
    ⟨992666142, 120888087, -23005754, 166718289, false⟩,
    ⟨992479535, 122410675, -23527888, 168744059, false⟩,
    ⟨992290591, 123932975, -24055293, 170767360, false⟩,
    ⟨992099313, 125454983, -24587963, 172788179, false⟩,
    ⟨991905700, 126976696, -25125891, 174806503, false⟩,
    ⟨991709754, 128498111, -25669071, 176822320, false⟩,
    ⟨991511473, 130019223, -26217495, 178835615, false⟩,
    ⟨991310860, 131540029, -26771158, 180846376, false⟩,
    ⟨991107914, 133060525, -27330052, 182854589, false⟩,
    ⟨990902635, 134580709, -27894170, 184860241, false⟩,
    ⟨990695025, 136100575, -28463507, 186863320, false⟩,
    ⟨990485084, 137620122, -29038054, 188863813, false⟩,
    ⟨990272812, 139139344, -29617806, 190861705, false⟩,
    ⟨990058210, 140658239, -30202755, 192856985, false⟩,
    ⟨989841278, 142176804, -30792895, 194849639, false⟩,
    ⟨989622017, 143695033, -31388218, 196839654, false⟩,
    ⟨989400428, 145212925, -31988718, 198827017, false⟩,
    ⟨989176510, 146730474, -32594387, 200811715, false⟩
  ]⟩

private def route3 : RouteChunk :=
  ⟨⟨989176510, 146730474, -32594387, 200811715, false⟩,
  [
    ⟨988950265, 148247679, -33205218, 202793735, false⟩,
    ⟨988721692, 149764535, -33821205, 204773065, false⟩,
    ⟨988490793, 151281038, -34442341, 206749691, false⟩,
    ⟨988257568, 152797185, -35068617, 208723600, false⟩,
    ⟨988022017, 154312973, -35700027, 210694780, false⟩,
    ⟨987784142, 155828398, -36336565, 212663217, false⟩,
    ⟨987543942, 157343456, -36978222, 214628899, false⟩,
    ⟨987301418, 158858143, -37624991, 216591813, false⟩,
    ⟨987056571, 160372457, -38276865, 218551946, false⟩,
    ⟨986809402, 161886394, -38933838, 220509285, false⟩,
    ⟨986559910, 163399949, -39595900, 222463818, false⟩,
    ⟨986308097, 164913120, -40263046, 224415531, false⟩,
    ⟨986053963, 166425904, -40935268, 226364412, false⟩,
    ⟨985797509, 167938295, -41612558, 228310449, false⟩,
    ⟨985538735, 169450291, -42294908, 230253627, false⟩,
    ⟨985277642, 170961889, -42982312, 232193936, false⟩,
    ⟨985014231, 172473084, -43674762, 234131361, false⟩,
    ⟨984748502, 173983873, -44372250, 236065890, false⟩,
    ⟨984480455, 175494253, -45074769, 237997511, false⟩,
    ⟨984210092, 177004220, -45782311, 239926211, false⟩,
    ⟨983937413, 178513771, -46494868, 241851977, false⟩,
    ⟨983662419, 180022901, -47212433, 243774797, false⟩,
    ⟨983385110, 181531608, -47934998, 245694658, false⟩,
    ⟨983105487, 183039888, -48662556, 247611548, false⟩,
    ⟨982823551, 184547737, -49395098, 249525453, false⟩,
    ⟨982539302, 186055152, -50132617, 251436362, false⟩,
    ⟨982252741, 187562129, -50875105, 253344262, false⟩,
    ⟨981963869, 189068664, -51622555, 255249139, false⟩,
    ⟨981672686, 190574755, -52374957, 257150983, false⟩,
    ⟨981379193, 192080397, -53132305, 259049780, false⟩,
    ⟨981083391, 193585587, -53894591, 260945518, false⟩,
    ⟨980785280, 195090322, -54661806, 262838184, false⟩
  ]⟩

private def route4 : RouteChunk :=
  ⟨⟨980785280, 195090322, -54661806, 262838184, false⟩,
  [
    ⟨980484862, 196594598, -55433943, 264727767, false⟩,
    ⟨980182136, 198098411, -56210993, 266614253, false⟩,
    ⟨979877104, 199601758, -56992949, 268497630, false⟩,
    ⟨979569766, 201104635, -57779802, 270377886, false⟩,
    ⟨979260123, 202607039, -58571544, 272255008, false⟩,
    ⟨978948175, 204108966, -59368168, 274128984, false⟩,
    ⟨978633924, 205610413, -60169664, 275999803, false⟩,
    ⟨978317371, 207111376, -60976026, 277867450, false⟩,
    ⟨977998515, 208611852, -61787244, 279731915, false⟩,
    ⟨977677358, 210111837, -62603310, 281593185, false⟩,
    ⟨977353900, 211611327, -63424216, 283451248, false⟩,
    ⟨977028143, 213110320, -64249954, 285306091, false⟩,
    ⟨976700086, 214608811, -65080516, 287157702, false⟩,
    ⟨976369731, 216106797, -65915893, 289006070, false⟩,
    ⟨976037079, 217604275, -66756076, 290851181, false⟩,
    ⟨975702130, 219101240, -67601057, 292693024, false⟩,
    ⟨975364885, 220597690, -68450829, 294531587, false⟩,
    ⟨975025345, 222093621, -69305381, 296366857, false⟩,
    ⟨974683511, 223589029, -70164707, 298198823, false⟩,
    ⟨974339383, 225083911, -71028797, 300027472, false⟩,
    ⟨973992962, 226578264, -71897642, 301852792, false⟩,
    ⟨973644250, 228072083, -72771234, 303674771, false⟩,
    ⟨973293246, 229565366, -73649565, 305493398, false⟩,
    ⟨972939952, 231058108, -74532626, 307308660, false⟩,
    ⟨972584369, 232550307, -75420408, 309120545, false⟩,
    ⟨972226497, 234041959, -76312903, 310929041, false⟩,
    ⟨971866337, 235533059, -77210101, 312734137, false⟩,
    ⟨971503891, 237023606, -78111994, 314535820, false⟩,
    ⟨971139158, 238513595, -79018573, 316334078, false⟩,
    ⟨970772141, 240003022, -79929830, 318128900, false⟩,
    ⟨970402839, 241491885, -80845755, 319920274, false⟩,
    ⟨970031253, 242980180, -81766339, 321708188, false⟩
  ]⟩

private def route5 : RouteChunk :=
  ⟨⟨970031253, 242980180, -81766339, 321708188, false⟩,
  [
    ⟨969657385, 244467903, -82691575, 323492629, false⟩,
    ⟨969281235, 245955050, -83621452, 325273587, false⟩,
    ⟨968902805, 247441619, -84555962, 327051050, false⟩,
    ⟨968522094, 248927606, -85495096, 328825005, false⟩,
    ⟨968139105, 250413007, -86438844, 330595441, false⟩,
    ⟨967753837, 251897818, -87387198, 332362346, false⟩,
    ⟨967366292, 253382037, -88340149, 334125709, false⟩,
    ⟨966976471, 254865660, -89297688, 335885518, false⟩,
    ⟨966584374, 256348682, -90259805, 337641761, false⟩,
    ⟨966190003, 257831102, -91226491, 339394426, false⟩,
    ⟨965793359, 259312915, -92197738, 341143503, false⟩,
    ⟨965394442, 260794118, -93173535, 342888978, false⟩,
    ⟨964993253, 262274707, -94153874, 344630841, false⟩,
    ⟨964589793, 263754679, -95138746, 346369081, false⟩,
    ⟨964184064, 265234030, -96128141, 348103685, false⟩,
    ⟨963776066, 266712757, -97122049, 349834642, false⟩,
    ⟨963365800, 268190857, -98120462, 351561941, false⟩,
    ⟨962953267, 269668326, -99123370, 353285570, false⟩,
    ⟨962538468, 271145160, -100130763, 355005517, false⟩,
    ⟨962121404, 272621355, -101142633, 356721772, false⟩,
    ⟨961702077, 274096910, -102158970, 358434323, false⟩,
    ⟨961280486, 275571819, -103179764, 360143157, false⟩,
    ⟨960856633, 277046080, -104205006, 361848265, false⟩,
    ⟨960430519, 278519689, -105234686, 363549635, false⟩,
    ⟨960002146, 279992643, -106268794, 365247255, false⟩,
    ⟨959571513, 281464938, -107307322, 366941114, false⟩,
    ⟨959138622, 282936570, -108350259, 368631201, false⟩,
    ⟨958703475, 284407537, -109397596, 370317504, false⟩,
    ⟨958266071, 285877835, -110449324, 372000012, false⟩,
    ⟨957826413, 287347460, -111505431, 373678715, false⟩,
    ⟨957384501, 288816408, -112565910, 375353600, false⟩,
    ⟨956940336, 290284677, -113630749, 377024657, false⟩
  ]⟩

private def route6 : RouteChunk :=
  ⟨⟨956940336, 290284677, -113630749, 377024657, false⟩,
  [
    ⟨956493919, 291752263, -114699940, 378691874, false⟩,
    ⟨956045251, 293219163, -115773472, 380355241, false⟩,
    ⟨955594334, 294685372, -116851336, 382014746, false⟩,
    ⟨955141168, 296150888, -117933521, 383670378, false⟩,
    ⟨954685755, 297615707, -119020018, 385322126, false⟩,
    ⟨954228095, 299079826, -120110817, 386969979, false⟩,
    ⟨953768190, 300543241, -121205908, 388613926, false⟩,
    ⟨953306040, 302005949, -122305281, 390253956, false⟩,
    ⟨952841648, 303467947, -123408926, 391890058, false⟩,
    ⟨952375013, 304929230, -124516833, 393522220, false⟩,
    ⟨951906137, 306389795, -125628992, 395150433, false⟩,
    ⟨951435021, 307849640, -126745393, 396774686, false⟩,
    ⟨950961666, 309308760, -127866026, 398394966, false⟩,
    ⟨950486074, 310767153, -128990880, 400011264, false⟩,
    ⟨950008245, 312224814, -130119946, 401623568, false⟩,
    ⟨949528181, 313681740, -131253213, 403231868, false⟩,
    ⟨949045882, 315137929, -132390672, 404836153, false⟩,
    ⟨948561350, 316593376, -133532311, 406436412, false⟩,
    ⟨948074586, 318048077, -134678121, 408032634, false⟩,
    ⟨947585591, 319502031, -135828091, 409624810, false⟩,
    ⟨947094366, 320955232, -136982212, 411212927, false⟩,
    ⟨946600913, 322407679, -138140472, 412796975, false⟩,
    ⟨946105232, 323859367, -139302862, 414376944, false⟩,
    ⟨945607325, 325310292, -140469370, 415952822, false⟩,
    ⟨945107193, 326760452, -141639987, 417524600, false⟩,
    ⟨944604837, 328209844, -142814703, 419092267, false⟩,
    ⟨944100258, 329658463, -143993506, 420655812, false⟩,
    ⟨943593458, 331106306, -145176386, 422215224, false⟩,
    ⟨943084437, 332553370, -146363334, 423770494, false⟩,
    ⟨942573198, 333999651, -147554337, 425321610, false⟩,
    ⟨942059740, 335445147, -148749386, 426868562, false⟩,
    ⟨941544065, 336889853, -149948470, 428411340, false⟩
  ]⟩

private def route7 : RouteChunk :=
  ⟨⟨941544065, 336889853, -149948470, 428411340, false⟩,
  [
    ⟨941026175, 338333767, -151151579, 429949933, false⟩,
    ⟨940506071, 339776884, -152358701, 431484331, false⟩,
    ⟨939983753, 341219202, -153569827, 433014523, false⟩,
    ⟨939459224, 342660717, -154784945, 434540499, false⟩,
    ⟨938932484, 344101426, -156004045, 436062249, false⟩,
    ⟨938403534, 345541325, -157227115, 437579762, false⟩,
    ⟨937872376, 346980411, -158454147, 439093028, false⟩,
    ⟨937339012, 348418680, -159685127, 440602037, false⟩,
    ⟨936803442, 349856130, -160920047, 442106779, false⟩,
    ⟨936265667, 351292756, -162158894, 443607243, false⟩,
    ⟨935725689, 352728556, -163401658, 445103419, false⟩,
    ⟨935183510, 354163525, -164648329, 446595298, false⟩,
    ⟨934639130, 355597662, -165898894, 448082868, false⟩,
    ⟨934092550, 357030961, -167153344, 449566120, false⟩,
    ⟨933543773, 358463421, -168411668, 451045043, false⟩,
    ⟨932992799, 359895037, -169673853, 452519628, false⟩,
    ⟨932439629, 361325806, -170939890, 453989865, false⟩,
    ⟨931884266, 362755724, -172209767, 455455743, false⟩,
    ⟨931326709, 364184790, -173483474, 456917253, false⟩,
    ⟨930766961, 365612998, -174760999, 458374384, false⟩,
    ⟨930205023, 367040346, -176042331, 459827126, false⟩,
    ⟨929640896, 368466830, -177327458, 461275471, false⟩,
    ⟨929074581, 369892447, -178616371, 462719407, false⟩,
    ⟨928506080, 371317194, -179909057, 464158925, false⟩,
    ⟨927935395, 372741067, -181205506, 465594015, false⟩,
    ⟨927362526, 374164063, -182505706, 467024667, false⟩,
    ⟨926787474, 375586178, -183809646, 468450872, false⟩,
    ⟨926210242, 377007410, -185117315, 469872619, false⟩,
    ⟨925630831, 378427755, -186428701, 471289899, false⟩,
    ⟨925049241, 379847209, -187743793, 472702702, false⟩,
    ⟨924465474, 381265769, -189062580, 474111019, false⟩,
    ⟨923879533, 382683432, -190385051, 475514840, false⟩
  ]⟩

private def route8 : RouteChunk :=
  ⟨⟨923879533, 382683432, -190385051, 475514840, false⟩,
  [
    ⟨923291417, 384100195, -191711193, 476914154, false⟩,
    ⟨922701128, 385516054, -193040996, 478308954, false⟩,
    ⟨922108669, 386931006, -194374449, 479699228, false⟩,
    ⟨921514039, 388345047, -195711539, 481084967, false⟩,
    ⟨920917242, 389758174, -197052255, 482466163, false⟩,
    ⟨920318277, 391170384, -198396586, 483842804, false⟩,
    ⟨919717146, 392581674, -199744520, 485214883, false⟩,
    ⟨919113852, 393992040, -201096046, 486582388, false⟩,
    ⟨918508394, 395401479, -202451152, 487945312, false⟩,
    ⟨917900776, 396809987, -203809826, 489303644, false⟩,
    ⟨917290997, 398217562, -205172058, 490657375, false⟩,
    ⟨916679060, 399624200, -206537834, 492006496, false⟩,
    ⟨916064966, 401029897, -207907144, 493350997, false⟩,
    ⟨915448716, 402434651, -209279976, 494690870, false⟩,
    ⟨914830312, 403838458, -210656318, 496026104, false⟩,
    ⟨914209756, 405241314, -212036159, 497356690, false⟩,
    ⟨913587048, 406643217, -213419486, 498682620, false⟩,
    ⟨912962190, 408044163, -214806289, 500003884, false⟩,
    ⟨912335185, 409444149, -216196554, 501320473, false⟩,
    ⟨911706032, 410843171, -217590270, 502632377, false⟩,
    ⟨911074734, 412241227, -218987426, 503939588, false⟩,
    ⟨910441292, 413638312, -220388010, 505242097, false⟩,
    ⟨909805708, 415034424, -221792009, 506539894, false⟩,
    ⟨909167983, 416429560, -223199412, 507832970, false⟩,
    ⟨908528119, 417823716, -224610207, 509121317, false⟩,
    ⟨907886116, 419216888, -226024382, 510404925, false⟩,
    ⟨907241978, 420609074, -227441925, 511683786, false⟩,
    ⟨906595705, 422000271, -228862823, 512957890, false⟩,
    ⟨905947298, 423390474, -230287065, 514227228, false⟩,
    ⟨905296759, 424779681, -231714640, 515491792, false⟩,
    ⟨904644091, 426167889, -233145534, 516751573, false⟩,
    ⟨903989293, 427555093, -234579735, 518006562, false⟩
  ]⟩

private def route9 : RouteChunk :=
  ⟨⟨903989293, 427555093, -234579735, 518006562, false⟩,
  [
    ⟨903332368, 428941292, -236017232, 519256750, false⟩,
    ⟨902673318, 430326481, -237458013, 520502128, false⟩,
    ⟨902012144, 431710658, -238902065, 521742688, false⟩,
    ⟨901348847, 433093819, -240349376, 522978420, false⟩,
    ⟨900683429, 434475961, -241799934, 524209317, false⟩,
    ⟨900015892, 435857080, -243253726, 525435370, false⟩,
    ⟨899346237, 437237174, -244710741, 526656569, false⟩,
    ⟨898674466, 438616239, -246170966, 527872906, false⟩,
    ⟨898000580, 439994271, -247634389, 529084373, false⟩,
    ⟨897324581, 441371269, -249100998, 530290961, false⟩,
    ⟨896646470, 442747228, -250570780, 531492662, false⟩,
    ⟨895966250, 444122145, -252043722, 532689467, false⟩,
    ⟨895283921, 445496017, -253519814, 533881367, false⟩,
    ⟨894599486, 446868840, -254999041, 535068355, false⟩,
    ⟨893912945, 448240612, -256481392, 536250421, false⟩,
    ⟨893224301, 449611330, -257966855, 537427557, false⟩,
    ⟨892533555, 450980989, -259455416, 538599755, false⟩,
    ⟨891840709, 452349587, -260947064, 539767007, false⟩,
    ⟨891145765, 453717121, -262441786, 540929304, false⟩,
    ⟨890448723, 455083587, -263939569, 542086638, false⟩,
    ⟨889749586, 456448982, -265440401, 543239001, false⟩,
    ⟨889048356, 457813304, -266944269, 544386384, false⟩,
    ⟨888345033, 459176548, -268451161, 545528780, false⟩,
    ⟨887639620, 460538711, -269961064, 546666179, false⟩,
    ⟨886932119, 461899791, -271473965, 547798575, false⟩,
    ⟨886222530, 463259784, -272989853, 548925958, false⟩,
    ⟨885510856, 464618686, -274508713, 550048322, false⟩,
    ⟨884797098, 465976496, -276030534, 551165657, false⟩,
    ⟨884081259, 467333209, -277555303, 552277955, false⟩,
    ⟨883363339, 468688822, -279083007, 553385209, false⟩,
    ⟨882643340, 470043332, -280613634, 554487411, false⟩,
    ⟨881921264, 471396737, -282147170, 555584553, false⟩
  ]⟩

private def route10 : RouteChunk :=
  ⟨⟨881921264, 471396737, -282147170, 555584553, false⟩,
  [
    ⟨881197113, 472749032, -283683603, 556676627, false⟩,
    ⟨880470889, 474100215, -285222920, 557763624, false⟩,
    ⟨879742593, 475450282, -286765108, 558845538, false⟩,
    ⟨879012226, 476799230, -288310154, 559922359, false⟩,
    ⟨878279792, 478147056, -289858047, 560994082, false⟩,
    ⟨877545290, 479493758, -291408771, 562060696, false⟩,
    ⟨876808724, 480839331, -292962316, 563122196, false⟩,
    ⟨876070094, 482183772, -294518667, 564178573, false⟩,
    ⟨875329403, 483527079, -296077812, 565229820, false⟩,
    ⟨874586652, 484869248, -297639739, 566275928, false⟩,
    ⟨873841843, 486210276, -299204433, 567316891, false⟩,
    ⟨873094978, 487550160, -300771882, 568352700, false⟩,
    ⟨872346059, 488888897, -302342073, 569383348, false⟩,
    ⟨871595087, 490226483, -303914993, 570408828, false⟩,
    ⟨870842063, 491562916, -305490629, 571429132, false⟩,
    ⟨870086991, 492898192, -307068968, 572444252, false⟩,
    ⟨869329871, 494232309, -308649997, 573454182, false⟩,
    ⟨868570706, 495565262, -310233702, 574458913, false⟩,
    ⟨867809497, 496897049, -311820071, 575458438, false⟩,
    ⟨867046246, 498227667, -313409090, 576452751, false⟩,
    ⟨866280954, 499557113, -315000746, 577441842, false⟩,
    ⟨865513624, 500885383, -316595026, 578425706, false⟩,
    ⟨864744258, 502212474, -318191917, 579404335, false⟩,
    ⟨863972856, 503538384, -319791406, 580377722, false⟩,
    ⟨863199422, 504863109, -321393479, 581345859, false⟩,
    ⟨862423956, 506186645, -322998123, 582308739, false⟩,
    ⟨861646461, 507508991, -324605325, 583266356, false⟩,
    ⟨860866939, 508830143, -326215071, 584218702, false⟩,
    ⟨860085390, 510150097, -327827349, 585165769, false⟩,
    ⟨859301818, 511468850, -329442144, 586107551, false⟩,
    ⟨858516224, 512786401, -331059444, 587044042, false⟩,
    ⟨857728610, 514102744, -332679235, 587975233, false⟩
  ]⟩

private def route11 : RouteChunk :=
  ⟨⟨857728610, 514102744, -332679235, 587975233, false⟩,
  [
    ⟨856938977, 515417878, -334301504, 588901117, false⟩,
    ⟨856147328, 516731799, -335926238, 589821689, false⟩,
    ⟨855353665, 518044504, -337553422, 590736941, false⟩,
    ⟨854557988, 519355990, -339183044, 591646865, false⟩,
    ⟨853760301, 520666254, -340815090, 592551456, false⟩,
    ⟨852960605, 521975293, -342449547, 593450706, false⟩,
    ⟨852158902, 523283103, -344086400, 594344609, false⟩,
    ⟨851355193, 524589683, -345725638, 595233158, false⟩,
    ⟨850549481, 525895027, -347367245, 596116345, false⟩,
    ⟨849741768, 527199135, -349011209, 596994165, false⟩,
    ⟨848932055, 528502002, -350657516, 597866611, false⟩,
    ⟨848120345, 529803625, -352306152, 598733675, false⟩,
    ⟨847306639, 531104001, -353957104, 599595353, false⟩,
    ⟨846490939, 532403128, -355610359, 600451635, false⟩,
    ⟨845673247, 533701002, -357265901, 601302518, false⟩,
    ⟨844853565, 534997620, -358923719, 602147993, false⟩,
    ⟨844031895, 536292979, -360583798, 602988054, false⟩,
    ⟨843208240, 537587076, -362246125, 603822695, false⟩,
    ⟨842382600, 538879909, -363910685, 604651909, false⟩,
    ⟨841554977, 540171473, -365577466, 605475690, false⟩,
    ⟨840725375, 541461766, -367246453, 606294032, false⟩,
    ⟨839893794, 542750785, -368917633, 607106928, false⟩,
    ⟨839060237, 544038527, -370590992, 607914372, false⟩,
    ⟨838224706, 545324988, -372266516, 608716358, false⟩,
    ⟨837387202, 546610167, -373944191, 609512879, false⟩,
    ⟨836547727, 547894059, -375624003, 610303929, false⟩,
    ⟨835706284, 549176662, -377305940, 611089502, false⟩,
    ⟨834862875, 550457973, -378989986, 611869592, false⟩,
    ⟨834017501, 551737988, -380676129, 612644193, false⟩,
    ⟨833170165, 553016706, -382364353, 613413299, false⟩,
    ⟨832320868, 554294121, -384054646, 614176903, false⟩,
    ⟨831469612, 555570233, -385746993, 614934999, false⟩
  ]⟩

private def route12 : RouteChunk :=
  ⟨⟨831469612, 555570233, -385746993, 614934999, false⟩,
  [
    ⟨830616400, 556845037, -387441380, 615687582, false⟩,
    ⟨829761234, 558118531, -389137794, 616434646, false⟩,
    ⟨828904115, 559390712, -390836221, 617176184, false⟩,
    ⟨828045045, 560661576, -392536646, 617912191, false⟩,
    ⟨827184027, 561931121, -394239055, 618642661, false⟩,
    ⟨826321063, 563199344, -395943435, 619367588, false⟩,
    ⟨825456154, 564466242, -397649772, 620086966, false⟩,
    ⟨824589303, 565731811, -399358051, 620800790, false⟩,
    ⟨823720511, 566996049, -401068258, 621509053, false⟩,
    ⟨822849781, 568258953, -402780380, 622211750, false⟩,
    ⟨821977115, 569520519, -404494402, 622908875, false⟩,
    ⟨821102515, 570780746, -406210310, 623600423, false⟩,
    ⟨820225983, 572039629, -407928091, 624286388, false⟩,
    ⟨819347520, 573297167, -409647729, 624966765, false⟩,
    ⟨818467130, 574553355, -411369211, 625641547, false⟩,
    ⟨817584813, 575808191, -413092523, 626310730, false⟩,
    ⟨816700573, 577061673, -414817651, 626974307, false⟩,
    ⟨815814411, 578313796, -416544579, 627632274, false⟩,
    ⟨814926329, 579564559, -418273295, 628284625, false⟩,
    ⟨814036330, 580813958, -420003783, 628931354, false⟩,
    ⟨813144415, 582061990, -421736031, 629572457, false⟩,
    ⟨812250587, 583308653, -423470022, 630207927, false⟩,
    ⟨811354847, 584553943, -425205744, 630837760, false⟩,
    ⟨810457198, 585797857, -426943182, 631461951, false⟩,
    ⟨809557642, 587040394, -428682321, 632080493, false⟩,
    ⟨808656182, 588281548, -430423148, 632693382, false⟩,
    ⟨807752818, 589521319, -432165647, 633300613, false⟩,
    ⟨806847554, 590759702, -433909805, 633902180, false⟩,
    ⟨805940391, 591996695, -435655608, 634498079, false⟩,
    ⟨805031331, 593232295, -437403040, 635088304, false⟩,
    ⟨804120377, 594466499, -439152088, 635672851, false⟩,
    ⟨803207531, 595699304, -440902738, 636251713, false⟩
  ]⟩

private def route13 : RouteChunk :=
  ⟨⟨803207531, 595699304, -440902738, 636251713, false⟩,
  [
    ⟨802292796, 596930708, -442654974, 636824887, false⟩,
    ⟨801376172, 598160707, -444408782, 637392368, false⟩,
    ⟨800457662, 599389298, -446164148, 637954150, false⟩,
    ⟨799537269, 600616479, -447921058, 638510228, false⟩,
    ⟨798614995, 601842247, -449679497, 639060598, false⟩,
    ⟨797690841, 603066599, -451439450, 639605255, false⟩,
    ⟨796764810, 604289531, -453200904, 640144194, false⟩,
    ⟨795836905, 605511041, -454963843, 640677411, false⟩,
    ⟨794907126, 606731127, -456728253, 641204900, false⟩,
    ⟨793975478, 607949785, -458494120, 641726657, false⟩,
    ⟨793041960, 609167012, -460261429, 642242678, false⟩,
    ⟨792106577, 610382806, -462030165, 642752957, false⟩,
    ⟨791169330, 611597164, -463800315, 643257490, false⟩,
    ⟨790230221, 612810082, -465571862, 643756273, false⟩,
    ⟨789289253, 614021559, -467344794, 644249301, false⟩,
    ⟨788346428, 615231591, -469119094, 644736569, false⟩,
    ⟨787401747, 616440175, -470894750, 645218073, false⟩,
    ⟨786455214, 617647308, -472671745, 645693810, false⟩,
    ⟨785506830, 618852988, -474450065, 646163773, false⟩,
    ⟨784556597, 620057212, -476229696, 646627959, false⟩,
    ⟨783604519, 621259977, -478010624, 647086364, false⟩,
    ⟨782650596, 622461279, -479792832, 647538984, false⟩,
    ⟨781694832, 623661118, -481576307, 647985813, false⟩,
    ⟨780737229, 624859488, -483361034, 648426848, false⟩,
    ⟨779777788, 626056388, -485146999, 648862085, false⟩,
    ⟨778816512, 627251815, -486934185, 649291519, false⟩,
    ⟨777853404, 628445767, -488722580, 649715147, false⟩,
    ⟨776888466, 629638239, -490512168, 650132964, false⟩,
    ⟨775921699, 630829230, -492302861, 650544877, false⟩,
    ⟨774953107, 632018736, -494094526, 650950735, false⟩,
    ⟨773982691, 633206755, -495887144, 651350532, false⟩,
    ⟨773010453, 634393284, -497680703, 651744268, false⟩
  ]⟩

private def route14 : RouteChunk :=
  ⟨⟨773010453, 634393284, -497680703, 651744268, false⟩,
  [
    ⟨772036397, 635578320, -499475186, 652131941, false⟩,
    ⟨771060524, 636761861, -501270581, 652513547, false⟩,
    ⟨770082837, 637943904, -503066873, 652889086, false⟩,
    ⟨769103338, 639124445, -504864047, 653258556, false⟩,
    ⟨768122029, 640303482, -506662089, 653621954, false⟩,
    ⟨767138912, 641481013, -508460985, 653979280, false⟩,
    ⟨766153990, 642657034, -510260720, 654330531, false⟩,
    ⟨765167266, 643831543, -512061280, 654675705, false⟩,
    ⟨764178741, 645004537, -513862649, 655014801, false⟩,
    ⟨763188417, 646176013, -515664815, 655347817, false⟩,
    ⟨762196298, 647345969, -517467763, 655674752, false⟩,
    ⟨761202385, 648514401, -519271477, 655995604, false⟩,
    ⟨760206682, 649681307, -521075944, 656310371, false⟩,
    ⟨759209189, 650846685, -522881150, 656619052, false⟩,
    ⟨758209910, 652010531, -524687079, 656921645, false⟩,
    ⟨757208847, 653172843, -526493717, 657218150, false⟩,
    ⟨756206001, 654333618, -528301051, 657508563, false⟩,
    ⟨755201377, 655492853, -530109065, 657792884, false⟩,
    ⟨754194975, 656650546, -531917745, 658071112, false⟩,
    ⟨753186799, 657806693, -533727077, 658343245, false⟩,
    ⟨752176850, 658961293, -535537046, 658609282, false⟩,
    ⟨751165132, 660114342, -537347638, 658869221, false⟩,
    ⟨750151646, 661265838, -539158838, 659123062, false⟩,
    ⟨749136395, 662415778, -540970632, 659370803, false⟩,
    ⟨748119380, 663564159, -542783006, 659612442, false⟩,
    ⟨747100606, 664710978, -544595944, 659847979, false⟩,
    ⟨746080074, 665856234, -546409433, 660077412, false⟩,
    ⟨745057785, 666999922, -548223458, 660300741, false⟩,
    ⟨744033744, 668142041, -550038004, 660517964, false⟩,
    ⟨743007952, 669282588, -551853058, 660729080, false⟩,
    ⟨741980412, 670421560, -553668604, 660934088, false⟩,
    ⟨740951125, 671558955, -555484629, 661132988, false⟩
  ]⟩

private def route15 : RouteChunk :=
  ⟨⟨740951125, 671558955, -555484629, 661132988, false⟩,
  [
    ⟨739920095, 672694769, -557301117, 661325777, false⟩,
    ⟨738887324, 673829000, -559118054, 661512456, false⟩,
    ⟨737852815, 674961646, -560935426, 661693023, false⟩,
    ⟨736816569, 676092704, -562753219, 661867477, false⟩,
    ⟨735778589, 677222170, -564571417, 662035818, false⟩,
    ⟨734738878, 678350043, -566390007, 662198044, false⟩,
    ⟨733697438, 679476320, -568208973, 662354155, false⟩,
    ⟨732654272, 680600998, -570028302, 662504151, false⟩,
    ⟨731609381, 681724074, -571847978, 662648030, false⟩,
    ⟨730562769, 682845546, -573667988, 662785791, false⟩,
    ⟨729514438, 683965412, -575488317, 662917435, false⟩,
    ⟨728464390, 685083668, -577308951, 663042959, false⟩,
    ⟨727412629, 686200312, -579129874, 663162365, false⟩,
    ⟨726359155, 687315341, -580951073, 663275651, false⟩,
    ⟨725303972, 688428753, -582772533, 663382816, false⟩,
    ⟨724247083, 689540545, -584594239, 663483861, false⟩,
    ⟨723188489, 690650714, -586416177, 663578784, false⟩,
    ⟨722128194, 691759258, -588238333, 663667585, false⟩,
    ⟨721066199, 692866175, -590060692, 663750264, false⟩,
    ⟨720002508, 693971461, -591883239, 663826820, false⟩,
    ⟨718937122, 695075114, -593705960, 663897253, false⟩,
    ⟨717870045, 696177131, -595528840, 663961562, false⟩,
    ⟨716801279, 697277511, -597351866, 664019748, false⟩,
    ⟨715730825, 698376249, -599175022, 664071810, false⟩,
    ⟨714658688, 699473345, -600998294, 664117747, false⟩,
    ⟨713584869, 700568794, -602821668, 664157560, false⟩,
    ⟨712509371, 701662595, -604645129, 664191248, false⟩,
    ⟨711432196, 702754744, -606468662, 664218812, false⟩,
    ⟨710353347, 703845241, -608292253, 664240250, false⟩,
    ⟨709272826, 704934080, -610115888, 664255563, false⟩,
    ⟨708190637, 706021261, -611939551, 664264751, false⟩,
    ⟨707106781, 707106781, -613763229, 664267814, false⟩
  ]⟩

private def route16 : RouteChunk :=
  ⟨⟨707106781, 707106781, -613763229, 664267814, false⟩,
  [
    ⟨706021261, 708190637, -615586908, 664264751, false⟩,
    ⟨704934080, 709272826, -617410571, 664255563, false⟩,
    ⟨703845241, 710353347, -619234206, 664240250, false⟩,
    ⟨702754744, 711432196, -621057797, 664218812, false⟩,
    ⟨701662595, 712509371, -622881330, 664191248, false⟩,
    ⟨700568794, 713584869, -624704791, 664157560, false⟩,
    ⟨699473345, 714658688, -626528164, 664117747, false⟩,
    ⟨698376249, 715730825, -628351437, 664071810, false⟩,
    ⟨697277511, 716801279, -630174593, 664019748, false⟩,
    ⟨696177131, 717870045, -631997618, 663961562, false⟩,
    ⟨695075114, 718937122, -633820499, 663897253, false⟩,
    ⟨693971461, 720002508, -635643220, 663826820, false⟩,
    ⟨692866175, 721066199, -637465767, 663750264, false⟩,
    ⟨691759258, 722128194, -639288126, 663667585, false⟩,
    ⟨690650714, 723188489, -641110282, 663578784, false⟩,
    ⟨689540545, 724247083, -642932220, 663483861, false⟩,
    ⟨688428753, 725303972, -644753926, 663382816, false⟩,
    ⟨687315341, 726359155, -646575386, 663275651, false⟩,
    ⟨686200312, 727412629, -648396585, 663162365, false⟩,
    ⟨685083668, 728464390, -650217508, 663042959, false⟩,
    ⟨683965412, 729514438, -652038141, 662917435, false⟩,
    ⟨682845546, 730562769, -653858470, 662785791, false⟩,
    ⟨681724074, 731609381, -655678480, 662648030, false⟩,
    ⟨680600998, 732654272, -657498157, 662504151, false⟩,
    ⟨679476320, 733697438, -659317486, 662354155, false⟩,
    ⟨678350043, 734738878, -661136452, 662198044, false⟩,
    ⟨677222170, 735778589, -662955042, 662035818, false⟩,
    ⟨676092704, 736816569, -664773240, 661867477, false⟩,
    ⟨674961646, 737852815, -666591033, 661693023, false⟩,
    ⟨673829000, 738887324, -668408405, 661512456, false⟩,
    ⟨672694769, 739920095, -670225342, 661325777, false⟩,
    ⟨671558955, 740951125, -672041830, 661132988, false⟩
  ]⟩

private def route17 : RouteChunk :=
  ⟨⟨671558955, 740951125, -672041830, 661132988, false⟩,
  [
    ⟨670421560, 741980412, -673857855, 660934088, false⟩,
    ⟨669282588, 743007952, -675673401, 660729080, false⟩,
    ⟨668142041, 744033744, -677488455, 660517964, false⟩,
    ⟨666999922, 745057785, -679303001, 660300741, false⟩,
    ⟨665856234, 746080074, -681117026, 660077412, false⟩,
    ⟨664710978, 747100606, -682930515, 659847979, false⟩,
    ⟨663564159, 748119380, -684743453, 659612442, false⟩,
    ⟨662415778, 749136395, -686555827, 659370803, false⟩,
    ⟨661265838, 750151646, -688367621, 659123062, false⟩,
    ⟨660114342, 751165132, -690178821, 658869221, false⟩,
    ⟨658961293, 752176850, -691989413, 658609282, false⟩,
    ⟨657806693, 753186799, -693799382, 658343245, false⟩,
    ⟨656650546, 754194975, -695608714, 658071112, false⟩,
    ⟨655492853, 755201377, -697417394, 657792884, false⟩,
    ⟨654333618, 756206001, -699225408, 657508563, false⟩,
    ⟨653172843, 757208847, -701032741, 657218150, false⟩,
    ⟨652010531, 758209910, -702839380, 656921645, false⟩,
    ⟨650846685, 759209189, -704645309, 656619052, false⟩,
    ⟨649681307, 760206682, -706450515, 656310371, false⟩,
    ⟨648514401, 761202385, -708254982, 655995604, false⟩,
    ⟨647345969, 762196298, -710058696, 655674752, false⟩,
    ⟨646176013, 763188417, -711861644, 655347817, false⟩,
    ⟨645004537, 764178741, -713663809, 655014801, false⟩,
    ⟨643831543, 765167266, -715465179, 654675705, false⟩,
    ⟨642657034, 766153990, -717265739, 654330531, false⟩,
    ⟨641481013, 767138912, -719065474, 653979280, false⟩,
    ⟨640303482, 768122029, -720864369, 653621954, false⟩,
    ⟨639124445, 769103338, -722662411, 653258556, false⟩,
    ⟨637943904, 770082837, -724459586, 652889086, false⟩,
    ⟨636761861, 771060524, -726255877, 652513547, false⟩,
    ⟨635578320, 772036397, -728051272, 652131941, false⟩,
    ⟨634393284, 773010453, -729845756, 651744268, false⟩
  ]⟩

private def route18 : RouteChunk :=
  ⟨⟨634393284, 773010453, -729845756, 651744268, false⟩,
  [
    ⟨633206755, 773982691, -731639315, 651350532, false⟩,
    ⟨632018736, 774953107, -733431933, 650950735, false⟩,
    ⟨630829230, 775921699, -735223597, 650544877, false⟩,
    ⟨629638239, 776888466, -737014291, 650132964, false⟩,
    ⟨628445767, 777853404, -738803879, 649715147, false⟩,
    ⟨627251815, 778816512, -740592273, 649291519, false⟩,
    ⟨626056388, 779777788, -742379460, 648862085, false⟩,
    ⟨624859488, 780737229, -744165425, 648426848, false⟩,
    ⟨623661118, 781694832, -745950152, 647985813, false⟩,
    ⟨622461279, 782650596, -747733627, 647538984, false⟩,
    ⟨621259977, 783604519, -749515835, 647086364, false⟩,
    ⟨620057212, 784556597, -751296762, 646627959, false⟩,
    ⟨618852988, 785506830, -753076394, 646163773, false⟩,
    ⟨617647308, 786455214, -754854714, 645693810, false⟩,
    ⟨616440175, 787401747, -756631709, 645218073, false⟩,
    ⟨615231591, 788346428, -758407364, 644736569, false⟩,
    ⟨614021559, 789289253, -760181665, 644249301, false⟩,
    ⟨612810082, 790230221, -761954596, 643756273, false⟩,
    ⟨611597164, 791169330, -763726144, 643257490, false⟩,
    ⟨610382806, 792106577, -765496293, 642752957, false⟩,
    ⟨609167012, 793041960, -767265030, 642242678, false⟩,
    ⟨607949785, 793975478, -769032339, 641726657, false⟩,
    ⟨606731127, 794907126, -770798206, 641204900, false⟩,
    ⟨605511041, 795836905, -772562616, 640677411, false⟩,
    ⟨604289531, 796764810, -774325555, 640144194, false⟩,
    ⟨603066599, 797690841, -776087008, 639605255, false⟩,
    ⟨601842247, 798614995, -777846962, 639060598, false⟩,
    ⟨600616479, 799537269, -779605401, 638510228, false⟩,
    ⟨599389298, 800457662, -781362311, 637954150, false⟩,
    ⟨598160707, 801376172, -783117677, 637392368, false⟩,
    ⟨596930708, 802292796, -784871485, 636824887, false⟩,
    ⟨595699304, 803207531, -786623721, 636251713, false⟩
  ]⟩

private def route19 : RouteChunk :=
  ⟨⟨595699304, 803207531, -786623721, 636251713, false⟩,
  [
    ⟨594466499, 804120377, -788374370, 635672851, false⟩,
    ⟨593232295, 805031331, -790123418, 635088304, false⟩,
    ⟨591996695, 805940391, -791870851, 634498079, false⟩,
    ⟨590759702, 806847554, -793616653, 633902180, false⟩,
    ⟨589521319, 807752818, -795360812, 633300613, false⟩,
    ⟨588281548, 808656182, -797103311, 632693382, false⟩,
    ⟨587040394, 809557642, -798844138, 632080493, false⟩,
    ⟨585797857, 810457198, -800583277, 631461951, false⟩,
    ⟨584553943, 811354847, -802320715, 630837760, false⟩,
    ⟨583308653, 812250587, -804056437, 630207927, false⟩,
    ⟨582061990, 813144415, -805790428, 629572457, false⟩,
    ⟨580813958, 814036330, -807522675, 628931354, false⟩,
    ⟨579564559, 814926329, -809253164, 628284625, false⟩,
    ⟨578313796, 815814411, -810981880, 627632274, false⟩,
    ⟨577061673, 816700573, -812708808, 626974307, false⟩,
    ⟨575808191, 817584813, -814433936, 626310730, false⟩,
    ⟨574553355, 818467130, -816157247, 625641547, false⟩,
    ⟨573297167, 819347520, -817878730, 624966765, false⟩,
    ⟨572039629, 820225983, -819598368, 624286388, false⟩,
    ⟨570780746, 821102515, -821316148, 623600423, false⟩,
    ⟨569520519, 821977115, -823032057, 622908875, false⟩,
    ⟨568258953, 822849781, -824746079, 622211750, false⟩,
    ⟨566996049, 823720511, -826458201, 621509053, false⟩,
    ⟨565731811, 824589303, -828168408, 620800790, false⟩,
    ⟨564466242, 825456154, -829876687, 620086966, false⟩,
    ⟨563199344, 826321063, -831583024, 619367588, false⟩,
    ⟨561931121, 827184027, -833287404, 618642661, false⟩,
    ⟨560661576, 828045045, -834989813, 617912191, false⟩,
    ⟨559390712, 828904115, -836690238, 617176184, false⟩,
    ⟨558118531, 829761234, -838388665, 616434646, false⟩,
    ⟨556845037, 830616400, -840085078, 615687582, false⟩,
    ⟨555570233, 831469612, -841779466, 614934999, false⟩
  ]⟩

private def route20 : RouteChunk :=
  ⟨⟨555570233, 831469612, -841779466, 614934999, false⟩,
  [
    ⟨554294121, 832320868, -843471813, 614176903, false⟩,
    ⟨553016706, 833170165, -845162106, 613413299, false⟩,
    ⟨551737988, 834017501, -846850330, 612644193, false⟩,
    ⟨550457973, 834862875, -848536473, 611869592, false⟩,
    ⟨549176662, 835706284, -850220519, 611089502, false⟩,
    ⟨547894059, 836547727, -851902455, 610303929, false⟩,
    ⟨546610167, 837387202, -853582268, 609512879, false⟩,
    ⟨545324988, 838224706, -855259943, 608716358, false⟩,
    ⟨544038527, 839060237, -856935467, 607914372, false⟩,
    ⟨542750785, 839893794, -858608826, 607106928, false⟩,
    ⟨541461766, 840725375, -860280006, 606294032, false⟩,
    ⟨540171473, 841554977, -861948993, 605475690, false⟩,
    ⟨538879909, 842382600, -863615774, 604651909, false⟩,
    ⟨537587076, 843208240, -865280334, 603822695, false⟩,
    ⟨536292979, 844031895, -866942661, 602988054, false⟩,
    ⟨534997620, 844853565, -868602740, 602147993, false⟩,
    ⟨533701002, 845673247, -870260557, 601302518, false⟩,
    ⟨532403128, 846490939, -871916100, 600451635, false⟩,
    ⟨531104001, 847306639, -873569355, 599595353, false⟩,
    ⟨529803625, 848120345, -875220307, 598733675, false⟩,
    ⟨528502002, 848932055, -876868943, 597866611, false⟩,
    ⟨527199135, 849741768, -878515250, 596994165, false⟩,
    ⟨525895027, 850549481, -880159214, 596116345, false⟩,
    ⟨524589683, 851355193, -881800821, 595233158, false⟩,
    ⟨523283103, 852158902, -883440058, 594344609, false⟩,
    ⟨521975293, 852960605, -885076912, 593450706, false⟩,
    ⟨520666254, 853760301, -886711369, 592551456, false⟩,
    ⟨519355990, 854557988, -888343415, 591646865, false⟩,
    ⟨518044504, 855353665, -889973037, 590736941, false⟩,
    ⟨516731799, 856147328, -891600221, 589821689, false⟩,
    ⟨515417878, 856938977, -893224954, 588901117, false⟩,
    ⟨514102744, 857728610, -894847223, 587975233, false⟩
  ]⟩

private def route21 : RouteChunk :=
  ⟨⟨514102744, 857728610, -894847223, 587975233, false⟩,
  [
    ⟨512786401, 858516224, -896467015, 587044042, false⟩,
    ⟨511468850, 859301818, -898084315, 586107551, false⟩,
    ⟨510150097, 860085390, -899699110, 585165769, false⟩,
    ⟨508830143, 860866939, -901311388, 584218702, false⟩,
    ⟨507508991, 861646461, -902921134, 583266356, false⟩,
    ⟨506186645, 862423956, -904528336, 582308739, false⟩,
    ⟨504863109, 863199422, -906132980, 581345859, false⟩,
    ⟨503538384, 863972856, -907735053, 580377722, false⟩,
    ⟨502212474, 864744258, -909334542, 579404335, false⟩,
    ⟨500885383, 865513624, -910931433, 578425706, false⟩,
    ⟨499557113, 866280954, -912525713, 577441842, false⟩,
    ⟨498227667, 867046246, -914117369, 576452751, false⟩,
    ⟨496897049, 867809497, -915706388, 575458438, false⟩,
    ⟨495565262, 868570706, -917292757, 574458913, false⟩,
    ⟨494232309, 869329871, -918876462, 573454182, false⟩,
    ⟨492898192, 870086991, -920457491, 572444252, false⟩,
    ⟨491562916, 870842063, -922035830, 571429132, false⟩,
    ⟨490226483, 871595087, -923611466, 570408828, false⟩,
    ⟨488888897, 872346059, -925184386, 569383348, false⟩,
    ⟨487550160, 873094978, -926754577, 568352700, false⟩,
    ⟨486210276, 873841843, -928322026, 567316891, false⟩,
    ⟨484869248, 874586652, -929886720, 566275928, false⟩,
    ⟨483527079, 875329403, -931448646, 565229820, false⟩,
    ⟨482183772, 876070094, -933007792, 564178573, false⟩,
    ⟨480839331, 876808724, -934564143, 563122196, false⟩,
    ⟨479493758, 877545290, -936117688, 562060696, false⟩,
    ⟨478147056, 878279792, -937668412, 560994082, false⟩,
    ⟨476799230, 879012226, -939216304, 559922359, false⟩,
    ⟨475450282, 879742593, -940761351, 558845538, false⟩,
    ⟨474100215, 880470889, -942303539, 557763624, false⟩,
    ⟨472749032, 881197113, -943842856, 556676627, false⟩,
    ⟨471396737, 881921264, -945379289, 555584553, false⟩
  ]⟩

private def route22 : RouteChunk :=
  ⟨⟨471396737, 881921264, -945379289, 555584553, false⟩,
  [
    ⟨470043332, 882643340, -946912825, 554487411, false⟩,
    ⟨468688822, 883363339, -948443451, 553385209, false⟩,
    ⟨467333209, 884081259, -949971156, 552277955, false⟩,
    ⟨465976496, 884797098, -951495925, 551165657, false⟩,
    ⟨464618686, 885510856, -953017746, 550048322, false⟩,
    ⟨463259784, 886222530, -954536606, 548925958, false⟩,
    ⟨461899791, 886932119, -956052494, 547798575, false⟩,
    ⟨460538711, 887639620, -957565395, 546666179, false⟩,
    ⟨459176548, 888345033, -959075298, 545528780, false⟩,
    ⟨457813304, 889048356, -960582190, 544386384, false⟩,
    ⟨456448982, 889749586, -962086058, 543239001, false⟩,
    ⟨455083587, 890448723, -963586890, 542086638, false⟩,
    ⟨453717121, 891145765, -965084673, 540929304, false⟩,
    ⟨452349587, 891840709, -966579395, 539767007, false⟩,
    ⟨450980989, 892533555, -968071043, 538599755, false⟩,
    ⟨449611330, 893224301, -969559604, 537427557, false⟩,
    ⟨448240612, 893912945, -971045066, 536250421, false⟩,
    ⟨446868840, 894599486, -972527418, 535068355, false⟩,
    ⟨445496017, 895283921, -974006645, 533881367, false⟩,
    ⟨444122145, 895966250, -975482736, 532689467, false⟩,
    ⟨442747228, 896646470, -976955679, 531492662, false⟩,
    ⟨441371269, 897324581, -978425461, 530290961, false⟩,
    ⟨439994271, 898000580, -979892070, 529084373, false⟩,
    ⟨438616239, 898674466, -981355493, 527872906, false⟩,
    ⟨437237174, 899346237, -982815718, 526656569, false⟩,
    ⟨435857080, 900015892, -984272733, 525435370, false⟩,
    ⟨434475961, 900683429, -985726525, 524209317, false⟩,
    ⟨433093819, 901348847, -987177083, 522978420, false⟩,
    ⟨431710658, 902012144, -988624394, 521742688, false⟩,
    ⟨430326481, 902673318, -990068446, 520502128, false⟩,
    ⟨428941292, 903332368, -991509226, 519256750, false⟩,
    ⟨427555093, 903989293, -992946724, 518006562, false⟩
  ]⟩

private def route23 : RouteChunk :=
  ⟨⟨427555093, 903989293, -992946724, 518006562, false⟩,
  [
    ⟨426167889, 904644091, -994380925, 516751573, false⟩,
    ⟨424779681, 905296759, -995811819, 515491792, false⟩,
    ⟨423390474, 905947298, -997239393, 514227228, false⟩,
    ⟨422000271, 906595705, -998663636, 512957890, false⟩,
    ⟨420609074, 907241978, -1000084534, 511683786, false⟩,
    ⟨419216888, 907886116, -1001502077, 510404925, false⟩,
    ⟨417823716, 908528119, -1002916252, 509121317, false⟩,
    ⟨416429560, 909167983, -1004327047, 507832970, false⟩,
    ⟨415034424, 909805708, -1005734450, 506539894, false⟩,
    ⟨413638312, 910441292, -1007138449, 505242097, false⟩,
    ⟨412241227, 911074734, -1008539032, 503939588, false⟩,
    ⟨410843171, 911706032, -1009936188, 502632377, false⟩,
    ⟨409444149, 912335185, -1011329905, 501320473, false⟩,
    ⟨408044163, 912962190, -1012720170, 500003884, false⟩,
    ⟨406643217, 913587048, -1014106973, 498682620, false⟩,
    ⟨405241314, 914209756, -1015490300, 497356690, false⟩,
    ⟨403838458, 914830312, -1016870140, 496026104, false⟩,
    ⟨402434651, 915448716, -1018246483, 494690870, false⟩,
    ⟨401029897, 916064966, -1019619315, 493350997, false⟩,
    ⟨399624200, 916679060, -1020988625, 492006496, false⟩,
    ⟨398217562, 917290997, -1022354401, 490657375, false⟩,
    ⟨396809987, 917900776, -1023716633, 489303644, false⟩,
    ⟨395401479, 918508394, -1025075307, 487945312, false⟩,
    ⟨393992040, 919113852, -1026430413, 486582388, false⟩,
    ⟨392581674, 919717146, -1027781939, 485214883, false⟩,
    ⟨391170384, 920318277, -1029129873, 483842804, false⟩,
    ⟨389758174, 920917242, -1030474204, 482466163, false⟩,
    ⟨388345047, 921514039, -1031814920, 481084967, false⟩,
    ⟨386931006, 922108669, -1033152010, 479699228, false⟩,
    ⟨385516054, 922701128, -1034485462, 478308954, false⟩,
    ⟨384100195, 923291417, -1035815266, 476914154, false⟩,
    ⟨382683432, 923879533, -1037141408, 475514840, false⟩
  ]⟩

private def route24 : RouteChunk :=
  ⟨⟨382683432, 923879533, -1037141408, 475514840, false⟩,
  [
    ⟨381265769, 924465474, -1038463878, 474111019, false⟩,
    ⟨379847209, 925049241, -1039782665, 472702702, false⟩,
    ⟨378427755, 925630831, -1041097758, 471289899, false⟩,
    ⟨377007410, 926210242, -1042409144, 469872619, false⟩,
    ⟨375586178, 926787474, -1043716813, 468450872, false⟩,
    ⟨374164063, 927362526, -1045020753, 467024667, false⟩,
    ⟨372741067, 927935395, -1046320953, 465594015, false⟩,
    ⟨371317194, 928506080, -1047617401, 464158925, false⟩,
    ⟨369892447, 929074581, -1048910088, 462719407, false⟩,
    ⟨368466830, 929640896, -1050199000, 461275471, false⟩,
    ⟨367040346, 930205023, -1051484128, 459827126, false⟩,
    ⟨365612998, 930766961, -1052765460, 458374384, false⟩,
    ⟨364184790, 931326709, -1054042985, 456917253, false⟩,
    ⟨362755724, 931884266, -1055316691, 455455743, false⟩,
    ⟨361325806, 932439629, -1056586569, 453989865, false⟩,
    ⟨359895037, 932992799, -1057852606, 452519628, false⟩,
    ⟨358463421, 933543773, -1059114791, 451045043, false⟩,
    ⟨357030961, 934092550, -1060373115, 449566120, false⟩,
    ⟨355597662, 934639130, -1061627565, 448082868, false⟩,
    ⟨354163525, 935183510, -1062878130, 446595298, false⟩,
    ⟨352728556, 935725689, -1064124801, 445103419, false⟩,
    ⟨351292756, 936265667, -1065367565, 443607243, false⟩,
    ⟨349856130, 936803442, -1066606412, 442106779, false⟩,
    ⟨348418680, 937339012, -1067841331, 440602037, false⟩,
    ⟨346980411, 937872376, -1069072312, 439093028, false⟩,
    ⟨345541325, 938403534, -1070299343, 437579762, false⟩,
    ⟨344101426, 938932484, -1071522414, 436062249, false⟩,
    ⟨342660717, 939459224, -1072741514, 434540499, false⟩,
    ⟨341219202, 939983753, -1073956632, 433014523, false⟩,
    ⟨339776884, 940506071, -1075167758, 431484331, false⟩,
    ⟨338333767, 941026175, -1076374880, 429949933, false⟩,
    ⟨336889853, 941544065, -1077577989, 428411340, false⟩
  ]⟩

private def route25 : RouteChunk :=
  ⟨⟨336889853, 941544065, -1077577989, 428411340, false⟩,
  [
    ⟨335445147, 942059740, -1078777073, 426868562, false⟩,
    ⟨333999651, 942573198, -1079972122, 425321610, false⟩,
    ⟨332553370, 943084437, -1081163125, 423770494, false⟩,
    ⟨331106306, 943593458, -1082350072, 422215224, false⟩,
    ⟨329658463, 944100258, -1083532953, 420655812, false⟩,
    ⟨328209844, 944604837, -1084711756, 419092267, false⟩,
    ⟨326760452, 945107193, -1085886471, 417524600, false⟩,
    ⟨325310292, 945607325, -1087057089, 415952822, false⟩,
    ⟨323859367, 946105232, -1088223597, 414376944, false⟩,
    ⟨322407679, 946600913, -1089385987, 412796975, false⟩,
    ⟨320955232, 947094366, -1090544247, 411212927, false⟩,
    ⟨319502031, 947585591, -1091698368, 409624810, false⟩,
    ⟨318048077, 948074586, -1092848338, 408032634, false⟩,
    ⟨316593376, 948561350, -1093994148, 406436412, false⟩,
    ⟨315137929, 949045882, -1095135787, 404836153, false⟩,
    ⟨313681740, 949528181, -1096273245, 403231868, false⟩,
    ⟨312224814, 950008245, -1097406513, 401623568, false⟩,
    ⟨310767153, 950486074, -1098535579, 400011264, false⟩,
    ⟨309308760, 950961666, -1099660433, 398394966, false⟩,
    ⟨307849640, 951435021, -1100781066, 396774686, false⟩,
    ⟨306389795, 951906137, -1101897466, 395150433, false⟩,
    ⟨304929230, 952375013, -1103009625, 393522220, false⟩,
    ⟨303467947, 952841648, -1104117533, 391890058, false⟩,
    ⟨302005949, 953306040, -1105221178, 390253956, false⟩,
    ⟨300543241, 953768190, -1106320551, 388613926, false⟩,
    ⟨299079826, 954228095, -1107415642, 386969979, false⟩,
    ⟨297615707, 954685755, -1108506441, 385322126, false⟩,
    ⟨296150888, 955141168, -1109592938, 383670378, false⟩,
    ⟨294685372, 955594334, -1110675123, 382014746, false⟩,
    ⟨293219163, 956045251, -1111752987, 380355241, false⟩,
    ⟨291752263, 956493919, -1112826519, 378691874, false⟩,
    ⟨290284677, 956940336, -1113895710, 377024657, false⟩
  ]⟩

private def route26 : RouteChunk :=
  ⟨⟨290284677, 956940336, -1113895710, 377024657, false⟩,
  [
    ⟨288816408, 957384501, -1114960549, 375353600, false⟩,
    ⟨287347460, 957826413, -1116021027, 373678715, false⟩,
    ⟨285877835, 958266071, -1117077135, 372000012, false⟩,
    ⟨284407537, 958703475, -1118128862, 370317504, false⟩,
    ⟨282936570, 959138622, -1119176200, 368631201, false⟩,
    ⟨281464938, 959571513, -1120219137, 366941114, false⟩,
    ⟨279992643, 960002146, -1121257665, 365247255, false⟩,
    ⟨278519689, 960430519, -1122291773, 363549635, false⟩,
    ⟨277046080, 960856633, -1123321453, 361848265, false⟩,
    ⟨275571819, 961280486, -1124346695, 360143157, false⟩,
    ⟨274096910, 961702077, -1125367489, 358434323, false⟩,
    ⟨272621355, 962121404, -1126383826, 356721772, false⟩,
    ⟨271145160, 962538468, -1127395695, 355005517, false⟩,
    ⟨269668326, 962953267, -1128403089, 353285570, false⟩,
    ⟨268190857, 963365800, -1129405997, 351561941, false⟩,
    ⟨266712757, 963776066, -1130404410, 349834642, false⟩,
    ⟨265234030, 964184064, -1131398318, 348103685, false⟩,
    ⟨263754679, 964589793, -1132387713, 346369081, false⟩,
    ⟨262274707, 964993253, -1133372584, 344630841, false⟩,
    ⟨260794118, 965394442, -1134352923, 342888978, false⟩,
    ⟨259312915, 965793359, -1135328721, 341143503, false⟩,
    ⟨257831102, 966190003, -1136299967, 339394426, false⟩,
    ⟨256348682, 966584374, -1137266654, 337641761, false⟩,
    ⟨254865660, 966976471, -1138228771, 335885518, false⟩,
    ⟨253382037, 967366292, -1139186309, 334125709, false⟩,
    ⟨251897818, 967753837, -1140139260, 332362346, false⟩,
    ⟨250413007, 968139105, -1141087615, 330595441, false⟩,
    ⟨248927606, 968522094, -1142031363, 328825005, false⟩,
    ⟨247441619, 968902805, -1142970497, 327051050, false⟩,
    ⟨245955050, 969281235, -1143905007, 325273587, false⟩,
    ⟨244467903, 969657385, -1144834884, 323492629, false⟩,
    ⟨242980180, 970031253, -1145760120, 321708188, false⟩
  ]⟩

private def route27 : RouteChunk :=
  ⟨⟨242980180, 970031253, -1145760120, 321708188, false⟩,
  [
    ⟨241491885, 970402839, -1146680704, 319920274, false⟩,
    ⟨240003022, 970772141, -1147596629, 318128900, false⟩,
    ⟨238513595, 971139158, -1148507886, 316334078, false⟩,
    ⟨237023606, 971503891, -1149414465, 314535820, false⟩,
    ⟨235533059, 971866337, -1150316358, 312734137, false⟩,
    ⟨234041959, 972226497, -1151213556, 310929041, false⟩,
    ⟨232550307, 972584369, -1152106051, 309120545, false⟩,
    ⟨231058108, 972939952, -1152993833, 307308660, false⟩,
    ⟨229565366, 973293246, -1153876893, 305493398, false⟩,
    ⟨228072083, 973644250, -1154755224, 303674771, false⟩,
    ⟨226578264, 973992962, -1155628817, 301852792, false⟩,
    ⟨225083911, 974339383, -1156497662, 300027472, false⟩,
    ⟨223589029, 974683511, -1157361752, 298198823, false⟩,
    ⟨222093621, 975025345, -1158221077, 296366857, false⟩,
    ⟨220597690, 975364885, -1159075630, 294531587, false⟩,
    ⟨219101240, 975702130, -1159925401, 292693024, false⟩,
    ⟨217604275, 976037079, -1160770383, 290851181, false⟩,
    ⟨216106797, 976369731, -1161610566, 289006070, false⟩,
    ⟨214608811, 976700086, -1162445943, 287157702, false⟩,
    ⟨213110320, 977028143, -1163276504, 285306091, false⟩,
    ⟨211611327, 977353900, -1164102243, 283451248, false⟩,
    ⟨210111837, 977677358, -1164923149, 281593185, false⟩,
    ⟨208611852, 977998515, -1165739215, 279731915, false⟩,
    ⟨207111376, 978317371, -1166550433, 277867450, false⟩,
    ⟨205610413, 978633924, -1167356795, 275999803, false⟩,
    ⟨204108966, 978948175, -1168158291, 274128984, false⟩,
    ⟨202607039, 979260123, -1168954915, 272255008, false⟩,
    ⟨201104635, 979569766, -1169746657, 270377886, false⟩,
    ⟨199601758, 979877104, -1170533510, 268497630, false⟩,
    ⟨198098411, 980182136, -1171315466, 266614253, false⟩,
    ⟨196594598, 980484862, -1172092516, 264727767, false⟩,
    ⟨195090322, 980785280, -1172864653, 262838184, false⟩
  ]⟩

private def route28 : RouteChunk :=
  ⟨⟨195090322, 980785280, -1172864653, 262838184, false⟩,
  [
    ⟨193585587, 981083391, -1173631868, 260945518, false⟩,
    ⟨192080397, 981379193, -1174394153, 259049780, false⟩,
    ⟨190574755, 981672686, -1175151502, 257150983, false⟩,
    ⟨189068664, 981963869, -1175903904, 255249139, false⟩,
    ⟨187562129, 982252741, -1176651354, 253344262, false⟩,
    ⟨186055152, 982539302, -1177393842, 251436362, false⟩,
    ⟨184547737, 982823551, -1178131361, 249525453, false⟩,
    ⟨183039888, 983105487, -1178863903, 247611548, false⟩,
    ⟨181531608, 983385110, -1179591461, 245694658, false⟩,
    ⟨180022901, 983662419, -1180314026, 243774797, false⟩,
    ⟨178513771, 983937413, -1181031591, 241851977, false⟩,
    ⟨177004220, 984210092, -1181744148, 239926211, false⟩,
    ⟨175494253, 984480455, -1182451690, 237997511, false⟩,
    ⟨173983873, 984748502, -1183154209, 236065890, false⟩,
    ⟨172473084, 985014231, -1183851697, 234131361, false⟩,
    ⟨170961889, 985277642, -1184544147, 232193936, false⟩,
    ⟨169450291, 985538735, -1185231551, 230253627, false⟩,
    ⟨167938295, 985797509, -1185913901, 228310449, false⟩,
    ⟨166425904, 986053963, -1186591191, 226364412, false⟩,
    ⟨164913120, 986308097, -1187263413, 224415531, false⟩,
    ⟨163399949, 986559910, -1187930558, 222463818, false⟩,
    ⟨161886394, 986809402, -1188592621, 220509285, false⟩,
    ⟨160372457, 987056571, -1189249593, 218551946, false⟩,
    ⟨158858143, 987301418, -1189901468, 216591813, false⟩,
    ⟨157343456, 987543942, -1190548237, 214628899, false⟩,
    ⟨155828398, 987784142, -1191189894, 212663217, false⟩,
    ⟨154312973, 988022017, -1191826431, 210694780, false⟩,
    ⟨152797185, 988257568, -1192457842, 208723600, false⟩,
    ⟨151281038, 988490793, -1193084118, 206749691, false⟩,
    ⟨149764535, 988721692, -1193705254, 204773065, false⟩,
    ⟨148247679, 988950265, -1194321241, 202793735, false⟩,
    ⟨146730474, 989176510, -1194932072, 200811715, false⟩
  ]⟩

private def route29 : RouteChunk :=
  ⟨⟨146730474, 989176510, -1194932072, 200811715, false⟩,
  [
    ⟨145212925, 989400428, -1195537741, 198827017, false⟩,
    ⟨143695033, 989622017, -1196138241, 196839654, false⟩,
    ⟨142176804, 989841278, -1196733564, 194849639, false⟩,
    ⟨140658239, 990058210, -1197323703, 192856985, false⟩,
    ⟨139139344, 990272812, -1197908653, 190861705, false⟩,
    ⟨137620122, 990485084, -1198488404, 188863813, false⟩,
    ⟨136100575, 990695025, -1199062952, 186863320, false⟩,
    ⟨134580709, 990902635, -1199632289, 184860241, false⟩,
    ⟨133060525, 991107914, -1200196407, 182854589, false⟩,
    ⟨131540029, 991310860, -1200755301, 180846376, false⟩,
    ⟨130019223, 991511473, -1201308964, 178835615, false⟩,
    ⟨128498111, 991709754, -1201857388, 176822320, false⟩,
    ⟨126976696, 991905700, -1202400568, 174806503, false⟩,
    ⟨125454983, 992099313, -1202938496, 172788179, false⟩,
    ⟨123932975, 992290591, -1203471166, 170767360, false⟩,
    ⟨122410675, 992479535, -1203998571, 168744059, false⟩,
    ⟨120888087, 992666142, -1204520704, 166718289, false⟩,
    ⟨119365215, 992850414, -1205037560, 164690064, false⟩,
    ⟨117842062, 993032350, -1205549132, 162659397, false⟩,
    ⟨116318631, 993211949, -1206055412, 160626301, false⟩,
    ⟨114794927, 993389211, -1206556396, 158590790, false⟩,
    ⟨113270952, 993564136, -1207052075, 156552876, false⟩,
    ⟨111746711, 993736722, -1207542444, 154512573, false⟩,
    ⟨110222207, 993906970, -1208027497, 152469894, false⟩,
    ⟨108697444, 994074879, -1208507227, 150424853, false⟩,
    ⟨107172425, 994240449, -1208981628, 148377462, false⟩,
    ⟨105647154, 994403680, -1209450693, 146327736, false⟩,
    ⟨104121634, 994564571, -1209914417, 144275687, false⟩,
    ⟨102595869, 994723121, -1210372793, 142221329, false⟩,
    ⟨101069863, 994879331, -1210825815, 140164676, false⟩,
    ⟨99543619, 995033199, -1211273477, 138105740, false⟩,
    ⟨98017140, 995184727, -1211715772, 136044535, false⟩
  ]⟩

private def route30 : RouteChunk :=
  ⟨⟨98017140, 995184727, -1211715772, 136044535, false⟩,
  [
    ⟨96490431, 995333912, -1212152696, 133981075, false⟩,
    ⟨94963495, 995480755, -1212584241, 131915372, false⟩,
    ⟨93436336, 995625256, -1213010401, 129847441, false⟩,
    ⟨91908956, 995767414, -1213431171, 127777295, false⟩,
    ⟨90381361, 995907229, -1213846545, 125704947, false⟩,
    ⟨88853553, 996044701, -1214256517, 123630411, false⟩,
    ⟨87325535, 996179829, -1214661080, 121553700, false⟩,
    ⟨85797312, 996312612, -1215060229, 119474827, false⟩,
    ⟨84268888, 996443051, -1215453959, 117393807, false⟩,
    ⟨82740265, 996571146, -1215842263, 115310653, false⟩,
    ⟨81211447, 996696895, -1216225135, 113225379, false⟩,
    ⟨79682438, 996820299, -1216602571, 111137997, false⟩,
    ⟨78153242, 996941358, -1216974563, 109048522, false⟩,
    ⟨76623861, 997060070, -1217341108, 106956967, false⟩,
    ⟨75094301, 997176437, -1217702198, 104863346, false⟩,
    ⟨73564564, 997290457, -1218057828, 102767672, false⟩,
    ⟨72034653, 997402130, -1218407993, 100669959, false⟩,
    ⟨70504573, 997511456, -1218752687, 98570220, false⟩,
    ⟨68974328, 997618435, -1219091905, 96468470, false⟩,
    ⟨67443920, 997723067, -1219425641, 94364722, false⟩,
    ⟨65913353, 997825350, -1219753889, 92258990, false⟩,
    ⟨64382631, 997925286, -1220076645, 90151286, false⟩,
    ⟨62851758, 998022874, -1220393903, 88041626, false⟩,
    ⟨61320736, 998118113, -1220705658, 85930023, false⟩,
    ⟨59789571, 998211003, -1221011903, 83816490, false⟩,
    ⟨58258265, 998301545, -1221312635, 81701041, false⟩,
    ⟨56726821, 998389737, -1221607848, 79583690, false⟩,
    ⟨55195244, 998475581, -1221897535, 77464450, false⟩,
    ⟨53663538, 998559074, -1222181694, 75343336, false⟩,
    ⟨52131705, 998640218, -1222460317, 73220362, false⟩,
    ⟨50599749, 998719012, -1222733400, 71095540, false⟩,
    ⟨49067674, 998795456, -1223000938, 68968885, false⟩
  ]⟩

private def route31 : RouteChunk :=
  ⟨⟨49067674, 998795456, -1223000938, 68968885, false⟩,
  [
    ⟨47535484, 998869550, -1223262926, 66840411, false⟩,
    ⟨46003182, 998941293, -1223519359, 64710132, false⟩,
    ⟨44470772, 999010686, -1223770232, 62578060, false⟩,
    ⟨42938257, 999077728, -1224015540, 60444211, false⟩,
    ⟨41405641, 999142419, -1224255277, 58308598, false⟩,
    ⟨39872928, 999204759, -1224489440, 56171235, false⟩,
    ⟨38340120, 999264747, -1224717544, 54032101, false⟩,
    ⟨36807223, 999322385, -1224937124, 51891040, false⟩,
    ⟨35274239, 999377670, -1225147824, 49748056, false⟩,
    ⟨33741172, 999430605, -1225349637, 47603181, false⟩,
    ⟨32208025, 999481187, -1225542554, 45456444, false⟩,
    ⟨30674803, 999529418, -1225726569, 43307878, false⟩,
    ⟨29141509, 999575296, -1225901673, 41157513, false⟩,
    ⟨27608146, 999618822, -1226067859, 39005380, false⟩,
    ⟨26074718, 999659997, -1226225120, 36851509, false⟩,
    ⟨24541229, 999698819, -1226373449, 34695933, true⟩,
    ⟨23007681, 999735288, -1226512839, 32538681, true⟩,
    ⟨21474080, 999769405, -1226643283, 30379784, true⟩,
    ⟨19940429, 999801170, -1226764773, 28219274, true⟩,
    ⟨18406730, 999830582, -1226877303, 26057183, true⟩,
    ⟨16872988, 999857641, -1226980867, 23893540, true⟩,
    ⟨15339206, 999882347, -1227075457, 21728376, true⟩,
    ⟨13805389, 999904701, -1227161068, 19561724, true⟩,
    ⟨12271538, 999924702, -1227237693, 17393615, true⟩,
    ⟨10737659, 999942350, -1227305325, 15224078, true⟩,
    ⟨9203755, 999957645, -1227363959, 13053146, true⟩,
    ⟨7669829, 999970586, -1227413588, 10880850, true⟩,
    ⟨6135885, 999981175, -1227454206, 8707221, true⟩,
    ⟨4601926, 999989411, -1227485808, 6532290, true⟩,
    ⟨3067957, 999995294, -1227508388, 4356089, true⟩,
    ⟨1533980, 999998823, -1227521940, 2178648, true⟩,
    ⟨0, 1000000000, -1227526459, 0, true⟩
  ]⟩

private def route : List RouteChunk :=
  [
    route0, route1, route2, route3, route4, route5, route6, route7,
    route8, route9, route10, route11, route12, route13, route14, route15,
    route16, route17, route18, route19, route20, route21, route22, route23,
    route24, route25, route26, route27, route28, route29, route30, route31
  ]

private def track : List Pose := route.flatMap RouteChunk.rest

-- Each numerical check reduces an integer computation in the kernel.
section

set_option maxRecDepth 10000

set_option maxHeartbeats 6400000 in
-- Check that the affine enclosures bound the vertices of all 1,812 trapezoids.
private theorem outline_valid : outline.valid = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check the order and shared endpoints of all 1,812 trapezoids.
private theorem sides_linked : linked sides :=
  linked_of_check (by decide +kernel)

set_option maxHeartbeats 6400000 in
-- Sum the integer trapezoid areas across the entire polygon.
private theorem sides_area : (4439 : ℤ) * 10 ^ 15 ≤ twiceArea sides := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check the four wall inequalities across the profile at the entrance.
private theorem first_pose_check : poseCheck outline firstPose = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route0_check : route0.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route1_check : route1.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route2_check : route2.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route3_check : route3.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route4_check : route4.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route5_check : route5.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route6_check : route6.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route7_check : route7.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route8_check : route8.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route9_check : route9.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route10_check : route10.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route11_check : route11.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route12_check : route12.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route13_check : route13.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route14_check : route14.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route15_check : route15.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route16_check : route16.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route17_check : route17.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route18_check : route18.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route19_check : route19.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route20_check : route20.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route21_check : route21.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route22_check : route22.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route23_check : route23.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route24_check : route24.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route25_check : route25.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route26_check : route26.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route27_check : route27.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route28_check : route28.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route29_check : route29.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route30_check : route30.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Check each pose and each intervening turn in this 32-step segment.
private theorem route31_check : route31.check outline = true := by decide +kernel

set_option maxHeartbeats 6400000 in
-- Combine the checks for the 32 consecutive parts of the route.
private theorem route_checked : route.all (RouteChunk.check outline) = true := by
  simp only [route, List.all_cons, List.all_nil, Bool.true_and,
    route0_check, route1_check, route2_check, route3_check, route4_check,
    route5_check, route6_check, route7_check, route8_check, route9_check,
    route10_check, route11_check, route12_check, route13_check, route14_check,
    route15_check, route16_check, route17_check, route18_check, route19_check,
    route20_check, route21_check, route22_check, route23_check, route24_check,
    route25_check, route26_check, route27_check, route28_check, route29_check,
    route30_check, route31_check]

set_option maxHeartbeats 6400000 in
-- Reduce consecutive lists of poses to compare all chunk endpoints.
private theorem route_linked : chunkConnect firstPose route := by
  repeat' first | rfl | exact True.intro | constructor

set_option maxHeartbeats 6400000 in
-- Reduce the 1,024-step track to determine the final pose.
private theorem route_end : lastHeading (lastPose firstPose track) :=
  ⟨rfl, rfl, rfl⟩

private theorem sides_nonempty : sides ≠ [] := by decide

end

/-- **Gerver's lower bound for the moving sofa constant.** The moving sofa constant, the
supremum of the areas of connected Lebesgue-measurable planar shapes that a continuous rigid motion
can carry through the right-angled corridor of width $1$, is at least $2.2195$.

Source: catalogue line 22, printed Gerver lower target, not an exact area formula. -/
public theorem gerver_printed_lower :
    ENNReal.ofReal ((4439 : ℝ) / 2000) ≤ MovingSofa.optimalArea
    := by
  have hmeas : NullMeasurableSet (polygon sides) volume :=
    (polygon_closed sides).measurableSet.nullMeasurableSet
  have hconn : IsConnected (polygon sides) := by
    obtain ⟨e, es, hs⟩ := List.exists_cons_of_ne_nil sides_nonempty
    rw [hs]
    apply polygon_connected
    rw [← hs]
    exact sides_linked
  have hne : ∃ e, e ∈ sides := List.exists_mem_of_ne_nil _ sides_nonempty
  obtain ⟨ha, hb⟩ := checks_of_chunks route_linked route_checked
  have hpass := passage_of_checks outline_valid sides_linked hne first_pose_check ha hb route_end
  have hsofa : IsSofa (polygon sides) := ⟨hmeas, hconn, hpass⟩
  refine le_trans ?_ ((polygon_area sides_linked).trans
    (le_iSup_of_le (polygon sides) (le_iSup_of_le hsofa le_rfl)))
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos scale_pos 2))).mpr
  have h : (4439 : ℝ) * 10 ^ 15 ≤ (twiceArea sides : ℝ) := by exact_mod_cast sides_area
  exact le_trans (by norm_num [scale]) h

end

end MovingSofaWanted
