/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import MathlibExt.Probability.Distributions.GaussianErf
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Distributions.GaussianErfIntervals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Density of the T3 approximation for three taxa

Folding the first normal coordinate about zero leaves the statistic unchanged.
Discard the axis `x = 0`, which has Gaussian probability zero. For `x > 0` and acute
`α`, the statistic is `x²` on and above the bisector. Below it, the statistic is the
square of the first coordinate after reflection. Its two signs give the remaining
two terms of the density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

noncomputable section
namespace Domains.Biology.Phylogenetics.SpeciesTree

/-- Angle at the internal-branch discount `φ` in model T3. -/
def t3Angle (φ : ℝ) : ℝ := arctan (1 / √(3 * (3 - 2 * φ)))

/-- Half the complementary angle, which gives the bisector of the two regions. -/
def t3Beta (α : ℝ) : ℝ := (π / 2 - α) / 2

/-- The T3 approximation as a function of the two Gaussian coordinates. Both signs
are evaluated at the actual coordinate, including at zero. -/
def t3Statistic (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (p.1 ^ 2 + 1 / 2 * (1 - Real.sign p.2) * p.2 ^ 2)
    (sin α ^ 2 * (p.1 + cot α * Real.sign p.1 * p.2) ^ 2)

/-- Density of the T3 approximation for a positive argument `z`, shift `μ` and acute
angle `α`. -/
def t3Density (μ α z : ℝ) : ℝ :=
  1 / (2 * √(2 * π * z)) *
    (exp (-z / 2) * (1 - erf ((√z * tan (t3Beta α) - μ) / √2)) +
      exp (-(√z - μ * cos α) ^ 2 / 2) *
        (1 - erf ((√z * tan (t3Beta α) + μ * sin α) / √2)) +
      exp (-(√z + μ * cos α) ^ 2 / 2) *
        (1 - erf ((√z * tan α + μ * sin α) / √2)))

private lemma measurable_stat (α : ℝ) : Measurable (t3Statistic α) := by
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  unfold t3Statistic
  fun_prop

private lemma stat_neg (α : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    t3Statistic α (-x, y) = t3Statistic α (x, y) := by
  simp only [t3Statistic, neg_sq, sign_of_neg (neg_lt_zero.mpr hx), sign_of_pos hx]
  ring_nf

private lemma bisector {α : ℝ} (ha : α ∈ Ioo 0 (π / 2)) :
    0 < tan (t3Beta α) ∧
    sin α + cos α * tan (t3Beta α) = 1 ∧
    cos α - sin α * tan (t3Beta α) = tan (t3Beta α) := by
  obtain ⟨hl, hu⟩ := ha
  have hl' : 0 < t3Beta α := by unfold t3Beta; linarith
  have hu' : t3Beta α < π / 2 := by unfold t3Beta; linarith
  have hc := cos_pos_of_mem_Ioo (show t3Beta α ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith, hu'⟩)
  have h : α + t3Beta α = π / 2 - t3Beta α := by unfold t3Beta; ring
  have hs := congrArg sin h
  have hcos := congrArg cos h
  rw [sin_add, sin_pi_div_two_sub] at hs
  rw [cos_add, cos_pi_div_two_sub] at hcos
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two hl' hu', ?_, ?_⟩
  · rw [tan_eq_sin_div_cos]
    field_simp
    linarith
  · rw [tan_eq_sin_div_cos]
    field_simp
    linarith

private lemma stat_pos {α x : ℝ} (ha : α ∈ Ioo 0 (π / 2)) (hx : 0 < x) (y : ℝ) :
    t3Statistic α (x, y) =
      if x * tan (t3Beta α) ≤ y then x ^ 2 else (sin α * x + cos α * y) ^ 2 := by
  obtain ⟨hk, hb, _⟩ := bisector ha
  have hs := sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans (by linarith [pi_pos]))
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], ha.2⟩
  have he : sin α ^ 2 * (x + cot α * Real.sign x * y) ^ 2 =
      (sin α * x + cos α * y) ^ 2 := by
    rw [sign_of_pos hx, cot_eq_cos_div_sin, ← mul_pow]
    congr 1
    field_simp
  have hdiff : sin α * x + cos α * y - x = cos α * (y - x * tan (t3Beta α)) := by
    linear_combination x * hb
  simp only [t3Statistic, he]
  split
  next hy =>
    have hp := (mul_pos hx hk).trans_le hy
    rw [sign_of_pos hp, sub_self, mul_zero, zero_mul, add_zero]
    exact min_eq_left (pow_le_pow_left₀ hx.le
      (sub_nonneg.mp (hdiff.symm ▸ mul_nonneg hc.le (sub_nonneg.mpr hy))) 2)
  next hy =>
    apply min_eq_right
    rcases lt_trichotomy y 0 with h | rfl | h
    · rw [sign_of_neg h]
      have hid : (sin α * x + cos α * y) ^ 2 + (cos α * x - sin α * y) ^ 2 =
          x ^ 2 + y ^ 2 := by
        linear_combination (x ^ 2 + y ^ 2) * sin_sq_add_cos_sq α
      linarith [sq_nonneg (cos α * x - sin α * y)]
    · simp only [mul_zero, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
      exact pow_le_pow_left₀ (mul_nonneg hs.le hx.le)
        (mul_le_of_le_one_left hx.le (sin_le_one α)) 2
    · rw [sign_of_pos h, sub_self, mul_zero, zero_mul, add_zero]
      apply pow_le_pow_left₀ (by positivity)
      rw [← sub_nonpos, hdiff]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr (le_of_not_ge hy))

private def reflect (α : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (sin α * p.1 + cos α * p.2, cos α * p.1 - sin α * p.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' t x := by ext <;> simp <;> ring

private lemma reflect_apply (α : ℝ) (p : ℝ × ℝ) :
    reflect α p = (sin α * p.1 + cos α * p.2, cos α * p.1 - sin α * p.2) := rfl

private lemma reflect_twice (α : ℝ) (p : ℝ × ℝ) : reflect α (reflect α p) = p := by
  simp only [reflect_apply]
  ext
  · linear_combination p.1 * sin_sq_add_cos_sq α
  · linear_combination p.2 * sin_sq_add_cos_sq α

private lemma volume_reflect (α : ℝ) : volume.map (reflect α) = volume := by
  have hi : (reflect α).comp (reflect α) = LinearMap.id :=
    LinearMap.ext (reflect_twice α)
  have hd := congrArg LinearMap.det hi
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have habs : |LinearMap.det (reflect α)| = 1 := by
    rw [← abs_one, abs_eq_iff_mul_self_eq, one_mul]
    exact hd
  have hn : LinearMap.det (reflect α) ≠ 0 := by
    intro hh
    simp [hh] at hd
  rw [Measure.volume_eq_prod,
    Measure.map_linearMap_addHaar_eq_smul_addHaar (volume.prod volume) hn, abs_inv,
    habs, inv_one, ENNReal.ofReal_one, one_smul]

private def joint (a b : ℝ) := (gaussianReal a 1).prod (gaussianReal b 1)

private def pdf (a b : ℝ) (p : ℝ × ℝ) := gaussianPDF a 1 p.1 * gaussianPDF b 1 p.2

private lemma measurable_pdf (a b : ℝ) : Measurable (pdf a b) :=
  ((measurable_gaussianPDF a 1).comp measurable_fst).mul
    ((measurable_gaussianPDF b 1).comp measurable_snd)

private lemma joint_integral (a b : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂joint a b = ∫⁻ p, pdf a b p * f p := by
  have h : joint a b = volume.withDensity (pdf a b) := by
    rw [joint, gaussianReal_of_var_ne_zero a one_ne_zero, gaussianReal_of_var_ne_zero b one_ne_zero,
      prod_withDensity (measurable_gaussianPDF a 1) (measurable_gaussianPDF b 1),
      Measure.volume_eq_prod]
    rfl
  rw [h, lintegral_withDensity_eq_lintegral_mul _ (measurable_pdf a b) hf]
  rfl

private lemma pdf_reflect (μ α : ℝ) (p : ℝ × ℝ) :
    pdf 0 μ (reflect α p) = pdf (μ * cos α) (-μ * sin α) p := by
  simp only [pdf, reflect_apply, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  conv_lhs => rw [mul_mul_mul_comm, ← exp_add]
  conv_rhs => rw [mul_mul_mul_comm, ← exp_add]
  apply congrArg ((√(2 * π))⁻¹ * (√(2 * π))⁻¹ * ·)
  apply congrArg exp
  linear_combination (-(p.1 ^ 2 + p.2 ^ 2 - μ ^ 2) / 2) * sin_sq_add_cos_sq α

private lemma reflect_integral (μ α : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂joint 0 μ =
      ∫⁻ p, f (reflect α p) ∂joint (μ * cos α) (-μ * sin α) := by
  have hm := (reflect α).continuous_of_finiteDimensional.measurable
  have h := lintegral_map (μ := volume) ((measurable_pdf 0 μ).mul hf) hm
  rw [volume_reflect] at h
  simp only [Pi.mul_apply, pdf_reflect] at h
  rw [joint_integral _ _ hf, joint_integral _ _ (f := fun p => f (reflect α p)) (hf.comp hm)]
  exact h

private def posIntegral (a b : ℝ) (f : ℝ × ℝ → ℝ≥0∞) :=
  ∫⁻ x in Ioi 0, ∫⁻ y, f (x, y) ∂gaussianReal b 1 ∂gaussianReal a 1

private lemma split_integral (a b : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂joint a b = posIntegral a b f +
      posIntegral (-a) b (fun p => f (-p.1, p.2)) := by
  have := nullSingletonClass_gaussianReal (μ := a) (v := 1) one_ne_zero
  unfold joint posIntegral
  have h := setLIntegral_map (μ := gaussianReal a 1) (s := Ioi 0) measurableSet_Ioi
    (f := fun x => ∫⁻ y, f (-x, y) ∂gaussianReal b 1)
    ((hf.lintegral_prod_right' (ν := gaussianReal b 1)).comp measurable_neg)
    (g := fun x : ℝ => -x) measurable_neg
  rw [gaussianReal_map_neg, show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext; simp] at h
  simp only [neg_neg] at h
  rw [lintegral_prod _ hf.aemeasurable, h,
    Measure.restrict_congr_set Iio_ae_eq_Iic, ← compl_Ioi, lintegral_add_compl _ measurableSet_Ioi]

private lemma pos_congr (a b : ℝ) {f g : ℝ × ℝ → ℝ≥0∞}
    (h : ∀ x : ℝ, 0 < x → ∀ y, f (x, y) = g (x, y)) :
    posIntegral a b f = posIntegral a b g :=
  setLIntegral_congr_fun measurableSet_Ioi fun x hx => lintegral_congr (h x hx)

private def wedge (a b k : ℝ) (g : ℝ → ℝ≥0∞) :=
  ∫⁻ x in Ioi 0, gaussianReal b 1 (Ioi (x * k)) * g (x ^ 2) ∂gaussianReal a 1

private lemma wedge_open (a b k : ℝ) (g : ℝ → ℝ≥0∞) :
    posIntegral a b (fun p => if p.1 * k < p.2 then g (p.1 ^ 2) else 0) = wedge a b k g := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  change (∫⁻ y, (Ioi (x * k)).indicator (fun _ => g (x ^ 2)) y ∂gaussianReal b 1) = _
  rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const, mul_comm]

private def rest (α : ℝ) (g : ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  if 0 < p.1 ∧ p.2 < p.1 * tan (t3Beta α) then g ((reflect α p).1 ^ 2) else 0

private lemma measurable_rest (α : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (rest α g) :=
  Measurable.ite (by
    change MeasurableSet ({p : ℝ × ℝ | 0 < p.1} ∩ {p | p.2 < p.1 * tan (t3Beta α)})
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_snd (measurable_fst.mul_const _)))
    (hg.comp ((measurable_fst.comp (reflect α).continuous_of_finiteDimensional.measurable).pow_const
      (2 : ℕ))) measurable_const

private lemma first_region (μ : ℝ) {α : ℝ} (ha : α ∈ Ioo 0 (π / 2))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    posIntegral 0 μ (g ∘ t3Statistic α) = wedge 0 μ (tan (t3Beta α)) g +
      ∫⁻ p, rest α g p ∂joint 0 μ := by
  have := nullSingletonClass_gaussianReal (μ := μ) (v := 1) one_ne_zero
  have hr := measurable_rest α hg
  have hz : posIntegral (-0) μ (fun p => rest α g (-p.1, p.2)) = 0 := by
    unfold posIntegral
    refine (setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi ?_).trans lintegral_zero
    intro x hx
    change 0 < x at hx
    simp [rest, hx.not_gt]
  rw [split_integral _ _ hr, hz, add_zero]
  unfold posIntegral wedge
  rw [← lintegral_add_right _ (hr.lintegral_prod_right' (ν := gaussianReal μ 1))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [measure_congr Ioi_ae_eq_Ici, mul_comm, ← setLIntegral_const,
    ← lintegral_indicator measurableSet_Ici,
    ← lintegral_add_left (measurable_const.indicator measurableSet_Ici)]
  refine lintegral_congr fun y => ?_
  change 0 < x at hx
  rw [Function.comp_apply, stat_pos ha hx]
  by_cases h : x * tan (t3Beta α) ≤ y
  · simp [rest, h, not_lt.mpr h]
  · simp [rest, h, hx, lt_of_not_ge h, reflect_apply]

private lemma rest_reflect {α : ℝ} (ha : α ∈ Ioo 0 (π / 2))
    (g : ℝ → ℝ≥0∞) (u v : ℝ) :
    rest α g (reflect α (u, v)) =
      if -(u * tan α) < v ∧ u * tan (t3Beta α) < v then g (u ^ 2) else 0 := by
  obtain ⟨_, hb, he⟩ := bisector ha
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], ha.2⟩
  have h₁ : 0 < sin α * u + cos α * v ↔ -(u * tan α) < v := by
    rw [tan_eq_sin_div_cos]
    field_simp
    constructor <;> intro h <;> linarith
  have h₂ : (sin α * u + cos α * v) * tan (t3Beta α) - (cos α * u - sin α * v) =
      v - u * tan (t3Beta α) := by
    linear_combination v * hb - u * he
  rw [rest, reflect_twice, reflect_apply]
  have h₃ : cos α * u - sin α * v < (sin α * u + cos α * v) * tan (t3Beta α) ↔
      u * tan (t3Beta α) < v := by rw [← sub_pos, h₂, sub_pos]
  simp only [h₁, h₃]

private lemma other_regions (μ : ℝ) {α : ℝ} (ha : α ∈ Ioo 0 (π / 2))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, rest α g p ∂joint 0 μ =
      wedge (μ * cos α) (-μ * sin α) (tan (t3Beta α)) g +
      wedge (-(μ * cos α)) (-μ * sin α) (tan α) g := by
  have hm : Measurable (fun p => rest α g (reflect α p)) :=
    (measurable_rest α hg).comp (reflect α).continuous_of_finiteDimensional.measurable
  have ht := tan_pos_of_pos_of_lt_pi_div_two ha.1 ha.2
  have hk := (bisector ha).1
  rw [reflect_integral μ α (measurable_rest α hg), split_integral _ _ hm,
    ← wedge_open, ← wedge_open]
  congr 1
  · refine pos_congr _ _ fun x hx y => ?_
    rw [rest_reflect ha]
    have h : x * tan (t3Beta α) < y → -(x * tan α) < y :=
      fun h => lt_trans (neg_neg_of_pos (mul_pos hx ht)) ((mul_pos hx hk).trans h)
    simp only [and_iff_right_of_imp h]
  · refine pos_congr _ _ fun x hx y => ?_
    simp only [rest_reflect ha, neg_mul, neg_neg, neg_sq]
    have h : x * tan α < y → -(x * tan (t3Beta α)) < y :=
      fun h => lt_trans (neg_neg_of_pos (mul_pos hx hk)) ((mul_pos hx ht).trans h)
    simp only [and_iff_left_of_imp h]

private lemma three_regions (μ : ℝ) {α : ℝ} (ha : α ∈ Ioo 0 (π / 2))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (t3Statistic α p) ∂joint 0 μ =
      2 * (wedge 0 μ (tan (t3Beta α)) g +
        (wedge (μ * cos α) (-μ * sin α) (tan (t3Beta α)) g +
          wedge (-(μ * cos α)) (-μ * sin α) (tan α) g)) := by
  have hm : Measurable (fun p => g (t3Statistic α p)) := hg.comp (measurable_stat α)
  rw [split_integral _ _ hm, neg_zero]
  have he : posIntegral 0 μ (fun p => g (t3Statistic α (-p.1, p.2))) =
      posIntegral 0 μ (g ∘ t3Statistic α) :=
    pos_congr _ _ fun x hx y => congrArg g (stat_neg α hx y)
  rw [he, two_mul]
  change posIntegral 0 μ (g ∘ t3Statistic α) + _ = _
  rw [first_region μ ha hg, other_regions μ ha hg]

private def part (a b k z : ℝ) : ℝ :=
  1 / (2 * √(2 * π * z)) * (exp (-(√z - a) ^ 2 / 2) * (1 - erf ((√z * k - b) / √2)))

private lemma part_nonneg (a b k z : ℝ) : 0 ≤ part a b k z :=
  mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (erf_le_one _)))

private lemma measurable_erf : Measurable erf :=
  (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_erf x).continuousAt).measurable

private lemma measurable_part (a b k : ℝ) : Measurable (part a b k) := by
  have := measurable_erf
  unfold part
  fun_prop

private lemma tail_eq (b t : ℝ) :
    gaussianReal b 1 (Ioi t) = ENNReal.ofReal ((1 - erf ((t - b) / √2)) / 2) := by
  have h := gaussianReal_real_Ioi_eq_erf b t one_ne_zero
  simp only [NNReal.coe_one, mul_one] at h
  rw [← h, ofReal_measureReal]

private lemma part_sq (a b k : ℝ) {r : ℝ} (hr : 0 < r) :
    2 * (gaussianPDF a 1 r * gaussianReal b 1 (Ioi (r * k))) =
      ENNReal.ofReal (2 * r) * ENNReal.ofReal (part a b k (r ^ 2)) := by
  rw [tail_eq, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  apply congrArg ENNReal.ofReal
  rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, part,
    sqrt_mul (by positivity : 0 ≤ 2 * π), sqrt_sq hr.le]
  field_simp

private lemma wedge_density (a b k : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    2 * wedge a b k g = ∫⁻ z in Ioi 0, ENNReal.ofReal (part a b k z) * g z := by
  have ht : Measurable (fun x => gaussianReal b 1 (Ioi (x * k))) := by
    simp_rw [tail_eq]
    have := measurable_erf
    fun_prop
  have h : Measurable (fun x => gaussianReal b 1 (Ioi (x * k)) * g (x ^ 2)) :=
    ht.mul (hg.comp (by fun_prop : Measurable (fun x : ℝ => x ^ 2)))
  have hi : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact sq_pos_of_pos (show 0 < r from hr)
    · intro hz
      exact ⟨√z, sqrt_pos.mpr hz, sq_sqrt (le_of_lt hz)⟩
  conv_rhs => rw [← hi]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun r => 2 * r)]
  · rw [wedge, gaussianReal_of_var_ne_zero a one_ne_zero, restrict_withDensity measurableSet_Ioi,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF a 1) h,
      ← lintegral_const_mul' _ _ (by norm_num)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [Pi.mul_apply, abs_of_pos (mul_pos two_pos hr), ← mul_assoc, ← mul_assoc,
      ← mul_assoc, mul_assoc 2 (gaussianPDF a 1 r), part_sq a b k hr]
  · intro r _
    simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi 0)
  · intro r hr s hs e
    exact (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hs)).mp e

private lemma density_parts (μ α : ℝ) {z : ℝ} (hz : 0 < z) :
    t3Density μ α z = part 0 μ (tan (t3Beta α)) z +
      (part (μ * cos α) (-μ * sin α) (tan (t3Beta α)) z +
        part (-(μ * cos α)) (-μ * sin α) (tan α) z) := by
  simp only [t3Density, part, sub_zero, sq_sqrt hz.le, neg_mul, sub_neg_eq_add, mul_add, add_assoc]

/-- For any shift and angle, the formula is nonnegative on the positive half-line. -/
theorem t3Density_nonneg (μ α : ℝ) {z : ℝ} (hz : 0 < z) : 0 ≤ t3Density μ α z := by
  rw [density_parts μ α hz]
  exact add_nonneg (part_nonneg ..) (add_nonneg (part_nonneg ..) (part_nonneg ..))

/-- For any shift and angle, the density formula is measurable in its argument. -/
theorem measurable_t3Density (μ α : ℝ) : Measurable (t3Density μ α) := by
  have := measurable_erf
  unfold t3Density
  fun_prop

private lemma density_integral (μ : ℝ) {α : ℝ} (ha : α ∈ Ioo 0 (π / 2))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g (t3Statistic α p) ∂joint 0 μ =
      ∫⁻ z in Ioi 0, ENNReal.ofReal (t3Density μ α z) * g z := by
  have hm (a b k : ℝ) : Measurable (fun z => ENNReal.ofReal (part a b k z) * g z) :=
    (measurable_part a b k).ennreal_ofReal.mul hg
  rw [three_regions μ ha hg, mul_add, mul_add, wedge_density _ _ _ hg, wedge_density _ _ _ hg,
    wedge_density _ _ _ hg, ← lintegral_add_left (hm (μ * cos α) _ _),
    ← lintegral_add_left (hm 0 _ _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  rw [density_parts μ α hz, ENNReal.ofReal_add (part_nonneg ..)
    (add_nonneg (part_nonneg ..) (part_nonneg ..)),
    ENNReal.ofReal_add (part_nonneg ..) (part_nonneg ..), add_mul, add_mul]

/-- The T3 statistic of independent Gaussian coordinates with means `0` and `μ` and
unit variances has density `t3Density μ α` on the positive half-line for every acute `α`. -/
theorem t3_map_eq (μ : ℝ) {α : ℝ} (ha : α ∈ Ioo 0 (π / 2)) :
    ((gaussianReal 0 1).prod (gaussianReal μ 1)).map (t3Statistic α) =
      (volume.restrict (Ioi 0)).withDensity (fun z => ENNReal.ofReal (t3Density μ α z)) := by
  ext s hs
  have hg : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  change (joint 0 μ).map (t3Statistic α) s = _
  rw [← lintegral_indicator_one hs, lintegral_map hg (measurable_stat α),
    density_integral μ ha hg, withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  by_cases h : z ∈ s <;> simp [h]

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent in
/-- For the three-taxon coalescent with branch length `t ≥ 0`, the topologies
`c|ab`, `b|ca`, and `a|bc` have probabilities `1 - 2φ/3`, `φ/3`, and `φ/3`, respectively.
At this true point, the T3 approximation for independent unit-variance Gaussian
coordinates with means zero and `μ` has density `t3Density μ (t3Angle φ)` on `(0, ∞)`.

The probability space, measurability and independence of the trees specify the sample.
Only the marginal probabilities enter the true point, and the Gaussian approximation
uses the sample size and branch length alone.

Source: Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near
singularities and boundaries", Electronic Journal of Statistics 13 (2019), 2150–2193,
<https://doi.org/10.1214/19-ejs1576>. Published version of arXiv:1806.08458, cited next;
locators there refer to the arXiv version. (not read; unverified)

Source: Jonathan D. Mitchell, Elizabeth S. Allman, John A. Rhodes, "Hypothesis testing near
singularities and boundaries", arXiv (2018). Examples (Models T1 and T3), Section 4,
Proposition 4.2. <https://doi.org/10.48550/arXiv.1806.08458> (not read; unverified) -/
theorem t3_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (_hP : IsProbabilityMeasure P)
    {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {X : Fin n → Ω → Fin 3}
    (_hX : ∀ i, Measurable (X i)) (_hInd : iIndepFun X P)
    (hp : ∀ i j, P.real {ω | X i ω = j} =
      geneTreeProb (triple t) (· = tripleTree (![{0, 1}, {0, 2}, {1, 2}] j)))
    {Z Y : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) Q)
    (hY : HasLaw Y (gaussianReal
      (√(2 * n : ℝ) * (1 - exp (-t)) / √(exp (-t) * (3 - 2 * exp (-t)))) 1) Q)
    (h : IndepFun Z Y Q) :
    let φ := exp (-t)
    let μ := √(2 * n : ℝ) * (1 - φ) / √(φ * (3 - 2 * φ))
    φ ∈ Ioc 0 1 ∧ (∀ i j, P.real {ω | X i ω = j} = if j = 0 then 1 - 2 / 3 * φ else φ / 3) ∧
      HasLaw (fun ω => t3Statistic (t3Angle φ) (Z ω, Y ω))
        ((volume.restrict (Ioi 0)).withDensity
          (fun z => ENNReal.ofReal (t3Density μ (t3Angle φ) z))) Q := by
  intro φ μ
  have hu : φ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  refine ⟨⟨exp_pos _, hu⟩, ?_, ?_⟩
  · intro i j
    rw [hp i j]
    fin_cases j
    · exact geneTreeProb_triple_matching t
    · exact (geneTreeProb_triple_cherry_02 t).trans (by ring : 1 / 3 * exp (-t) = exp (-t) / 3)
    · exact (geneTreeProb_triple_cherry_12 t).trans (by ring : 1 / 3 * exp (-t) = exp (-t) / 3)
  · have ha : t3Angle φ ∈ Ioo 0 (π / 2) := by
      have : 0 < 3 - 2 * φ := by linarith
      exact ⟨arctan_pos.mpr (by positivity), arctan_lt_pi_div_two _⟩
    rw [← t3_map_eq μ ha]
    exact HasLaw.comp (Y := t3Statistic (t3Angle φ))
      ⟨(measurable_stat _).aemeasurable, rfl⟩ (h.hasLaw_prod hZ hY)

end Domains.Biology.Phylogenetics.SpeciesTree
