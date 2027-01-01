/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.MellinTail

/-!
# Absolutely convergent integrals on the real tail

For real functions integrable against `x^(-s)` on `(1,∞)`, keep absolute convergence with the
value of each integral. For a countable family at the same real exponent with a convergent sum
of integral values, integrate term by term if the integrals of the absolute values are
summable or if each function is nonnegative on the tail.
-/

namespace MetaMathlibExt.Robin

/-- The real function `f` is integrable against `x^(-s)` on `(1,∞)` and its
integral against this weight equals `a`. -/
@[expose] public def HasTailIntegral (f : ℝ → ℝ) (s a : ℝ) : Prop :=
  MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi 1) ∧
  (∫ x in Set.Ioi (1 : ℝ), f x * x ^ (-s)) = a

namespace HasTailIntegral

variable {f g : ℝ → ℝ} {s a b : ℝ}

/-- Suppose `f` has absolutely convergent integral `a` against `x^(-s)` on `(1,∞)`. If `f = g`
on that interval and `a = b`, then `g` has absolutely convergent integral `b` with the same
weight. -/
public theorem congr (hf : HasTailIntegral f s a) (h : Set.EqOn f g (Set.Ioi 1))
    (hab : a = b) : HasTailIntegral g s b := by
  have he : Set.EqOn (fun x => f x * x ^ (-s)) (fun x => g x * x ^ (-s)) (Set.Ioi 1) :=
    fun _ hx => congrArg (· * _) (h hx)
  exact ⟨(MeasureTheory.integrableOn_congr_fun he measurableSet_Ioi).mp hf.1,
    (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi he).symm.trans (hf.2.trans hab)⟩

/-- Addition of two absolutely convergent weighted integrals at the same exponent. -/
public theorem add (hf : HasTailIntegral f s a) (hg : HasTailIntegral g s b) :
    HasTailIntegral (fun x => f x + g x) s (a + b) := by
  simp only [HasTailIntegral, add_mul]
  exact ⟨hf.1.add hg.1, (MeasureTheory.integral_add hf.1 hg.1).trans (congrArg₂ _ hf.2 hg.2)⟩

/-- Subtraction of two absolutely convergent weighted integrals at the same exponent. -/
public theorem sub (hf : HasTailIntegral f s a) (hg : HasTailIntegral g s b) :
    HasTailIntegral (fun x => f x - g x) s (a - b) := by
  simp only [HasTailIntegral, sub_mul]
  exact ⟨hf.1.sub hg.1, (MeasureTheory.integral_sub hf.1 hg.1).trans (congrArg₂ _ hf.2 hg.2)⟩

/-- Multiplication by a real constant commutes with a convergent weighted integral. -/
public theorem scale (hf : HasTailIntegral f s a) (c : ℝ) :
    HasTailIntegral (fun x => c * f x) s (c * a) := by
  simp only [HasTailIntegral, mul_assoc]
  exact ⟨hf.1.const_mul _, by rw [MeasureTheory.integral_const_mul, hf.2]⟩

/-- For a countable family with weighted integrals summing to `a` at `s`, if the weighted
integrals of the absolute values are summable, the sum has weighted integral `a` at `s`. -/
public theorem series {ι : Type} [Countable ι] {F : ι → ℝ → ℝ} {A : ι → ℝ}
    (h : ∀ i, HasTailIntegral (F i) s (A i))
    (hs : Summable fun i => ∫ x in Set.Ioi (1 : ℝ), ‖F i x * x ^ (-s)‖)
    (ha : HasSum A a) : HasTailIntegral (fun x => ∑' i, F i x) s a := by
  let G := fun i x => F i x * x ^ (-s)
  let μ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  have hi : ∀ i, MeasureTheory.Integrable (G i) μ := fun i => (h i).1
  have he : (fun x => (∑' i, F i x) * x ^ (-s)) = (fun x => ∑' i, G i x) := by
    funext x
    exact tsum_mul_right.symm
  unfold HasTailIntegral
  rw [he]
  constructor
  · refine ⟨MeasureTheory.AEStronglyMeasurable.tsum fun i => (hi i).1, ?_⟩
    have heq := ENNReal.ofReal_tsum_of_nonneg
      (fun i => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hs
    refine lt_of_le_of_lt (MeasureTheory.lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm) ?_
    rw [MeasureTheory.lintegral_tsum (fun i => (hi i).aemeasurable.eNorm)]
    simp_rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
    rw [← heq]
    exact ENNReal.ofReal_lt_top
  · exact (MeasureTheory.hasSum_integral_of_summable_integral_norm hi hs).unique
      (ha.congr_fun fun i => (h i).2)

/-- For a countable family nonnegative on `(1,∞)` with weighted integrals summing
to `a` at `s`, the sum has weighted integral `a` at `s`. -/
public theorem nonneg_series {ι : Type} [Countable ι] {F : ι → ℝ → ℝ} {A : ι → ℝ}
    (h : ∀ i, HasTailIntegral (F i) s (A i))
    (hp : ∀ i x, 1 < x → 0 ≤ F i x)
    (ha : HasSum A a) : HasTailIntegral (fun x => ∑' i, F i x) s a := by
  refine series h (ha.summable.congr fun i => ?_) ha
  refine (h i).2.symm.trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_)
  intro x hx
  exact (Real.norm_of_nonneg (mul_nonneg (hp i x hx)
    (Real.rpow_nonneg (zero_le_one.trans hx.le) _))).symm

/-- The real power `x^(-b)` has weighted integral `1/(s+b-1)` for `1 < s+b`. -/
public theorem power (hs : 1 < s + b) :
    HasTailIntegral (fun x => x ^ (-b)) s (1 / (s + b - 1)) := by
  have h : -b + -s < -1 := by linarith
  have he : Set.EqOn (fun x : ℝ => x ^ (-b) * x ^ (-s))
      (fun x => x ^ (-b + -s)) (Set.Ioi 1) :=
    fun _ hx => (Real.rpow_add (zero_lt_one.trans hx) _ _).symm
  refine ⟨(MeasureTheory.integrableOn_congr_fun he measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt h zero_lt_one), ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi he,
    integral_Ioi_rpow_of_lt h zero_lt_one, Real.one_rpow]
  rw [show -b + -s + 1 = -(s + b - 1) by ring, neg_div_neg_eq]

/-- A constant has weighted integral `c/(s-1)` for real `s > 1`. -/
public theorem constant (hs : 1 < s) (c : ℝ) :
    HasTailIntegral (fun _ => c) s (c / (s - 1)) := by
  exact ((power (b := 0) (s := s) (by simpa using hs)).scale c).congr (by intro x _; simp)
    (by simp [div_eq_mul_inv])

/-- The real logarithm has weighted integral `1/(s-1)^2` for `s > 1`. -/
public theorem log (hs : 1 < s) :
    HasTailIntegral Real.log s (1 / (s - 1) ^ 2) := by
  obtain ⟨b, hb, hb'⟩ := exists_between hs
  have hi := (constant hb 1).1
  have hm : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
  have h := hasDerivAt_tailMellin (s := s) hm hi hb'
  have he : tailMellin (fun _ => 1) =ᶠ[nhds (s : ℂ)] fun z => (z - 1)⁻¹ := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show 1 < (s : ℂ).re from hs))] with z hz
    change 1 < z.re at hz
    simp only [tailMellin, Complex.ofReal_one, one_mul]
    rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, Complex.ofReal_one,
      Complex.one_cpow, show -z + 1 = -(z - 1) by ring, neg_div_neg_eq, one_div]
  have hn : (s : ℂ) - 1 ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hs.ne')
  have hd := ((hasDerivAt_id' (s : ℂ)).sub_const 1).inv hn
  have heq := (h.congr_of_eventuallyEq he.symm).unique hd
  rw [tailMellin_real] at heq
  simp only [one_mul, neg_mul, MeasureTheory.integral_neg, Complex.ofReal_neg] at heq
  constructor
  · simpa only [one_mul, neg_mul, ← Pi.neg_def, neg_neg] using (integrable_tail_log hm hi hb').neg
  · apply Complex.ofReal_injective
    push_cast
    linear_combination -heq

end HasTailIntegral
end MetaMathlibExt.Robin
