/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSReverse.Contraction
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The boundary comparison by regularized distance cutoffs
-/

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped ContDiff Topology ProbabilityTheory ENNReal

namespace MathlibExt.Probability.KLS.Reverse

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] {c : ℝ}
  {A : Set (EuclideanSpace ℝ (Fin n))}

open scoped Convolution NNReal

private theorem exists_cutoff (hA : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ f : E → ℝ, Test f ∧ (∀ x ∈ A, f x = 1) ∧ (∀ x ∉ cthickening r A, f x = 0) ∧
      ∀ x, ‖fderiv ℝ f x‖ ≤ (49 * r / 50)⁻¹ := by
  let a := r / 100
  have ha : 0 < a := by unfold a; positivity
  let L : ℝ≥0 := ⟨(49 * r / 50)⁻¹, by positivity⟩
  let u (x : E) := (r - a - infDist x A) * L
  let g (x : E) := min (max (u x) 0) 1
  have hL : LipschitzWith L u := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have he := (lipschitz_infDist_pt A).dist_le_mul y x
    rw [NNReal.coe_one, one_mul, dist_comm y x, Real.dist_eq] at he
    rw [Real.dist_eq]
    unfold u
    rw [← sub_mul, sub_sub_sub_cancel_left, abs_mul, abs_of_nonneg L.coe_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_left he L.coe_nonneg
  have hg : LipschitzWith L g := (hL.max_const 0).min_const 1
  have hg₀ (x) : 0 ≤ g x := le_min (le_max_right _ _) zero_le_one
  have hg₁ (x) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hg₀ x)]
    exact min_le_right _ _
  have hleft (x) (hx : infDist x A ≤ a) : g x = 1 := by
    refine min_eq_right ((show 1 ≤ u x from ?_).trans (le_max_left _ _))
    change 1 ≤ (r - a - infDist x A) * (49 * r / 50)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    unfold a at *
    linarith
  have hright (x) (hx : r - a ≤ infDist x A) : g x = 0 := by
    have h : u x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) L.coe_nonneg
    simp [g, max_eq_right h]
  let φ : ContDiffBump (0 : E) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let f := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hc : ContDiff ℝ ∞ f := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed (hg.continuous.locallyIntegrable (μ := volume))
  have hfi (x : E) : Integrable (fun y => φ.normed volume y * g (x - y)) volume :=
    φ.integrable_normed.mul_bdd (g := fun y => g (x - y))
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => hg₁ (x - y))
  have hlip : LipschitzWith L f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [f, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.dist_eq]
    rw [← integral_sub (hfi x) (hfi y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((φ.integrable_normed (μ := volume)).mul_const ((L : ℝ) * dist x y))
      (ae_of_all _ fun z => ?_)).trans_eq ?_
    · have hz := hg.dist_le_mul (x - z) (y - z)
      rw [dist_sub_right, Real.dist_eq] at hz
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hz (φ.nonneg_normed _)
    · rw [integral_mul_const, φ.integral_normed, one_mul]
  have hb (x) : ‖fderiv ℝ f x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hlip
  have hI (x) : f x ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun z => mul_nonneg (φ.nonneg_normed _) (hg₀ _), ?_⟩
    exact (le_abs_self _).trans (norm_mollify_le φ hg₁ x)
  refine ⟨f, ⟨hc.of_le (by simp), hI, L, hb⟩, ?_, ?_, hb⟩
  · intro x hx
    have he : g x = 1 := hleft x (by rw [infDist_zero_of_mem hx]; exact ha.le)
    refine Eq.trans (ContDiffBump.normed_convolution_eq_right (φ := φ) (g := g)
      (μ := volume) (x₀ := x) ?_) he
    intro y hy
    exact (hleft y ((infDist_le_dist_of_mem hx).trans (mem_ball.mp hy).le)).trans he.symm
  · intro x hx
    have hxr : r < infDist x A := lt_of_not_ge fun h => hx
      (mem_cthickening_iff.mpr ((ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hA) hr.le).mpr h))
    have he : g x = 0 := hright x (by linarith)
    refine Eq.trans (ContDiffBump.normed_convolution_eq_right (φ := φ) (g := g)
      (μ := volume) (x₀ := x) ?_) he
    intro y hy
    have hd : dist y x < a := mem_ball.mp hy
    have hxy := (lipschitz_infDist_pt A).dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm x y] at hxy
    exact (hright y (by linarith [(abs_le.mp hxy).2])).trans he.symm

private theorem layer_estimate (hμ : Prior μ) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) (hA : MeasurableSet A)
    (hne : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    (μ.real A - μ.real (cthickening r A) ^ 2) / 2 ≤
      √(c / 2) * ((49 * r / 50)⁻¹ * (μ.real (cthickening r A) - μ.real A)) := by
  classical
  obtain ⟨f, hf, hOn, hOff, hDf⟩ := exists_cutoff hne hr
  let B := cthickening r A
  have hB : MeasurableSet B := isClosed_cthickening.measurableSet
  have hAB : A ⊆ B := self_subset_cthickening A
  have hf₀ (x) := (hf.2.1 x).1
  have hf₁ (x) := (hf.2.1 x).2
  have h₂ : μ.real A ≤ ∫ x, f x ^ 2 ∂μ := by
    rw [← integral_indicator_one hA]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hA) (hf.memLp μ).integrable_sq ?_
    intro x
    by_cases hx : x ∈ A
    · simp [hx, hOn x hx]
    · simp [hx, sq_nonneg]
  have h₁ : (∫ x, f x ∂μ) ≤ μ.real B := by
    rw [← integral_indicator_one hB]
    refine integral_mono ((hf.memLp μ).integrable (by norm_num))
      ((integrable_const (1 : ℝ)).indicator hB) ?_
    intro x
    by_cases hx : x ∈ B
    · simpa [hx] using hf₁ x
    · simp [hx, hOff x hx]
  have hvar : μ.real A - μ.real B ^ 2 ≤ Var[f; μ] := by
    rw [variance_eq_sub (hf.memLp μ)]
    exact sub_le_sub h₂ (pow_le_pow_left₀ (integral_nonneg hf₀) h₁ 2)
  have he : (∫ x, ‖fderiv ℝ f x‖ ∂μ) ≤ (49 * r / 50)⁻¹ * (μ.real B - μ.real A) := by
    rw [← measureReal_sdiff hAB hA, mul_comm, ← smul_eq_mul,
      ← integral_indicator_const _ (hB.diff hA)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_const _).indicator (hB.diff hA)) (ae_of_all _ fun x => ?_)
    by_cases ha : x ∈ A
    · have hm : IsLocalMax f x := .of_forall fun z => by rw [hOn x ha]; exact hf₁ z
      simp [ha, hm.fderiv_eq_zero]
    by_cases hb : x ∈ B
    · rw [indicator_of_mem (show x ∈ B \ A from ⟨hb, ha⟩)]
      exact hDf x
    · have hm : IsLocalMin f x := .of_forall fun z => by rw [hOff x hb]; exact hf₀ z
      simp [hb, hm.fderiv_eq_zero]
  exact (div_le_div_of_nonneg_right hvar (by norm_num : (0 : ℝ) ≤ 2)).trans
    ((variance_le_gradient hμ hf hc hp).trans (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)))

private theorem layer_arithmetic {p q r c : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hc : 0 < c) (hr : 0 < r) (hr' : r < √c / 100)
    (h : (p - q ^ 2) / 2 ≤ √(c / 2) * ((49 * r / 50)⁻¹ * (q - p))) :
    min p (1 - p) / (3 * √c) ≤ (q - p) / r := by
  have hm : min p (1 - p) ≤ 2 * (p - p ^ 2) := by
    rcases le_total p (1 - p) with h' | h'
    · rw [min_eq_left h']; nlinarith
    · rw [min_eq_right h']; nlinarith
  have hi : q ^ 2 - p ^ 2 ≤ 2 * (q - p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (show 0 ≤ 2 - (p + q) by linarith)]
  have hs : 100 * √(c / 2) ≤ 71 * √c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hc.le]
    linarith
  have hk : 4 * r + 200 / 49 * √(c / 2) ≤ 3 * √c := by linarith
  have ht : 49 * r * (p - q ^ 2) ≤ 100 * √(c / 2) * (q - p) := by
    field_simp at h
    linarith
  rw [div_le_div_iff₀ (by positivity) hr]
  linarith [mul_le_mul_of_nonneg_right hm hr.le, mul_le_mul_of_nonneg_left hi hr.le,
    mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hpq)]

private theorem boundary_estimate (hμ : Prior μ) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) (hA : MeasurableSet A)
    (hpos : 0 < μ A) :
    ENNReal.ofReal (min (μ.real A) (1 - μ.real A) / (3 * √c)) ≤ outerMinkowskiBoundary μ A := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hsmall := eventually_lt_nhds (show 0 < √c / 100 by positivity)
  filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with r hr hr'
  have hr₀ : 0 < r := hr
  have h := layer_estimate hμ hc hp hA (nonempty_of_measure_ne_zero hpos.ne') hr₀
  rw [← ofReal_measureReal (μ := μ) (s := A),
    ← ofReal_measureReal (μ := μ) (s := cthickening r A),
    ← ENNReal.ofReal_sub _ measureReal_nonneg, ← ENNReal.ofReal_div_of_pos hr₀]
  exact ENNReal.ofReal_le_ofReal (layer_arithmetic measureReal_nonneg
    (measureReal_mono (self_subset_cthickening A)) measureReal_le_one hc hr₀ hr' h)

/-- A positive real smooth Poincaré bound `c` for a probability measure with log-concave
Lebesgue density gives an inverse Cheeger bound of `3√c`. -/
public theorem inverseCheeger_le (hμ : Prior μ) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) :
    inverseCheegerConstant μ ≤ ENNReal.ofReal (3 * √c) := by
  rw [inverseCheegerConstant, ENNReal.inv_le_iff_inv_le]
  apply le_sInf
  rintro v ⟨A, hA, hpos, hlt, rfl⟩
  have hn : 0 < min (μ A) (1 - μ A) := lt_min hpos (tsub_pos_of_lt hlt)
  have ht := ne_top_of_le_ne_top (measure_ne_top μ A) (min_le_left (μ A) (1 - μ A))
  rw [ENNReal.le_div_iff_mul_le (.inl hn.ne') (.inl ht)]
  refine le_trans ?_ (boundary_estimate hμ hc hp hA hpos)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_min,
    ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal,
    div_eq_mul_inv (min _ _), mul_comm]

end MathlibExt.Probability.KLS.Reverse
