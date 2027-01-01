/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellMoments
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-!
# Variance under a quadratic midpoint inequality

Test the midpoint inequality on the two opposite exponential tilts of a function. At small
scales only chords of length proportional to the tilt parameter can contribute. A local
maximum of the derivative norm along such chords therefore gives the sharp gradient energy.
-/

open MeasureTheory ProbabilityTheory Set Filter Real Metric
open scoped Topology ContDiff ProbabilityTheory
open MathlibExt.Probability.ThinShell

namespace MathlibExt.Probability.KLS.Reverse

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {h L : ℝ}

private theorem tilt_lower_bound (hf : MemLp f 2 μ) (s : ℝ)
    (hi : ∀ t : ℝ, Integrable (fun x => exp (t * f x)) μ) :
    1 + s ^ 2 * Var[f; μ] ≤
      (∫ x, exp (s * f x) ∂μ) * ∫ x, exp (-(s * f x)) ∂μ := by
  let m := ∫ x, f x ∂μ
  let u (x : E) := s * (f x - m)
  have hu : MemLp u 2 μ := (hf.sub (memLp_const m)).const_mul s
  have hz : ∫ x, u x ∂μ = 0 := by
    rw [show u = fun x => s * (f x - m) from rfl, integral_const_mul,
      integral_sub (hf.integrable (by norm_num)) (integrable_const _)]
    simp [m]
  have he (t : ℝ) : Integrable (fun x => exp (t * (f x - m))) μ ∧
      (∫ x, exp (t * (f x - m)) ∂μ) = (∫ x, exp (t * f x) ∂μ) * exp (-(t * m)) := by
    simp_rw [mul_sub, sub_eq_add_neg, exp_add]
    exact ⟨(hi t).mul_const _, integral_mul_const _ _⟩
  have h₁ := (he s).1
  have h₂ : Integrable (fun x => exp (-u x)) μ := by
    simpa only [neg_mul, u] using (he (-s)).1
  have he₁ : 1 ≤ ∫ x, exp (u x) ∂μ := by
    have h := integral_mono ((hu.integrable (by norm_num)).add (integrable_const 1)) h₁
      (fun x => add_one_le_exp (u x))
    simpa [integral_add (hu.integrable (by norm_num)) (integrable_const (1 : ℝ)), hz] using h
  have he₂ : 1 ≤ ∫ x, exp (-u x) ∂μ := by
    have h := integral_mono ((hu.integrable (by norm_num)).neg.add (integrable_const 1)) h₂
      (fun x => add_one_le_exp (-u x))
    have hneg : Integrable (fun x => -u x) μ := (hu.integrable (by norm_num)).neg
    simpa [integral_add hneg (integrable_const (1 : ℝ)), integral_neg, hz] using h
  have hc (x : ℝ) : x ^ 2 + 2 ≤ exp x + exp (-x) := by
    have hs : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
      rcases le_total 0 (x / 2) with hp | hp
      · exact pow_le_pow_left₀ hp (self_le_sinh_iff.mpr hp) 2
      · nlinarith [sinh_le_self_iff.mpr hp]
    have hh := cosh_two_mul (x / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, cosh_eq x, cosh_sq] at hh
    linarith
  have hsum := integral_mono (hu.integrable_sq.add (integrable_const 2)) (h₁.add h₂)
    (fun x => hc (u x))
  simp only [Pi.add_apply] at hsum
  rw [integral_add hu.integrable_sq (integrable_const 2), integral_const, probReal_univ, one_smul,
    integral_add h₁ h₂] at hsum
  have hv : (∫ x, u x ^ 2 ∂μ) = s ^ 2 * Var[f; μ] := by
    simp only [u, mul_pow, integral_const_mul, variance_eq_integral hf.aemeasurable, m]
  have hprod : (∫ x, exp (u x) ∂μ) * (∫ x, exp (-u x) ∂μ) =
      (∫ x, exp (s * f x) ∂μ) * ∫ x, exp (-(s * f x)) ∂μ := by
    have en := (he (-s)).2
    simp only [neg_mul, neg_neg] at en
    unfold u
    rw [(he s).2, en, mul_mul_mul_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [← hprod]
  change (∫ x, u x ^ 2 ∂μ) + 2 ≤ (∫ x, exp (u x) ∂μ) + ∫ x, exp (-u x) ∂μ at hsum
  linarith [mul_nonneg (sub_nonneg.mpr he₁) (sub_nonneg.mpr he₂)]

private theorem tilt_upper_bound (hm : MidpointBound μ h⁻¹) (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (hi : ∀ t : ℝ, Integrable (fun x => exp (t * f x)) μ)
    (hL : 0 < L) (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ L) {s : ℝ} (hs : 0 < s)
    {B : E → ℝ} (hB : Continuous B) (hu : ∀ z, B z ≤ L)
    (hl : ∀ z, ∀ x ∈ closedBall z (4 * h * s * L), ‖fderiv ℝ f x‖ ≤ B z) :
    (∫ x, exp (s * f x) ∂μ) * (∫ x, exp (-(s * f x)) ∂μ) ≤
      1 + s ^ 2 * (h * exp (s ^ 2 * h * L ^ 2) * ∫ z, B z ^ 2 ∂μ) := by
  let Q (z : E) := s ^ 2 * h * B z ^ 2
  let U := s ^ 2 * h * L ^ 2
  let w (z : E) := exp (Q z / 2)
  have hQ₀ (z) : 0 ≤ Q z := by unfold Q; positivity
  have hb₀ (z) : 0 ≤ B z := (norm_nonneg _).trans (hl z z (mem_closedBall_self (by positivity)))
  have hQ (z) : Q z ≤ U := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hb₀ _) (hu _) 2) (by positivity)
  have hw : Continuous w := by unfold w Q; fun_prop
  have hw₂ : MemLp w 2 μ := MemLp.of_bound hw.aestronglyMeasurable (exp (U / 2))
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (by linarith [hQ z]))
  have hxy (x y : E) : exp (s * f x) * exp (-(s * f y)) ≤
      w ((1 / 2 : ℝ) • (x + y)) ^ 2 * exp (h⁻¹ * ‖x - y‖ ^ 2 / 4) := by
    let z := (1 / 2 : ℝ) • (x + y)
    change _ ≤ exp (Q z / 2) ^ 2 * _
    rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    have hdiff : Differentiable ℝ f := hf.differentiable_one
    have hc (S : Set E) (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S)
        (C : ℝ) (hD : ∀ t ∈ S, ‖fderiv ℝ f t‖ ≤ C) :
        s * f x + -(s * f y) ≤ s * (C * ‖x - y‖) := by
      rw [← sub_eq_add_neg, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ hs.le
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact hS.norm_image_sub_le_of_norm_fderiv_le (fun t _ => hdiff t) hD hy hx
    by_cases hd : ‖x - y‖ ≤ 4 * h * s * L
    · have hz : z = midpoint ℝ x y := by simp [z, midpoint_eq_smul_add, invOf_eq_inv]
      have hx : x ∈ closedBall z (4 * h * s * L) := by
        rw [mem_closedBall, hz, dist_left_midpoint, dist_eq_norm, Real.norm_of_nonneg zero_le_two]
        linarith [norm_nonneg (x - y)]
      have hy : y ∈ closedBall z (4 * h * s * L) := by
        rw [mem_closedBall, hz, dist_right_midpoint, dist_eq_norm, Real.norm_of_nonneg zero_le_two]
        linarith [norm_nonneg (x - y)]
      refine (hc _ (convex_closedBall z _) hx hy _ (hl z)).trans ?_
      unfold Q
      field_simp
      nlinarith [sq_nonneg (‖x - y‖ - 2 * h * s * B z)]
    · refine (hc _ convex_univ (mem_univ _) (mem_univ _) L (fun t _ => hb t)).trans ?_
      have ht : s * (L * ‖x - y‖) ≤ h⁻¹ * ‖x - y‖ ^ 2 / 4 := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right (not_le.mp hd).le (norm_nonneg (x - y))]
      linarith [hQ₀ z]
  have hfc := hf.continuous
  have hn : Integrable (fun x => exp (-(s * f x))) μ := by simpa [neg_mul] using hi (-s)
  have ht := hm (fun x => exp (s * f x)) (fun x => exp (-(s * f x))) w (by fun_prop)
    (by fun_prop) hw (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
    (fun _ => (exp_pos _).le) (hi s) hn (hw₂.integrable (by norm_num)) hxy
  have hsq := variance_nonneg w μ
  rw [variance_eq_sub hw₂] at hsq
  refine ht.trans ((sub_nonneg.mp hsq).trans ?_)
  have hB₂ : MemLp B 2 μ := MemLp.of_bound hB.aestronglyMeasurable L (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb₀ z)]; exact hu z)
  have he (z) : w z ^ 2 ≤ 1 + (s ^ 2 * h * exp U) * B z ^ 2 := by
    unfold w
    rw [sq, ← exp_add, add_halves]
    have ht := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg (Q z)) (exp_pos (Q z)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at ht
    have hi' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hQ z)) (hQ₀ z)
    unfold Q at ht hi' ⊢
    linarith
  have hle := integral_mono hw₂.integrable_sq
    ((integrable_const 1).add (hB₂.integrable_sq.const_mul (s ^ 2 * h * exp U))) he
  simp only [Pi.add_apply] at hle
  rw [integral_add (integrable_const _) (hB₂.integrable_sq.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hle
  simp only [Pi.pow_apply]
  unfold U at hle
  linarith

/-- A quadratic midpoint bound of strength `1/h` for a probability measure gives a Poincaré
inequality with constant `h > 0` for square-integrable C¹ functions with bounded derivative
and all exponential moments. -/
public theorem variance_le_of_midpoint (hm : MidpointBound μ h⁻¹) (hh : 0 < h)
    (hf : ContDiff ℝ 1 f) (hf₂ : MemLp f 2 μ) (hb : ∃ L, ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (hi : ∀ t : ℝ, Integrable (fun x => exp (t * f x)) μ) :
    Var[f; μ] ≤ h * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨M, hM⟩ := hb
  let L := max M 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD (x) : ‖fderiv ℝ f x‖ ≤ L := (hM x).trans (le_max_left _ _)
  let K := closedBall (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  let r (s : ℝ) := 4 * h * s * L
  let F (p : ℝ × E) (v : E) := ‖fderiv ℝ f (p.2 + r p.1 • v)‖
  let B (s : ℝ) (x : E) := sSup (F (s, x) '' K)
  have hd := hf.continuous_fderiv one_ne_zero
  have hcf : Continuous (Function.uncurry F) := by
    exact (hd.comp (show Continuous (fun q : (ℝ × E) × E => q.1.2 + r q.1.1 • q.2) by
      unfold r; fun_prop)).norm
  have hc := hK.continuous_sSup (f := F) hcf
  have hc' (s : ℝ) : Continuous (B s) :=
    hc.comp (show Continuous (fun x : E => (s, x)) by fun_prop)
  have hu (s x) : B s x ≤ L := csSup_le (hne.image _) (by rintro _ ⟨v, _, rfl⟩; exact hD _)
  have hl' (s x) (v : E) (hv : v ∈ K) : F (s, x) v ≤ B s x :=
    le_csSup ⟨L, by rintro _ ⟨w, _, rfl⟩; exact hD _⟩ (mem_image_of_mem _ hv)
  have hl (s x) : 0 ≤ B s x := (norm_nonneg _).trans (hl' s x 0 (mem_closedBall_self zero_le_one))
  have hzero (x) : B 0 x = ‖fderiv ℝ f x‖ := by
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨v, _, rfl⟩
      simp [F, r]
    · simpa [F, r] using hl' 0 x 0 (mem_closedBall_self zero_le_one)
  have ht : Tendsto (fun s => ∫ x, B s x ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => L ^ 2)
      (.of_forall fun s => ((hc' s).pow 2).aestronglyMeasurable) (.of_forall fun s => ?_)
      (integrable_const _) (ae_of_all _ fun x => ?_)
    · exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hl _ _) (hu _ _) 2
    · rw [← hzero x]
      have hu := hc.comp (show Continuous (fun s : ℝ => (s, x)) by fun_prop)
      exact (hu.pow 2).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have he : Tendsto (fun s : ℝ => h * exp (s ^ 2 * h * L ^ 2)) (𝓝[>] 0) (𝓝 h) := by
    have hcst : Continuous (fun s : ℝ => h * exp (s ^ 2 * h * L ^ 2)) := by fun_prop
    simpa using hcst.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  refine ge_of_tendsto (he.mul ht) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hr : 0 < r s := by unfold r; positivity
  have hlocal (z : E) (x : E) (hx : x ∈ closedBall z (4 * h * s * L)) :
      ‖fderiv ℝ f x‖ ≤ B s z := by
    have hv : (r s)⁻¹ • (x - z) ∈ K := by
      rw [show K = closedBall (0 : E) 1 from rfl, mem_closedBall, dist_zero_right,
        norm_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
      exact (dist_eq_norm x z) ▸ mem_closedBall.mp hx
    simpa only [F, smul_inv_smul₀ hr.ne', add_sub_cancel] using hl' s z _ hv
  have ha := (tilt_lower_bound hf₂ s hi).trans
    (tilt_upper_bound hm hh hf hi hL hD hs' (hc' s) (hu s) hlocal)
  exact le_of_mul_le_mul_left (le_of_add_le_add_left ha) (sq_pos_of_pos hs')

end MathlibExt.Probability.KLS.Reverse
