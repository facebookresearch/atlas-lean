/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.Substitution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open Set MeasureTheory Filter Metric MathlibExt.Substitution
open scoped ENNReal NNReal Topology

namespace SubstitutionTest

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev absLip : LipschitzWith 1 (abs : ℝ → ℝ) := lipschitzWith_one_norm
private abbrev absolute := absLip.compLp (by simp) (p := p) (μ := μ)

-- The modulus has slope one on every ball, however small or far from zero.
example (hp : p ≠ ∞) (ha : IsAtomless μ) (u : Lp ℝ p μ) {r : ℝ} (hr : 0 < r) (K : ℝ≥0) :
    LipschitzOnWith K absolute (ball u r) ↔ 1 ≤ K := by
  rw [ball_lipschitz_iff hp ha _ _ (absLip.coeFn_compLp (by simp)) u hr K]; constructor
  · intro h; simpa [Real.dist_eq] using h.dist_le_mul 1 0
  · exact absLip.weaken

-- Even an everywhere smooth scalar function with bounded derivative can give a nowhere
-- Fréchet differentiable substitution, while its induced map is globally one-Lipschitz.
example (hp : p ≠ ∞) (ha : IsAtomless μ) : Differentiable ℝ Real.sin ∧
    ∃ F : Lp ℝ p μ → Lp ℝ p μ, LipschitzWith 1 F ∧
      (∀ v, ∀ᵐ x ∂μ, F v x = Real.sin (v x)) ∧ ∀ u, ¬ DifferentiableAt ℝ F u := by
  let h := Real.lipschitzWith_sin
  refine ⟨Real.differentiable_sin, h.compLp Real.sin_zero, h.lipschitzWith_compLp _,
    h.coeFn_compLp _, fun u hu ↦ ?_⟩
  obtain ⟨a, b, eq⟩ := (differentiableAt_iff_affine hp ha _ Real.sin
    (h.coeFn_compLp Real.sin_zero) u).mp hu
  have z := eq 0; have π := eq Real.pi; have half := eq (Real.pi/2)
  rw [Real.sin_pi] at π; rw [Real.sin_pi_div_two] at half; simp at z; nlinarith

-- Each indicator direction sees the ordinary sine derivative at zero. For finite $p$ on a
-- nonzero atomless measure space, the preceding example rules out a full Fréchet derivative.
example {s : Set α} (hs : MeasurableSet s) :
    let e : Lp ℝ p μ := indicatorConstLp p hs (measure_ne_top μ s) 1
    HasDerivAt (fun t : ℝ ↦ Real.lipschitzWith_sin.compLp Real.sin_zero (t • e)) e 0 := by
  intro e
  have eq : (fun t : ℝ ↦ Real.lipschitzWith_sin.compLp Real.sin_zero (t • e)) =
      fun t : ℝ ↦ Real.sin t • e := by
    funext t; apply Lp.ext
    filter_upwards [Real.lipschitzWith_sin.coeFn_compLp Real.sin_zero (t • e),
      Lp.coeFn_smul t e, Lp.coeFn_smul (Real.sin t) e,
      (indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := measure_ne_top μ s) (c := (1:ℝ)))]
      with x hc ht hr he
    change _ = Real.sin ((t • e) x) at hc
    change (t • e) x = t * e x at ht
    change (Real.sin t • e) x = Real.sin t * e x at hr
    change e x = s.indicator (fun _ ↦ (1:ℝ)) x at he
    rw [hc, ht, hr, he]; by_cases hx : x ∈ s <;> simp [hx]
  rw [eq]; simpa using (Real.hasDerivAt_sin 0).smul_const e

-- Adding a nonzero constant is allowed: this affine substitution does not fix zero.
example (hp : p ≠ ∞) (ha : IsAtomless μ) (F : Lp ℝ p μ → Lp ℝ p μ)
    (hF : ∀ v, ∀ᵐ x ∂μ, F v x = 3 * v x + 2) : Differentiable ℝ F := fun u ↦
  (differentiableAt_iff_affine hp ha F (fun t ↦ 3*t+2) hF u).mpr ⟨3, 2, fun _ ↦ rfl⟩

-- At exponent infinity the modulus agrees with the identity on an entire ball about one.
-- This contrasts with every finite exponent, even at the same strictly positive input.
example : DifferentiableAt ℝ (absolute (p := ∞) (μ := μ)) (Lp.const ∞ μ 1) := by
  let one : Lp ℝ ∞ μ := Lp.const ∞ μ 1
  apply differentiableAt_id.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds one (by norm_num : (0 : ℝ) < 1)] with v hv
  apply Lp.ext
  have lim : ‖v - one‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hv
  have bound := ae_le_lpNorm_exponent_top (Lp.memLp (v - one))
  rw [← toReal_eLpNorm, ← Lp.norm_def] at bound
  filter_upwards [bound, Lp.coeFn_sub v one, Lp.coeFn_const ∞ μ (1:ℝ),
    absLip.coeFn_compLp (by simp) v] with x hx hs hc hm
  change (v - one) x = v x - one x at hs
  change one x = 1 at hc
  change absolute v x = v x; rw [hm]; change |v x| = v x
  rw [hs, hc, Real.norm_eq_abs] at hx
  apply abs_of_nonneg; linarith [(abs_le.mp hx).1]

-- An atom also breaks rigidity: in L¹ of a unit point mass the modulus is differentiable
-- at the constant one, despite the exponent being finite and its scalar law nonaffine.
example (a : ℝ) : DifferentiableAt ℝ (absolute (p := 1) (μ := Measure.dirac a))
    (Lp.const 1 (Measure.dirac a) 1) := by
  let ν := Measure.dirac a
  let one : Lp ℝ 1 ν := Lp.const 1 ν 1
  have eval (v : Lp ℝ 1 ν) : v = Lp.const 1 ν (v a) := by
    apply Lp.ext; filter_upwards [Lp.coeFn_const 1 ν (v a),
      (show ∀ᵐ x ∂ν, x = a by simp [ν, ae_dirac_eq])] with x hc hx
    subst x; exact hc.symm
  apply differentiableAt_id.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds one (by norm_num : (0 : ℝ) < 1)] with v hv
  have H : ‖v - one‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hv
  rw [eval v] at H
  change ‖Lp.const 1 ν (v a) - Lp.const 1 ν 1‖ < 1 at H
  rw [← map_sub, Lp.norm_const _ _ _ one_ne_zero] at H
  have pos : 0 ≤ v a := by simp [ν, Real.norm_eq_abs] at H; linarith [(abs_lt.mp H).1]
  apply Lp.ext
  filter_upwards [absLip.coeFn_compLp (by simp) v,
    (show ∀ᵐ x ∂ν, x = a by simp [ν, ae_dirac_eq])] with x hc hx
  subst x; exact hc.trans (abs_of_nonneg pos)

private def smooth (c x : ℝ) := Real.sqrt (x^2 + c^2) - c
private lemma smooth_lip (c : ℝ) : LipschitzWith 1 (smooth c) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  have h := abs_norm_sub_norm_le ((x:ℂ) + c*Complex.I) ((y:ℂ) + c*Complex.I)
  simpa [smooth, Real.dist_eq, ← Complex.norm_add_mul_I, ← Complex.ofReal_sub] using h
private lemma smooth_zero {c : ℝ} (hc : 0 ≤ c) : smooth c 0 = 0 := by simp [smooth, Real.sqrt_sq hc]
private lemma smooth_nonaffine {c : ℝ} (hc : 0 < c) : ¬ ∃ a b : ℝ, ∀ t, smooth c t = a*t+b := by
  rintro ⟨a, b, eq⟩
  have z := eq 0; rw [smooth_zero hc.le] at z; simp at z
  have e := eq 1; have e' := eq (-1); simp [smooth, z.symm] at e e'
  have h := Real.sq_sqrt (show 0 ≤ 1+c^2 by positivity)
  nlinarith

-- Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.1, p. 243. Smooth scalar roundings
-- converge uniformly to the modulus. Despite their smoothness, *each* associated Lp map
-- already fails to be differentiable everywhere, not just the limiting modulus.
example (hp : p ≠ ∞) (ha : IsAtomless μ) : ∃ g : ℕ → ℝ → ℝ,
    TendstoUniformly g abs atTop ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧
    ∀ n, Differentiable ℝ (g n) ∧ ∃ F : Lp ℝ p μ → Lp ℝ p μ,
      (∀ v, ∀ᵐ x ∂μ, F v x = g n (v x)) ∧ LipschitzWith 1 F ∧ ∀ u, ¬ DifferentiableAt ℝ F u := by
  let c (n : ℕ) : ℝ := 1 / (n+1)
  have pos n : 0 < c n := by dsimp [c]; positivity
  refine ⟨fun n ↦ smooth (c n), ?_, not_differentiableAt_abs_zero, fun n ↦ ?_⟩
  · apply Metric.tendstoUniformly_iff.mpr; intro ε he
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const he]
      with n hn; intro x
    have h1 : |x| ≤ Real.sqrt (x^2 + (c n)^2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c n)])
    have h2 : Real.sqrt (x^2 + (c n)^2) ≤ |x| + c n := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) (pos n).le]⟩
    change c n < ε at hn
    change abs (|x| - (Real.sqrt (x^2 + (c n)^2) - c n)) < ε
    rw [abs_lt]; constructor <;> linarith
  · have z := smooth_zero (pos n).le
    refine ⟨fun x ↦ ?_, (smooth_lip _).compLp z, (smooth_lip _).coeFn_compLp z,
      (smooth_lip _).lipschitzWith_compLp z, fun u hu ↦ smooth_nonaffine (pos n)
        ((differentiableAt_iff_affine hp ha _ _ ((smooth_lip _).coeFn_compLp z) u).mp hu)⟩
    unfold smooth; apply DifferentiableAt.sub_const
    exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ x^2 + (c n)^2) x).sqrt (by positivity)

end

end SubstitutionTest
