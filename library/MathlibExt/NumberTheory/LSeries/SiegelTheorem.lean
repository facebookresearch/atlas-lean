/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import MathlibExt.Analysis.Complex.TaylorResidueEstimate
import MathlibExt.NumberTheory.LSeries.DirichletCharacterAbelBounds
import MathlibExt.NumberTheory.PrimeCounting.Uniform.RealExceptionalZero

/-!
# Siegel's theorem

For every `ε > 0` there is `c > 0` such that `L(1, χ) ≥ c * q ^ (-ε)` for every modulus `q ≥ 1` and
every nonprincipal quadratic Dirichlet character `χ` modulo `q`, primitive or not. The proof gives
no value for `c`.
-/

open Complex Filter Metric Set
open scoped ComplexOrder Topology
noncomputable section

namespace DirichletCharacter

section Coefficients

variable {q : ℕ} {χ : DirichletCharacter ℂ q}

private lemma abscissa_zetaMul (χ : DirichletCharacter ℂ q) :
    LSeries.abscissaOfAbsConv χ.zetaMul < (2 : ℝ) :=
  (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1)
    fun _ h ↦ χ.LSeriesSummable_zetaMul h).trans_lt (by exact_mod_cast one_lt_two)

private lemma one_le_zetaMul_two (hχ : χ ^ 2 = 1) : 1 ≤ LSeries χ.zetaMul (2 : ℂ) := by
  have hs : Summable (LSeries.term χ.zetaMul (2 : ℂ)) := χ.LSeriesSummable_zetaMul (by norm_num)
  simpa [LSeries, LSeries.term_def, χ.isMultiplicative_zetaMul.map_one] using
    hs.le_tsum 1 fun n _ ↦ LSeries.term_nonneg (a := χ.zetaMul) (zetaMul_nonneg hχ n) 2

end Coefficients

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

-- The entire function `(s - 1) * ζ(s) * L(s, χ)`.
private def zetaProd (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LFunctionTrivChar₁ 1 s * χ.LFunction s

private lemma zetaProd_one (χ : DirichletCharacter ℂ q) : zetaProd χ 1 = χ.LFunction 1 := by
  simp [zetaProd, LFunctionTrivChar₁]

private lemma differentiable_zetaProd (hχ : χ ≠ 1) : Differentiable ℂ (zetaProd χ) :=
  (differentiable_LFunctionTrivChar₁ 1).mul (differentiable_LFunction hχ)

private lemma zetaProd_eq {s : ℂ} (hs : 1 < s.re) :
    zetaProd χ s = (s - 1) * LSeries χ.zetaMul s := by
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  have h := ArithmeticFunction.LSeries_mul' (f := ArithmeticFunction.zeta)
    (g := toArithmeticFunction (χ ·))
    ((LSeriesSummable_congr _ fun _ ↦ ArithmeticFunction.natCoe_apply).mpr
      (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs))
    ((LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr
      (χ.LSeriesSummable_of_one_lt_re hs))
  simp only [ArithmeticFunction.natCoe_apply] at h
  rw [zetaMul, h, ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
    ← LSeries_congr (fun h ↦ χ.apply_eq_toArithmeticFunction_apply h) s,
    ← χ.LFunction_eq_LSeries hs, zetaProd, LFunctionTrivChar₁, Function.update_of_ne h₁,
    LFunctionTrivChar, LFunction_modOne_eq, mul_assoc]

private lemma differentiable_dslope_zetaProd (hχ : χ ≠ 1) :
    Differentiable ℂ (dslope (zetaProd χ) 1) := by
  rw [← differentiableOn_univ, differentiableOn_dslope Filter.univ_mem]
  exact (differentiable_zetaProd hχ).differentiableOn

-- A bound for the difference quotient of `zetaProd χ` at `1` on the circle of centre `2` and
-- radius `3 / 2`.
private lemma exists_norm_dslope_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} [NeZero n]
    {ψ : DirichletCharacter ℂ n}, ψ ≠ 1 → ∀ s ∈ sphere (2 : ℂ) (3 / 2),
      ‖dslope (zetaProd ψ) 1 s‖ ≤ C * n := by
  obtain ⟨A, hA, h⟩ := exists_norm_regularL_le
  let D := (A * (9 / 2) ^ 2) ^ 2
  have hD : 0 ≤ D := by positivity
  refine ⟨max 1 (4 * D), le_max_left _ _, fun {n} _ ψ hψ s hs ↦ ?_⟩
  have hb {z : ℂ} (hz : 1 / 2 ≤ z.re) (hz' : ‖z‖ ≤ 7 / 2) : ‖zetaProd ψ z‖ ≤ D * n := by
    have h₁ := h (1 : DirichletCharacter ℂ 1) z hz
    have h₂ := h ψ z hz
    rw [regularL_one, Nat.cast_one, mul_one] at h₁
    rw [regularL_of_ne_one hψ] at h₂
    have h₃ : (1 + ‖z‖) ^ 2 ≤ (9 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [zetaProd, norm_mul, show D * n = A * (9 / 2) ^ 2 * (A * n * (9 / 2) ^ 2) by ring]
    exact mul_le_mul (h₁.trans (by gcongr)) (h₂.trans (by gcongr)) (norm_nonneg _) (by positivity)
  rw [mem_sphere, dist_eq] at hs
  have hre := (abs_le.mp ((abs_re_le_norm (s - 2)).trans hs.le)).1
  rw [sub_re, re_ofNat] at hre
  have hs₁ := norm_sub_norm_le s 2
  rw [hs, norm_ofNat] at hs₁
  have hs₂ := norm_sub_norm_le (s - 2) (1 - 2 : ℂ)
  rw [sub_sub_sub_cancel_right, hs] at hs₂
  norm_num at hs₂
  have hne : s ≠ 1 := by rintro rfl; norm_num at hs₂
  rw [dslope_of_ne _ hne, slope_def_field, norm_div, div_le_iff₀ (by linarith)]
  have h₁ := norm_sub_le (zetaProd ψ s) (zetaProd ψ 1)
  have h₂ := hb (z := s) (by linarith) (by linarith)
  have h₃ := hb (z := 1) (by norm_num) (by norm_num)
  have h₄ : 4 * D * n ≤ max 1 (4 * D) * n :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n)
  nlinarith [mul_nonneg hD (Nat.cast_nonneg (α := ℝ) n)]

private lemma iteratedDeriv_inv_sub_one (m : ℕ) :
    iteratedDeriv m (fun s : ℂ ↦ (s - 1)⁻¹) 2 = (-1) ^ m * m.factorial := by
  have h := congrFun (iter_deriv_inv_linear_sub m (1 : ℂ) 1) 2
  norm_num [iteratedDeriv_eq_iterate] at h ⊢
  exact h

-- The Taylor coefficients at `2` of the difference quotient, in the variable `2 - s`, are
-- nonnegative up to the value at `1`.
private lemma coeff_nonneg (hχ : χ ^ 2 = 1) (m : ℕ) :
    0 ≤ (iteratedDeriv m (fun w ↦ dslope (zetaProd χ) 1 (2 - w)) 0).re / m.factorial +
      (χ.LFunction 1).re := by
  have he : dslope (zetaProd χ) 1 =ᶠ[𝓝 2]
      fun s ↦ LSeries χ.zetaMul s - χ.LFunction 1 * (s - 1)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have h₁ : s ≠ 1 := by rintro rfl; exact lt_irrefl _ (hs : (1 : ℝ) < (1 : ℂ).re)
    have h₂ := sub_ne_zero.mpr h₁
    rw [dslope_of_ne _ h₁, slope_def_field, zetaProd_one, zetaProd_eq hs]
    field_simp
  have hL : ContDiffAt ℂ m (LSeries χ.zetaMul) 2 :=
    (LSeries_analyticOnNhd _ _ (by simpa using abscissa_zetaMul χ)).contDiffAt
  have hi : ContDiffAt ℂ m (fun s : ℂ ↦ χ.LFunction 1 * (s - 1)⁻¹) 2 := by
    fun_prop (disch := norm_num)
  have h := (Complex.nonneg_iff.mp (LSeries.iteratedDeriv_alternating (a := χ.zetaMul)
    (zetaMul_nonneg hχ) (abscissa_zetaMul χ) m)).1
  have hm : (0 : ℝ) < m.factorial := by positivity
  have hsq : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hd : iteratedDeriv m (fun w ↦ dslope (zetaProd χ) 1 (2 - w)) 0 =
      (-1) ^ m * iteratedDeriv m (LSeries χ.zetaMul) 2 - χ.LFunction 1 * (m.factorial : ℝ) := by
    rw [iteratedDeriv_comp_const_sub]
    beta_reduce
    rw [sub_zero, he.iteratedDeriv_eq, iteratedDeriv_fun_sub hL hi,
      iteratedDeriv_const_mul_field, iteratedDeriv_inv_sub_one, smul_eq_mul, ofReal_natCast]
    linear_combination -χ.LFunction 1 * m.factorial * hsq
  rw [hd, sub_re, re_mul_ofReal, sub_div, mul_div_cancel_right₀ _ hm.ne', sub_add_cancel]
  exact div_nonneg (by simpa using h) hm.le

-- If `(s - 1) * ζ(s) * L(s, χ)` has nonnegative real part at `1 - v`, then `L(1, χ)` is not small.
private lemma residue_bound (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) {C : ℝ} (hC : 1 ≤ C)
    (hb : ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖dslope (zetaProd χ) 1 s‖ ≤ C) {v : ℝ} (hv : 0 < v)
    (hv' : v ≤ 1 / 4) {N : ℕ} (hN : (1 + v) ^ (N + 1) ≤ 3 / 2)
    (hs : 0 ≤ (zetaProd χ (1 - v : ℝ)).re) :
    (v / 4) ^ N ≤ 12 * C * (χ.LFunction 1).re ^ N := by
  have hd : Differentiable ℂ fun w : ℂ ↦ dslope (zetaProd χ) 1 (2 - w) :=
    (differentiable_dslope_zetaProd hχ).comp (by fun_prop)
  have h := MathlibExt.Analysis.ComplexTaylor.taylor_residue_power_bound
    (f := fun w ↦ dslope (zetaProd χ) 1 (2 - w)) (ρ := (χ.LFunction 1).re) (t := 1 + v)
    (R := 3 / 2) (d := N) (by linarith) (by linarith) hN hC hd.diffContOnCl ?_
    (coeff_nonneg hχ₂) ?_ ?_
  · rw [add_sub_cancel_left] at h
    have hp := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hv.le (by linarith) (by linarith : 2 * (1 + v) ≤ 4)) N
    linarith [mul_le_mul hp (by linarith : 1 / 6 ≤ 1 - (1 + v) / (3 / 2)) (by norm_num)
      (by positivity)]
  · intro w hw
    refine hb _ ?_
    rw [mem_sphere, dist_eq] at hw ⊢
    rwa [sub_sub_cancel_left, norm_neg, ← sub_zero w]
  · have h₁ := (Complex.le_def.mp (one_le_zetaMul_two hχ₂)).1
    have h₂ : dslope (zetaProd χ) 1 (2 - 0) = LSeries χ.zetaMul 2 - χ.LFunction 1 := by
      rw [sub_zero, dslope_of_ne _ (by norm_num), slope_def_field, zetaProd_one,
        zetaProd_eq (by norm_num)]
      norm_num
    rw [h₂, sub_re, sub_add_cancel]
    exact h₁
  · have h₁ : (2 : ℂ) - (1 + v : ℝ) = (1 - v : ℝ) := by push_cast; ring
    have h₂ : ((1 - v : ℝ) : ℂ) ≠ 1 := by
      rw [← ofReal_one, Ne, ofReal_inj]
      linarith
    have h₃ : ((1 - v : ℝ) : ℂ) - 1 = (-v : ℝ) := by push_cast; ring
    rw [h₁, dslope_of_ne _ h₂, slope_def_field, zetaProd_one, h₃, div_ofReal_re, sub_re,
      add_sub_cancel_left, div_neg, ← neg_div, ← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le

-- `L(β, χ)` is positive at a real point `0 < β ≤ 1` with no real zero from `β` to `1`.
private lemma re_LFunction_pos (hχ : χ ≠ 1) (hχ₂ : χ ^ 2 = 1) {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (hz : ∀ x : ℝ, β ≤ x → x < 1 → χ.LFunction x ≠ 0) : 0 < (χ.LFunction β).re := by
  have hc : Continuous fun x : ℝ ↦ (χ.LFunction x).re :=
    continuous_re.comp ((differentiable_LFunction hχ).continuous.comp continuous_ofReal)
  have h₂ : 0 < (χ.LFunction (2 : ℝ)).re := by
    have h := (Complex.le_def.mp (one_le_zetaMul_two hχ₂)).1
    have he := zetaProd_eq (χ := χ) (s := 2) (by norm_num)
    have h₀ := riemannZeta_re_pos_of_one_lt (x := 2) (by norm_num)
    have h₁ := riemannZeta_im_eq_zero_of_one_lt (x := 2) (by norm_num)
    rw [zetaProd, LFunctionTrivChar₁, Function.update_of_ne (by norm_num), LFunctionTrivChar,
      LFunction_modOne_eq, show (2 : ℂ) - 1 = 1 by norm_num, one_mul, one_mul] at he
    rw [ofReal_ofNat] at h₀ h₁ ⊢
    rw [← he, mul_re, h₁, zero_mul, sub_zero, one_re] at h
    exact pos_of_mul_pos_right (one_pos.trans_le h) h₀.le
  by_contra! hle
  obtain ⟨x, hx, h₀⟩ := intermediate_value_Icc (by linarith : β ≤ 2) hc.continuousOn ⟨hle, h₂.le⟩
  have hx₀ : χ.LFunction x = 0 := Complex.ext h₀
    (MathlibExt.NumberTheory.QuadraticLValues.LFunction_im_eq_zero_of_quadratic hχ hχ₂
      (hβ.trans_le hx.1))
  rcases lt_or_ge x 1 with h₁ | h₁
  · exact hz x hx.1 h₁ hx₀
  · exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by simpa using h₁) hx₀

/-- **Siegel's theorem.** For every real `ε > 0` there is a constant `c > 0` such that, for every
modulus `q ≥ 1` and every Dirichlet character `χ` modulo `q` with `χ ≠ 1` and `χ ^ 2 = 1`,
primitive or not, the number `L(1, χ)` is real and `L(1, χ) ≥ c * q ^ (-ε)`; in particular
`L(1, χ) > 0`. The proof gives no value for `c`.

Source, for primitive characters: C. L. Siegel, *Über die Classenzahl quadratischer
Zahlkörper*, Acta Arith. 1 (1935), 83–86. -/
public theorem exists_mul_rpow_le_LFunction_apply_one {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      (χ.LFunction 1).im = 0 ∧ c * (q : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN₀ : 0 < (N : ℝ) := (by positivity : 0 < 2 / ε).trans hN
  have hN₁ : N ≠ 0 := by rintro rfl; simp at hN₀
  rw [div_lt_iff₀ hε] at hN
  -- a radius `r` on which the sign of `(s - 1) * ζ(s)` and the size of the power are controlled
  have hr₁ : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < (LFunctionTrivChar₁ 1 (1 - v : ℝ)).re :=
    (continuous_re.comp ((differentiable_LFunctionTrivChar₁ 1).continuous.comp
      (continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousAt.eventually
        (lt_mem_nhds (by simp [LFunctionTrivChar₁]))
  have hr₂ : ∀ᶠ v in 𝓝 (0 : ℝ), (1 + v) ^ (N + 1) < 3 / 2 :=
    (by fun_prop : Continuous fun v : ℝ ↦ (1 + v) ^ (N + 1)).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hr₁.and hr₂)
  let r := min (δ / 2) (1 / 4)
  have hr : 0 < r := by positivity
  have hr' : r ≤ 1 / 4 := min_le_right _ _
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨a, ha, hgap⟩ := exists_real_zero_gap (half_pos hε)
  obtain ⟨C, hC, hbound⟩ := exists_norm_dslope_le
  let m := min r a
  have hm : 0 < m := lt_min hr ha
  refine ⟨m / 4 / (12 * C), by positivity, fun q _ χ hχ hχ₂ ↦ ⟨?_, ?_⟩⟩
  · simpa using MathlibExt.NumberTheory.QuadraticLValues.LFunction_im_eq_zero_of_quadratic
      hχ hχ₂ one_pos
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hq₀ : (0 : ℝ) < q := by linarith
  -- the distance to `1` of a real zero near `1`, or `r` if there is none
  obtain ⟨v, hv, hvr, hvm, hs⟩ : ∃ v : ℝ, 0 < v ∧ v ≤ r ∧ m * (q : ℝ) ^ (-(ε / 2)) ≤ v ∧
      0 ≤ (zetaProd χ (1 - v : ℝ)).re := by
    by_cases hz : ∃ β : ℝ, 1 - r ≤ β ∧ β < 1 ∧ χ.LFunction β = 0
    · obtain ⟨β, h₁, h₂, h₃⟩ := hz
      refine ⟨1 - β, by linarith, by linarith, ?_, by simp [zetaProd, h₃]⟩
      rw [Real.rpow_neg hq₀.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
      exact (min_le_right _ _).trans (hgap hχ hχ₂ β h₂ h₃)
    · push Not at hz
      refine ⟨r, hr, le_rfl, ?_, ?_⟩
      · exact (mul_le_of_le_one_right hm.le (Real.rpow_le_one_of_one_le_of_nonpos hq
          (by linarith))).trans (min_le_left _ _)
      · have hL := re_LFunction_pos hχ hχ₂ (β := 1 - r) (by linarith) (by linarith) hz
        have hi := MathlibExt.NumberTheory.QuadraticLValues.LFunction_im_eq_zero_of_quadratic
          hχ hχ₂ (x := 1 - r) (by linarith)
        have hb := (hball (y := r) (by simpa [abs_of_pos hr] using hrδ)).1
        rw [zetaProd, mul_re, hi, mul_zero, sub_zero]
        exact mul_nonneg hb.le hL.le
  have hpow := (hball (y := v) (by simpa [abs_of_pos hv] using hvr.trans_lt hrδ)).2
  have key := residue_bound hχ hχ₂ (one_le_mul_of_one_le_of_one_le hC hq) (hbound hχ) hv
    (hvr.trans hr') hpow.le hs
  have hL := re_LFunction_pos hχ hχ₂ one_pos le_rfl fun x h h' ↦ absurd h h'.not_ge
  rw [ofReal_one] at hL
  have hP : ((q : ℝ) ^ (-(ε / 2))) ^ N ≤ (q : ℝ)⁻¹ := by
    rw [← Real.rpow_mul_natCast hq₀.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hc : (1 / (12 * C)) ^ N ≤ 1 / (12 * C) :=
    pow_le_of_le_one (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hN₁
  refine le_of_pow_le_pow_left₀ hN₁ hL.le ?_
  calc
    _ = (m * (q : ℝ) ^ (-(ε / 2)) / 4) ^ N * (((q : ℝ) ^ (-(ε / 2))) ^ N * (1 / (12 * C)) ^ N) := by
      rw [show -ε = -(ε / 2) + -(ε / 2) by ring, Real.rpow_add hq₀, ← mul_pow, ← mul_pow]
      ring
    _ ≤ (v / 4) ^ N * ((q : ℝ)⁻¹ * (1 / (12 * C))) := by gcongr
    _ ≤ 12 * (C * q) * (χ.LFunction 1).re ^ N * ((q : ℝ)⁻¹ * (1 / (12 * C))) := by gcongr
    _ = _ := by field_simp

end DirichletCharacter
