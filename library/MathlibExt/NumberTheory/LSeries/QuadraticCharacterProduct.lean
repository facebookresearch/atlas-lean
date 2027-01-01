/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Complex.TaylorResidueEstimate
import MathlibExt.NumberTheory.LSeries.DirichletCharacterAbelBounds

/-!
# A residue comparison for two quadratic characters

Let `P(s) = L(s, χ) L(s, ψ) L(s, χψ)` for quadratic characters of positive levels `q` and `r`.
There is one `C ≥ 1` such that, if `χ`, `ψ` and `χψ` are all nonprincipal, `99/100 ≤ β < 1`,
and `Re(ζ(β) P(β)) ≤ 0`, then
`((1 - β) / (2*(2 - β)))^32 * (1 - (2 - β)/(3/2)) ≤ 2*C*(q*r)^2*‖P(1)‖^32`.
-/

namespace MathlibExt.NumberTheory.QuadraticLValues

section

open ArithmeticFunction DirichletCharacter Finset
open scoped ComplexOrder

variable {q r : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)

private theorem cross_apply (n : ℕ) : χ.mul ψ n = χ n * ψ n := by
  by_cases hu : n.Coprime (q.lcm r)
  · have hz := Nat.isCoprime_iff_coprime.mpr hu
    unfold DirichletCharacter.mul
    rw [MulChar.mul_apply]
    have hχ := changeLevel_eq_cast_of_dvd' χ (Nat.dvd_lcm_left q r) hz
    have hψ := changeLevel_eq_cast_of_dvd' ψ (Nat.dvd_lcm_right q r) hz
    push_cast at hχ hψ
    rw [hχ, hψ]
  · rw [(χ.mul ψ).map_nonunit (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases h : n.Coprime q
    · have h' : ¬ n.Coprime r := fun H => hu ((h.mul_right H).of_dvd_right (Nat.lcm_dvd_mul _ _))
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]

private abbrev charAF {m : ℕ} (χ : DirichletCharacter ℂ m) := toArithmeticFunction (χ ·)

private noncomputable def fourCoeffs : ArithmeticFunction ℂ :=
  χ.zetaMul * (charAF ψ * charAF (χ.mul ψ))

private theorem twist_eq (n : ℕ) :
    (charAF ψ * charAF (χ.mul ψ)) n = ψ n * χ.zetaMul n := by
  rw [DirichletCharacter.zetaMul, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
    mul_sum]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hl, hr⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  simp only [charAF, toArithmeticFunction, coe_mk, hl, hr, ↓reduceIte, natCoe_apply,
    zeta_apply, Nat.cast_one, one_mul, cross_apply, ← he, Nat.cast_mul, map_mul]
  ring

private theorem four_comm : fourCoeffs χ ψ = fourCoeffs ψ χ := by
  have H : charAF (χ.mul ψ) = charAF (ψ.mul χ) := by
    ext n
    simp [charAF, toArithmeticFunction, cross_apply, mul_comm]
  unfold fourCoeffs DirichletCharacter.zetaMul
  change _ * charAF χ * (charAF ψ * _) = _ * charAF ψ * (charAF χ * _)
  rw [H]
  ring

private theorem local_nonneg {p : ℕ} (hp : p.Prime) (hc : χ ^ 2 = 1)
    (H : ∀ j : ℕ, 0 ≤ ψ p ^ j * χ.zetaMul (p ^ j)) (k : ℕ) :
    0 ≤ fourCoeffs χ ψ (p ^ k) := by
  rw [fourCoeffs, ArithmeticFunction.mul_apply]
  apply sum_nonneg
  intro x hx
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).1
    (show x.2 ∣ p ^ k by rw [← he]; exact dvd_mul_left _ _)
  rw [twist_eq, hj, Nat.cast_pow, map_pow]
  exact mul_nonneg (χ.zetaMul_nonneg hc _) (H j)

private theorem neg_local {p : ℕ} (hp : p.Prime) (hc : χ p = -1) (j : ℕ) (hj : Odd j) :
    χ.zetaMul (p ^ j) = 0 := by
  rw [DirichletCharacter.zetaMul, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp only [toArithmeticFunction, coe_mk, pow_ne_zero _ hp.ne_zero, ↓reduceIte, Nat.cast_pow,
    map_pow, hc, neg_one_geom_sum]
  obtain ⟨i, hi⟩ := hj
  simp [show _root_.Even (j + 1) from ⟨i + 1, by omega⟩]

private theorem nonneg_of_last {p : ℕ} (hp : p.Prime) (hχ : χ ^ 2 = 1) (hψp : 0 ≤ ψ p)
    (k : ℕ) : 0 ≤ fourCoeffs χ ψ (p ^ k) :=
  local_nonneg χ ψ hp hχ (fun j => mul_nonneg (pow_nonneg hψp j) (χ.zetaMul_nonneg hχ _)) k

private theorem all_prime_powers {p : ℕ} (hp : p.Prime) (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    (k : ℕ) : 0 ≤ fourCoeffs χ ψ (p ^ k) := by
  by_cases hψp : 0 ≤ ψ p
  · exact nonneg_of_last χ ψ hp hχ hψp k
  by_cases hχp : 0 ≤ χ p
  · rw [four_comm]
    exact nonneg_of_last ψ χ hp hψ hχp k
  have hcp : χ p = -1 := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h <;> simp_all
  have hsp : ψ p = -1 := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ p with h | h | h <;> simp_all
  apply local_nonneg χ ψ hp hχ _ k
  intro j
  rcases Nat.even_or_odd j with hj | hj
  · simpa [hsp, hj.neg_one_pow] using χ.zetaMul_nonneg hχ (p ^ j)
  · simp [neg_local χ hp hcp j hj]

private theorem multiplicative : (fourCoeffs χ ψ).IsMultiplicative :=
  χ.isMultiplicative_zetaMul.mul (ψ.isMultiplicative_toArithmeticFunction.mul
    (χ.mul ψ).isMultiplicative_toArithmeticFunction)

private theorem four_one : fourCoeffs χ ψ 1 = 1 := (multiplicative χ ψ).map_one

private theorem four_nonneg (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (n : ℕ) :
    0 ≤ fourCoeffs χ ψ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [(multiplicative χ ψ).multiplicative_factorization _ hn]
    apply Finset.prod_nonneg
    intro p hp
    exact all_prime_powers χ ψ (Nat.prime_of_mem_primeFactors hp) hχ hψ _

private theorem summable_char {m : ℕ} (ξ : DirichletCharacter ℂ m) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (charAF ξ ·) s :=
  (LSeriesSummable_congr s (fun hn => (ξ.apply_eq_toArithmeticFunction_apply hn).symm)).2
    (ξ.LSeriesSummable_of_one_lt_re hs)

private theorem series_char {m : ℕ} [NeZero m] (ξ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (charAF ξ ·) s = ξ.LFunction s := by
  rw [LFunction_eq_LSeries _ hs]
  exact LSeries_congr (fun hn => (ξ.apply_eq_toArithmeticFunction_apply hn).symm) _

private theorem four_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fourCoeffs χ ψ ·) s :=
  ArithmeticFunction.LSeriesSummable_mul (χ.LSeriesSummable_zetaMul hs)
    (ArithmeticFunction.LSeriesSummable_mul (summable_char ψ hs) (summable_char (χ.mul ψ) hs))

private theorem four_series [NeZero q] [NeZero r] [NeZero (q.lcm r)] {s : ℂ} (hs : 1 < s.re) :
    LSeries (fourCoeffs χ ψ ·) s = riemannZeta s * χ.LFunction s *
      (ψ.LFunction s * (χ.mul ψ).LFunction s) := by
  let z : ArithmeticFunction ℂ := ArithmeticFunction.zeta
  have hz : LSeriesSummable (z ·) s := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have H₁ : LSeries (χ.zetaMul ·) s = riemannZeta s * χ.LFunction s :=
    (ArithmeticFunction.LSeries_mul' (f := z) (g := charAF χ) hz (summable_char χ hs)).trans
      (congrArg₂ (· * ·) (ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs) (series_char χ hs))
  let a := charAF ψ * charAF (χ.mul ψ)
  have H₂ : LSeries (a ·) s = ψ.LFunction s * (χ.mul ψ).LFunction s :=
    (ArithmeticFunction.LSeries_mul' (f := charAF ψ) (g := charAF (χ.mul ψ))
      (summable_char ψ hs) (summable_char (χ.mul ψ) hs)).trans
      (congrArg₂ (· * ·) (series_char ψ hs) (series_char (χ.mul ψ) hs))
  have ha : LSeriesSummable (a ·) s := ArithmeticFunction.LSeriesSummable_mul
    (f := charAF ψ) (g := charAF (χ.mul ψ)) (summable_char ψ hs) (summable_char (χ.mul ψ) hs)
  exact (ArithmeticFunction.LSeries_mul' (f := χ.zetaMul) (g := a)
    (χ.LSeriesSummable_zetaMul hs) ha).trans (congrArg₂ (· * ·) H₁ H₂)

end

section

open MathlibExt.Analysis.ComplexTaylor
open Complex DirichletCharacter Filter Set Metric
open scoped Topology ComplexOrder

variable {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q.lcm r)]
variable (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)

/-- Product of the L-functions of `χ`, `ψ` and their product at the common multiple level. -/
@[expose] public noncomputable def tripleL (s : ℂ) : ℂ :=
  χ.LFunction s * (ψ.LFunction s * (χ.mul ψ).LFunction s)

private noncomputable def numerator (w : ℂ) : ℂ :=
  LFunctionTrivChar₁ 1 (2 - w) * tripleL χ ψ (2 - w)

private noncomputable def regularPart (w : ℂ) : ℂ := -dslope (numerator χ ψ) 1 w

private theorem regular_entire (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hξ : χ.mul ψ ≠ 1) :
    Differentiable ℂ (regularPart χ ψ) := by
  have ht : Differentiable ℂ (tripleL χ ψ) := (differentiable_LFunction hχ).mul
    ((differentiable_LFunction hψ).mul (differentiable_LFunction hξ))
  have hn : Differentiable ℂ (numerator χ ψ) :=
    ((differentiable_LFunctionTrivChar₁ 1).mul ht).comp
      (by fun_prop : Differentiable ℂ (fun z : ℂ => 2 - z))
  exact fun w => ((hn.analyticAt w).dslope 1).differentiableAt.neg

private theorem regular_off {w : ℂ} (hw : w ≠ 1) :
    regularPart χ ψ w = riemannZeta (2 - w) * tripleL χ ψ (2 - w) - tripleL χ ψ 1 / (1 - w) := by
  have hs : 2 - w ≠ 1 := fun h => hw (by linear_combination -h)
  have h1 : numerator χ ψ 1 = tripleL χ ψ 1 := by
    simp [numerator, show (2 : ℂ) - 1 = 1 by norm_num, LFunctionTrivChar₁]
  have hn : numerator χ ψ w = (1 - w) * riemannZeta (2 - w) * tripleL χ ψ (2 - w) := by
    unfold numerator LFunctionTrivChar₁
    rw [Function.update_of_ne hs, LFunctionTrivChar, LFunction_modOne_eq]
    ring
  rw [regularPart, dslope_of_ne _ hw, slope_def_field, h1, hn]
  field_simp [sub_ne_zero.mpr hw, sub_ne_zero.mpr hw.symm]
  ring

private theorem triple_bound (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hξ : χ.mul ψ ≠ 1)
    {s : ℂ} (hu : ‖s‖ ≤ 7 / 2) (hl : 1 / 2 ≤ s.re) :
    ‖tripleL χ ψ s‖ ≤ 343 * ((q : ℝ) * r) ^ 2 := by
  have hpos : 0 < s.re := by linarith
  have H {m : ℕ} [NeZero m] (η : DirichletCharacter ℂ m) (hη : η ≠ 1) :
      ‖η.LFunction s‖ ≤ 7 * m := by
    apply (norm_LFunction_le_of_re_pos hη hpos).trans
    have hv : (m : ℝ) / s.re ≤ 2 * m :=
      (div_le_iff₀ hpos).2 (by
        nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) (sub_nonneg.mpr hl)])
    calc
      ‖s‖ * ((m : ℝ) / s.re) ≤ (7 / 2 : ℝ) * (2 * (m : ℝ)) :=
        mul_le_mul hu hv (by positivity) (by norm_num)
      _ = 7 * (m : ℝ) := by ring
  have hv : (q.lcm r : ℝ) ≤ q * r := by
    exact_mod_cast Nat.lcm_le_mul (NeZero.pos q) (NeZero.pos r)
  rw [tripleL, norm_mul, norm_mul]
  calc
    _ ≤ (7 * (q : ℝ)) * ((7 * (r : ℝ)) * (7 * ((q : ℝ) * r))) := by
      gcongr
      · exact H χ hχ
      · exact H ψ hψ
      · exact (H (χ.mul ψ) hξ).trans (by linarith)
    _ = _ := by ring

private theorem sphere_ne_one {w : ℂ} (hw : w ∈ sphere 0 (3 / 2)) : w ≠ 1 := by
  rintro rfl
  norm_num at hw

private theorem sphere_constant : ∃ C : ℝ, 1 ≤ C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r]
    [NeZero (q.lcm r)] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
    χ ≠ 1 → ψ ≠ 1 → χ.mul ψ ≠ 1 → ∀ w ∈ sphere 0 (3 / 2),
    ‖regularPart χ ψ w‖ ≤ C * ((q : ℝ) * r) ^ 2 := by
  have hcont : ContinuousOn (fun w : ℂ => riemannZeta (2 - w)) (sphere 0 (3 / 2)) := by
    intro w hw
    have hn : 2 - w ≠ 1 := fun h => sphere_ne_one hw (by linear_combination -h)
    exact (differentiableAt_riemannZeta hn).continuousAt.comp_continuousWithinAt
      (continuous_const.sub continuous_id).continuousWithinAt
  obtain ⟨Z, hZ⟩ := (isCompact_sphere (0 : ℂ) (3 / 2)).exists_bound_of_continuousOn hcont
  refine ⟨343 * (max 1 Z + 2), by linarith [le_max_left 1 Z], ?_⟩
  intro q r _ _ _ χ ψ hχ hψ hξ w hw
  have hn := mem_sphere_zero_iff_norm.mp hw
  have hu : ‖2 - w‖ ≤ 7 / 2 := (norm_sub_le (2 : ℂ) w).trans (by rw [hn]; norm_num)
  have hl : 1 / 2 ≤ (2 - w).re := by simp only [sub_re, re_ofNat]; linarith [w.re_le_norm]
  have hv : 1 / 2 ≤ ‖1 - w‖ := by
    have h := norm_sub_norm_le w (1 : ℂ)
    rw [norm_sub_rev] at h
    simp only [norm_one] at h
    linarith
  let Q := ((q : ℝ) * r) ^ 2
  have h3 : ‖tripleL χ ψ (2 - w)‖ ≤ 343 * Q := triple_bound χ ψ hχ hψ hξ hu hl
  have h1 : ‖tripleL χ ψ 1‖ ≤ 343 * Q := triple_bound χ ψ hχ hψ hξ (by norm_num) (by norm_num)
  have hz : ‖riemannZeta (2 - w)‖ ≤ max 1 Z := (hZ w hw).trans (le_max_right _ _)
  rw [regular_off χ ψ (sphere_ne_one hw)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_div]
  have hd : ‖tripleL χ ψ 1‖ / ‖1 - w‖ ≤ 2 * (343 * Q) := (div_le_iff₀ (by linarith)).2 (by
    nlinarith [mul_nonneg (show 0 ≤ 343 * Q by dsimp [Q]; positivity) (sub_nonneg.mpr hv)])
  have hm := mul_le_mul hz h3 (norm_nonneg _) (show 0 ≤ max 1 Z by linarith [le_max_left 1 Z])
  change _ ≤ 343 * (max 1 Z + 2) * Q
  linarith

private theorem series_at_center : regularPart χ ψ =ᶠ[𝓝 0] fun w =>
    LSeries (fourCoeffs χ ψ ·) (2 - w) - tripleL χ ψ 1 * (1 - w)⁻¹ := by
  have he : ∀ᶠ w : ℂ in 𝓝 0, 1 < (2 - w).re :=
    (isOpen_lt continuous_const (continuous_re.comp (continuous_const.sub continuous_id))).mem_nhds
      (by norm_num : 1 < ((2 : ℂ) - 0).re)
  filter_upwards [he] with w hw
  have hn : w ≠ 1 := by rintro rfl; norm_num at hw
  rw [regular_off χ ψ hn, four_series χ ψ hw, tripleL, div_eq_mul_inv]
  simp only [mul_assoc]

private theorem inv_deriv (m : ℕ) :
    iteratedDeriv m (fun z : ℂ => (1 - z)⁻¹) 0 = m.factorial := by
  rw [iteratedDeriv_comp_const_sub m (Inv.inv : ℂ → ℂ) 1]
  change (-1 : ℂ) ^ m * iteratedDeriv m Inv.inv (1 - 0 : ℂ) = _
  rw [sub_zero, iteratedDeriv_eq_iterate, iter_deriv_inv, one_zpow, mul_one, ← mul_assoc, ← mul_pow]
  simp

private theorem regular_taylor_pos (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (m : ℕ) :
    0 ≤ (iteratedDeriv m (regularPart χ ψ) 0).re / m.factorial + (tripleL χ ψ 1).re := by
  let a : ℕ → ℂ := (fourCoeffs χ ψ ·)
  have ha : LSeries.abscissaOfAbsConv a ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h => four_summable χ ψ h
  have ha' : LSeries.abscissaOfAbsConv a < ((2 : ℝ) : EReal) :=
    ha.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hL : AnalyticAt ℂ (LSeries a) (2 - 0 : ℂ) :=
    LSeries_analyticOnNhd _ _ (by simpa using ha')
  have hc : ContDiffAt ℂ m (fun w : ℂ => LSeries a (2 - w)) 0 :=
    hL.contDiffAt.comp 0 (by fun_prop : ContDiffAt ℂ m (fun w : ℂ => 2 - w) 0)
  let ρ := tripleL χ ψ 1
  have hp : ContDiffAt ℂ m (fun w : ℂ => ρ * (1 - w)⁻¹) 0 := by fun_prop (disch := norm_num)
  have hh := (series_at_center χ ψ).iteratedDeriv_eq m
  change iteratedDeriv m (regularPart χ ψ) 0 = iteratedDeriv m
    (fun w : ℂ => LSeries a (2 - w) - ρ * (1 - w)⁻¹) 0 at hh
  simp only [iteratedDeriv_fun_sub hc hp, iteratedDeriv_comp_const_sub, sub_zero, smul_eq_mul,
    iteratedDeriv_const_mul_field, inv_deriv] at hh
  have hs := LSeries.iteratedDeriv_alternating (a := a) (four_nonneg χ ψ hχ hψ) ha' m
  have hr := (Complex.nonneg_iff.mp hs).1
  rw [hh, Complex.sub_re]
  have hm : (0 : ℝ) < m.factorial := by positivity
  have he : (ρ * m.factorial).re = ρ.re * m.factorial := by simp [Complex.mul_re]
  rw [he]; change 0 ≤ _ / _ + ρ.re
  rw [sub_div, mul_div_cancel_right₀ _ hm.ne', sub_add_cancel]
  exact div_nonneg (by simpa using hr) hm.le

private theorem regular_first (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) :
    1 ≤ (regularPart χ ψ 0).re + (tripleL χ ψ 1).re := by
  let a : ℕ → ℂ := (fourCoeffs χ ψ ·)
  have hsum : Summable (LSeries.term a (2 : ℂ)) := four_summable χ ψ (by norm_num)
  have hlow := hsum.le_tsum 1 (fun n _ => LSeries.term_nonneg (four_nonneg χ ψ hχ hψ n) 2)
  have h1 : (1 : ℂ) ≤ LSeries a 2 := by
    simpa only [LSeries, a, LSeries.term_def, one_ne_zero, ↓reduceIte, four_one, Nat.cast_one,
      Complex.one_cpow, div_one] using hlow
  have he := regular_off χ ψ (w := 0) (by norm_num)
  simp only [sub_zero, div_one] at he
  have hf : LSeries a 2 = riemannZeta 2 * tripleL χ ψ 2 := by
    simpa only [tripleL, mul_assoc] using (four_series χ ψ (s := 2) (by norm_num))
  rw [he, ← hf, Complex.sub_re, sub_add_cancel]
  exact (Complex.le_def.mp h1).1

/-- Uniform residue comparison for two nonprincipal quadratic characters with nonprincipal product.
A nonpositive real part of the four-factor product at `99 / 100 ≤ β < 1` bounds a positive
quantity depending on `β` by a constant times `(q * r) ^ 2 * ‖tripleL χ ψ 1‖ ^ 32`. -/
public theorem exists_four_factor_residue_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r]
    [NeZero (q.lcm r)] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
    χ ≠ 1 → ψ ≠ 1 → χ.mul ψ ≠ 1 → χ ^ 2 = 1 → ψ ^ 2 = 1 →
    ∀ β : ℝ, 99 / 100 ≤ β → β < 1 → (riemannZeta β * tripleL χ ψ β).re ≤ 0 →
    ((1 - β) / (2 * (2 - β))) ^ 32 * (1 - (2 - β) / (3 / 2)) ≤
      2 * (C * ((q : ℝ) * r) ^ 2) * ‖tripleL χ ψ 1‖ ^ 32 := by
  obtain ⟨C, hC, hboundary⟩ := sphere_constant
  refine ⟨C, hC, ?_⟩
  intro q r _ _ _ χ ψ hnχ hnψ hnξ hχ hψ β hβ hβ' hsign
  let t : ℝ := 2 - β
  have ht : 1 < t := by dsimp [t]; linarith
  have ht' : t ≤ 101 / 100 := by dsimp [t]; linarith
  have htR : t < 3 / 2 := by linarith
  have htrade : t ^ (32 + 1) ≤ 3 / 2 :=
    (pow_le_pow_left₀ (by linarith) ht' _).trans (by norm_num)
  have hp : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.one_le)
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from NeZero.one_le)
  have hB : 1 ≤ C * ((q : ℝ) * r) ^ 2 := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hp hr))
  have ht1 : (t : ℂ) ≠ 1 := by exact_mod_cast ht.ne'
  have hbs : (2 : ℂ) - t = β := by push_cast [t]; ring
  have hdiv : (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  have hvalue : (regularPart χ ψ t).re - (tripleL χ ψ 1).re / (t - 1) ≤ 0 := by
    rw [regular_off χ ψ ht1, hbs, hdiv, Complex.sub_re, Complex.div_ofReal_re,
      show 1 - t = -(t - 1) by ring, div_neg]
    linarith
  have hh := taylor_residue_power_bound (d := 32) ht htR htrade hB
    (regular_entire χ ψ hnχ hnψ hnξ).diffContOnCl (hboundary q r χ ψ hnχ hnψ hnξ)
    (regular_taylor_pos χ ψ hχ hψ) (regular_first χ ψ hχ hψ) hvalue
  have hrho : (tripleL χ ψ 1).re ^ 32 ≤ ‖tripleL χ ψ 1‖ ^ 32 := by
    have hb := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (tripleL χ ψ 1)) 32
    rw [← abs_pow] at hb
    exact (le_abs_self _).trans hb
  rw [show 1 - β = t - 1 by dsimp [t]; ring]
  exact hh.trans (mul_le_mul_of_nonneg_left hrho (by linarith))

/-- At two the real part of the four-factor product of zeta and the three L-functions is
at least one when both characters square to the principal character. -/
public theorem one_le_re_zeta_mul_tripleL_two (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) :
    1 ≤ (riemannZeta 2 * tripleL χ ψ 2).re := by
  simpa only [regular_off χ ψ (w := 0) (by norm_num), sub_zero, div_one, Complex.sub_re,
    sub_add_cancel] using regular_first χ ψ hχ hψ

end

end MathlibExt.NumberTheory.QuadraticLValues
