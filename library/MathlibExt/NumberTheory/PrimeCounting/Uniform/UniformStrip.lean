/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.UniformRegion
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Logarithmic derivatives in a zero-free strip

For moduli polynomial in the logarithm of the height bound, the power gap
for real quadratic zeros suffices to give a strip free of all zeros.
-/

open Complex Filter Metric
noncomputable section

namespace DirichletCharacter

private lemma strip_mem {a y : ℝ} (ha : a ≤ 1) (hy : 100 ≤ y) {s : ℂ}
    (hl : 1 - a / y ≤ s.re) (hr : s.re ≤ 1 + 1 / y) :
    s ∈ closedBall (17 / 16 + s.im * I) (1 / 12) := by
  rw [mem_closedBall, dist_eq]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have hyp : 0 < y := by linarith
  have h₁ : 1 / y ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hy
  have h₂ := div_le_div_of_nonneg_right ha hyp.le
  norm_num
  rw [abs_le]
  constructor <;> linarith

/-- For each $B>0$ there are $0<a ≤ 1/100$ and $C>0$ such that for all sufficiently large real
$y$ and every character of positive level $q ≤ y^B$, the pole-removed $L$-function is nonzero
and its logarithmic derivative has norm at most $Cy^2$ throughout $|\Im s| ≤ e^y$, $1-a/y ≤
\Re s ≤ 1+1/y$. -/
public theorem exists_uniform_strip {B : ℝ} (hB : 0 < B) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 / 100 ∧ 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      ∀ {q : ℕ} [NeZero q], (q : ℝ) ≤ y ^ B → ∀ (χ : DirichletCharacter ℂ q)
        (s : ℂ), |s.im| ≤ Real.exp y → 1 - a / y ≤ s.re → s.re ≤ 1 + 1 / y →
          χ.regularL s ≠ 0 ∧ ‖logDeriv χ.regularL s‖ ≤ C * y ^ 2 := by
  obtain ⟨b, hb, hbu, hr⟩ := exists_uniform_zero_free_region
  obtain ⟨c, hc, hg⟩ := exists_real_zero_gap (inv_pos.mpr hB)
  obtain ⟨A, hA, hD⟩ := exists_diskBound_regularL
  let a := min b c / 4
  have ha : 0 < a := by unfold a; positivity
  have hab : 2 * a ≤ b := by unfold a; linarith [min_le_left b c]
  have hac : 2 * a < c := by unfold a; linarith [min_le_right b c]
  have hAp : 0 < A := by linarith
  refine ⟨a, 144 * (A + 1) + 2 * A / a, ha, by linarith, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    (tendsto_exp_div_rpow_atTop B).eventually (eventually_ge_atTop 1)] with y hy he
  have hyp : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hey := Real.one_le_exp hyp.le
  have he' : y ^ B ≤ Real.exp y := by
    simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hyp B)).mp he
  intro q _ hq χ s ht hl hu
  have hzero : ∀ ρ : ℂ, |ρ.im| ≤ 2 * Real.exp y → χ.regularL ρ = 0 →
      ρ.re < 1 - 2 * a / y := by
    intro ρ ht' hz
    by_contra! h
    obtain ⟨hχ, hs, hi⟩ := hr hy1 (hq.trans he') χ ρ ht'
      (by linarith [div_le_div_of_nonneg_right hab hyp.le]) hz
    have hlt : ρ.re < 1 := lt_of_not_ge fun e ↦ χ.regularL_ne_zero_of_one_le_re e hz
    rw [regularL_of_ne_one hχ] at hz
    have hreal : (ρ.re : ℂ) = ρ := by apply Complex.ext <;> simp [hi]
    have hgap := hg hχ hs ρ.re hlt (by rwa [hreal])
    have hpow : (q : ℝ) ^ B⁻¹ ≤ y := calc
      _ ≤ (y ^ B) ^ B⁻¹ := Real.rpow_le_rpow (by positivity) hq (by positivity)
      _ = y := by rw [← Real.rpow_mul hyp.le, mul_inv_cancel₀ hB.ne', Real.rpow_one]
    have heq : 2 * a / y * y = 2 * a := div_mul_cancel₀ _ hyp.ne'
    nlinarith [mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hlt.le),
      mul_le_mul_of_nonneg_right h hyp.le]
  have hd : 0 < a / y := by positivity
  have htw : 2 * a / y = 2 * (a / y) := by ring
  refine ⟨fun hz ↦ ?_, ?_⟩
  · linarith [hzero s (by linarith) hz]
  have h := hD hy1 (hq.trans he') χ s.im (by linarith)
  refine (h.norm_logDeriv_le (strip_mem (by linarith) hy hl hu) hd ?_).trans ?_
  · intro ρ hρ hz
    have ht' : |ρ.im| ≤ 2 * Real.exp y := by
      rw [mem_closedBall, dist_eq] at hρ
      have hi := (abs_im_le_norm _).trans hρ
      norm_num at hi
      rw [abs_le] at ht hi ⊢
      constructor <;> linarith
    have hr' := hzero ρ ht' hz
    refine le_trans ?_ (re_le_norm (s - ρ))
    rw [sub_re]
    linarith
  · rw [add_mul, show 2 * (A * y) / (a / y) = 2 * A / a * y ^ 2 by field_simp]
    nlinarith [mul_le_mul_of_nonneg_left (show y ≤ y^2 by nlinarith) hAp.le]

end DirichletCharacter

namespace ArithmeticFunction.vonMangoldt

open DirichletCharacter

variable {q : ℕ} [NeZero q]

private lemma aux_eq_sum {r : ZMod q} (hr : IsUnit r) :
    LFunctionResidueClassAux r = fun s ↦
      -(q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * logDeriv χ.regularL s := by
  classical
  funext s
  have hu : IsUnit r⁻¹ := isUnit_of_dvd_one ⟨r, (ZMod.inv_mul_of_unit r hr).symm⟩
  rw [LFunctionResidueClassAux, Fintype.sum_eq_add_sum_compl 1, MulChar.one_apply hu,
    one_mul, regularL_one]
  have e : (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)), χ r⁻¹ * logDeriv χ.regularL s) =
      ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
        χ r⁻¹ * deriv χ.LFunction s / χ.LFunction s := by
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hn : χ ≠ 1 := by simpa only [Finset.mem_compl, Finset.mem_singleton] using hχ
    rw [regularL_of_ne_one hn, logDeriv_apply, mul_div_assoc]
  rw [e, logDeriv_apply]
  ring

/-- Let $r$ be a unit class modulo $q>0$. If at $s$ all pole-removed $L$-functions of level
$q$ are nonzero and their logarithmic derivatives have norm at most $M$, then
`LFunctionResidueClassAux r` is complex differentiable at $s$ and its value there has norm at
most $M$. -/
public theorem differentiableAt_norm_aux_le {r : ZMod q} (hr : IsUnit r) {s : ℂ} {M : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ q,
      χ.regularL s ≠ 0 ∧ ‖logDeriv χ.regularL s‖ ≤ M) :
    DifferentiableAt ℂ (LFunctionResidueClassAux r) s ∧ ‖LFunctionResidueClassAux r s‖ ≤ M := by
  rw [aux_eq_sum hr]
  constructor
  · refine differentiableAt_const _ |>.mul (DifferentiableAt.fun_sum fun χ _ ↦ ?_)
    simp only [logDeriv_apply]
    exact (differentiableAt_const _).mul
      ((χ.differentiable_regularL.deriv s).div (χ.differentiable_regularL s) (h χ).1)
  · rw [norm_mul, norm_neg, norm_inv, norm_natCast]
    have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    rw [inv_mul_le_iff₀ ht]
    refine (norm_sum_le _ _).trans ?_
    have heq : (∑ _χ : DirichletCharacter ℂ q, M) = q.totient * M := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        card_eq_totient_of_hasEnoughRootsOfUnity]
    rw [← heq]
    refine Finset.sum_le_sum fun χ _ ↦ ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ).2

end ArithmeticFunction.vonMangoldt
