/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.Uniform.DiskLogDerivative
public import MathlibExt.NumberTheory.PrimeCounting.Uniform.PeriodicBounds
import MathlibExt.NumberTheory.DirichletAbelSeries

/-!
# Local estimates for Dirichlet L-functions

The growth parameter for a fixed-radius disk can be taken proportional to the
logarithm of a simultaneous bound for the modulus and the height.
-/

open Complex Metric Filter ArithmeticFunction
open scoped ComplexConjugate Topology LSeries.notation
noncomputable section

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- Specialize `exists_le_norm_LFunction` to real part $17/16$ and account for the pole factor
in the principal case. -/
private lemma regular_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (w : ℂ),
      w.re = 17 / 16 → c ≤ ‖χ.regularL w‖ := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_LFunction (x := 17/16) (by norm_num)
  refine ⟨1 / 16 * c, by positivity, ?_⟩
  intro n _ χ w hw
  by_cases he : χ = 1
  · have hn : w ≠ 1 := by rintro rfl; norm_num at hw
    rw [he, regularL_one, LFunctionTrivChar₁, Function.update_of_ne hn, norm_mul]
    have ht := (le_abs_self _).trans (abs_re_le_norm (w - 1))
    rw [sub_re, hw, one_re] at ht
    exact mul_le_mul (by linarith) (h 1 w hw) hc.le (norm_nonneg _)
  · rw [regularL_of_ne_one he]
    exact le_trans (by linarith : 1 / 16 * c ≤ c) (h χ w hw)

/-- There is an absolute $A ≥ 1$ such that for $y ≥ 1$, every character of positive level $q ≤
e^y$ and every real $t$ with $|t| ≤ 4e^y$ satisfy `DiskBound` for the pole-removed
$L$-function at $17/16+it$ with parameter $Ay$. -/
public theorem exists_diskBound_regularL :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {y : ℝ}, 1 ≤ y → ∀ {n : ℕ} [NeZero n],
      (n : ℝ) ≤ Real.exp y → ∀ (χ : DirichletCharacter ℂ n) (t : ℝ),
      |t| ≤ 4 * Real.exp y → DiskBound χ.regularL (17 / 16 + t * I) (A * y) := by
  obtain ⟨c, hc, hlow⟩ := regular_lower
  obtain ⟨B, hB, hupp⟩ := exists_norm_regularL_le
  let K := max (B * 64 / c) 1
  have hk : 1 ≤ K := le_max_right _ _
  have hl := Real.log_nonneg hk
  refine ⟨Real.log K + 3, by linarith, ?_⟩
  intro y hy n _ hn χ t ht
  let w : ℂ := 17 / 16 + t * I
  have hw : w.re = 17 / 16 := by norm_num [w]
  refine ⟨χ.differentiable_regularL, χ.regularL_ne_zero_of_one_le_re
    (show 1 ≤ w.re by rw [hw]; norm_num), ?_⟩
  intro s hs
  have hs' : ‖s - w‖ = 1 / 2 := by rw [← dist_eq]; exact hs
  have hr := (neg_le_abs _).trans (abs_re_le_norm (s - w))
  rw [sub_re, hw, hs'] at hr
  have hw' : ‖w‖ ≤ 17/16 + |t| := by
    simpa [norm_div] using norm_add_le (17/16 : ℂ) ((t : ℂ)*I)
  have he : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr (by linarith)
  have hs'' : 1 + ‖s‖ ≤ 8 * Real.exp y := by linarith [norm_sub_norm_le s w]
  have hu : B * 64 ≤ K * ‖χ.regularL w‖ := by
    exact ((div_le_iff₀ hc).mp (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left (hlow χ w hw) (by linarith))
  calc
    _ ≤ B * n * (1 + ‖s‖)^2 := hupp χ s (by linarith)
    _ ≤ B * Real.exp y * (8 * Real.exp y)^2 := by gcongr
    _ = B * 64 * (Real.exp y)^3 := by ring
    _ ≤ K * ‖χ.regularL w‖ * (Real.exp y)^3 := by gcongr
    _ = Real.exp (Real.log K + 3*y) * ‖χ.regularL w‖ := by
      rw [Real.exp_add, Real.exp_log (by linarith : 0 < K),
        show 3*y = (↑(3 : ℕ) : ℝ)*y by norm_num, Real.exp_nat_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.exp_le_exp]
      nlinarith

/-- At positive level $q$, if $s ≠ 1$ and the principal $L$-function is nonzero at $s$,
removing its pole adds $1/(s-1)$ to its logarithmic derivative. This follows from
`deriv_LFunctionTrivChar₁_apply_of_ne_one`. -/
public lemma logDeriv_regularL_one {s : ℂ} (hs : s ≠ 1) (hne : LFunctionTrivChar q s ≠ 0) :
    logDeriv (LFunctionTrivChar₁ q) s = (s - 1)⁻¹ + logDeriv (LFunctionTrivChar q) s := by
  rw [logDeriv_apply, deriv_LFunctionTrivChar₁_apply_of_ne_one q hs,
    LFunctionTrivChar₁, Function.update_of_ne hs, logDeriv_apply]
  have hs' := sub_ne_zero.mpr hs
  field_simp
  ring

/-- For a nonprincipal character $χ$ of positive level with $χ^2=1$, the $L$-function commutes
with conjugation on $\Re s>0$ by `MathlibExt.NumberTheory.dirichlet_abel_series`. -/
public lemma LFunction_conj_of_sq_eq_one {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1)
    (hχ : χ ^ 2 = 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction (conj s) = conj (χ.LFunction s) := by
  have h₁ := MathlibExt.NumberTheory.dirichlet_abel_series χ hc (conj s) (by simpa using hs)
  have h₂ := hasSum_conj'.mpr (MathlibExt.NumberTheory.dirichlet_abel_series χ hc s hs)
  have he (j : ℕ) : conj (χ j) = χ j := by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ j with h | h | h <;> simp [h]
  have hp (n : ℕ) : conj ((n : ℂ)^(-s)) = (n : ℂ)^(-conj s) := by
    rw [← map_neg, cpow_conj _ _ (by rw [natCast_arg]; exact Real.pi_ne_zero.symm), map_natCast]
  simp only [map_mul, map_sub, map_sum, he, hp] at h₂
  exact h₁.unique h₂

private lemma trig_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have ht := pow_le_pow_left₀ (norm_nonneg z) hz 2
  rw [← normSq_eq_norm_sq, normSq_apply] at ht
  rw [sq, mul_re]
  nlinarith [sq_nonneg (2 * z.re + 1)]

omit [NeZero q] in
private lemma trig_term (χ : DirichletCharacter ℂ q) (σ t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term ↗vonMangoldt σ n).re +
      4 * (LSeries.term (↗χ * ↗vonMangoldt) (σ + t * I) n).re +
      (LSeries.term (↗(χ ^ 2) * ↗vonMangoldt) (σ + 2 * t * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let z : ℂ := χ n / (n : ℂ) ^ ((t : ℂ) * I)
  have hz : ‖z‖ ≤ 1 := by
    unfold z
    rw [norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simpa using χ.norm_le_one n
  have he : (n : ℂ) ^ (σ : ℂ) = ↑((n : ℝ) ^ σ) := by
    rw [ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let a := vonMangoldt n / (n : ℝ) ^ σ
  have he₁ : χ n * vonMangoldt n / (n : ℂ) ^ ((σ : ℂ) + t * I) = (a : ℂ) * z := by
    rw [cpow_add _ _ hn', he]
    simp only [a, z, ofReal_mul, ofReal_inv, div_eq_mul_inv, mul_inv]
    ring
  have he₂ : χ n ^ 2 * vonMangoldt n / (n : ℂ) ^ ((σ : ℂ) + 2 * t * I) = (a : ℂ) * z ^ 2 := by
    rw [cpow_add _ _ hn', he, show 2 * (t : ℂ) * I = (↑(2 : ℕ) : ℂ) * (t * I) by
      push_cast; ring, cpow_nat_mul]
    simp only [a, z, ofReal_mul, ofReal_inv, div_eq_mul_inv, mul_inv]
    ring
  have ha : 0 ≤ a := div_nonneg vonMangoldt_nonneg (by positivity)
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, χ.pow_apply' two_ne_zero,
    he₁, he₂, he, ← ofReal_div, ofReal_re, re_ofReal_mul]
  change 0 ≤ 3 * a + 4 * (a * z.re) + a * (z ^ 2).re
  linarith [mul_nonneg ha (trig_nonneg hz)]

/-- For any character $χ$ of positive level and real $σ>1$ and $t$, the negative real parts of
the logarithmic derivatives of zeta at $σ$, of $L(χ)$ at $σ+it$, and of $L(χ^2)$ at $σ+2it$
have nonnegative weighted sum with weights $3,4,1$. -/
public theorem logDeriv_three_four_one (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(logDeriv riemannZeta σ).re) +
      4 * (-(logDeriv χ.LFunction (σ + t * I)).re) +
      (-(logDeriv (χ ^ 2 : DirichletCharacter ℂ q).LFunction (σ + 2 * t * I)).re) := by
  have h₀ : 1 < (σ : ℂ).re := hσ
  have h₁ : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h₂ : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  have ht (ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
      -(logDeriv ψ.LFunction s).re = (LSeries (↗ψ * ↗vonMangoldt) s).re := by
    rw [ψ.LSeries_twist_vonMangoldt_eq hs, logDeriv_apply,
      ψ.deriv_LFunction_eq_deriv_LSeries hs, ψ.LFunction_eq_LSeries hs, neg_div, neg_re]
  rw [ht χ h₁, ht (χ ^ 2) h₂, logDeriv_apply, ← neg_re, ← neg_div,
    ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div h₀]
  have a := LSeriesSummable_vonMangoldt h₀
  have b : LSeriesSummable (↗χ * ↗vonMangoldt) _ := χ.LSeriesSummable_twist_vonMangoldt h₁
  have c : LSeriesSummable (↗(χ ^ 2) * ↗vonMangoldt) _ :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt h₂
  have h := ((reCLM.hasSum a.hasSum).mul_left 3).add ((reCLM.hasSum b.hasSum).mul_left 4)
  exact (h.add (reCLM.hasSum c.hasSum)).nonneg (trig_term χ σ t)

end DirichletCharacter
