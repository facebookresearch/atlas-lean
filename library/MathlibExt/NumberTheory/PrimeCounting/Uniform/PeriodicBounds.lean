/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.DirichletAbelSeries
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis

/-!
# Size of Dirichlet L-functions near the one-line

The product inequality for three characters bounds the absolute value away from zero
on each fixed vertical line to the right of one. For upper bounds we remove the pole
of the principal character and use polynomial growth in the level and height.
-/

open Complex Finset
noncomputable section

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- The entire function obtained from the Dirichlet $L$-function of a character of
positive modulus by multiplying by $s-1$ and filling in the removable singularity
in the principal case, and leaving the function unchanged otherwise. -/
@[expose] public def regularL (χ : DirichletCharacter ℂ q) : ℂ → ℂ := by
  classical
  exact if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction

@[simp] public lemma regularL_one : regularL (1 : DirichletCharacter ℂ q) =
    LFunctionTrivChar₁ q := by
  simp [regularL]

public lemma regularL_of_ne_one {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    χ.regularL = χ.LFunction := by simp [regularL, hχ]

public lemma differentiable_regularL (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ χ.regularL := by
  by_cases hχ : χ = 1
  · rw [hχ, regularL_one]
    exact differentiable_LFunctionTrivChar₁ q
  · rw [regularL_of_ne_one hχ]
    exact χ.differentiable_LFunction hχ

/-- For every character of positive level the pole-removed $L$-function is nonzero on $\Re s ≥
1$ by `LFunction_ne_zero_of_one_le_re` and `LFunctionTrivChar₁_apply_one_ne_zero`. -/
public lemma regularL_ne_zero_of_one_le_re (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) : χ.regularL s ≠ 0 := by
  by_cases hχ : χ = 1
  · rw [hχ, regularL_one]
    rcases eq_or_ne s 1 with rfl | h
    · exact LFunctionTrivChar₁_apply_one_ne_zero _
    · rw [LFunctionTrivChar₁, Function.update_of_ne h]
      exact mul_ne_zero (sub_ne_zero.mpr h) (LFunction_ne_zero_of_one_le_re _ (.inr h) hs)
  · rw [regularL_of_ne_one hχ]
    exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) hs

private lemma vertical_upper {x : ℝ} (hx : 1 < x) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
      (s : ℂ), s.re = x → ‖χ.LFunction s‖ ≤ A := by
  have hf : Summable (fun k : ℕ ↦ ‖LSeries.term 1 x k‖) :=
    summable_norm_iff.mpr (LSeriesSummable_one_iff.mpr hx)
  refine ⟨_, hf.tsum_pos (fun _ ↦ norm_nonneg _) 1 (by simp [LSeries.term]), ?_⟩
  intro n _ χ s hs
  have hs' := hx.trans_eq hs.symm
  rw [χ.LFunction_eq_LSeries hs']
  apply (χ.LSeriesSummable_of_one_lt_re hs').hasSum.norm_le_of_bounded hf.hasSum
  intro k
  exact (LSeries.norm_term_le (g := 1) s (by simpa using χ.norm_le_one k)).trans
    (LSeries.norm_term_le_of_re_le_re 1 hs.ge k)

/-- On any vertical line strictly to the right of one, all complex Dirichlet
$L$-functions of positive modulus have a common positive lower bound in modulus. -/
public theorem exists_le_norm_LFunction {x : ℝ} (hx : 1 < x) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
      (s : ℂ), s.re = x → c ≤ ‖χ.LFunction s‖ := by
  obtain ⟨A, hA, h⟩ := vertical_upper hx
  refine ⟨1 / A, by positivity, ?_⟩
  intro n _ χ s hs
  have h₁ := h (1 : DirichletCharacter ℂ n) (1 + ↑(x - 1)) (by simp)
  have h₂ := h (χ ^ 2) (1 + ↑(x - 1) + 2 * I * s.im) (by simp)
  have hb := χ.norm_LFunction_product_ge_one (sub_pos.mpr hx) s.im
  rw [show 1 + (↑(x - 1) : ℂ) + I * s.im = s by
    rw [ofReal_sub, ofReal_one, add_sub_cancel, mul_comm, ← hs, re_add_im],
    norm_mul, norm_mul, norm_pow, norm_pow] at hb
  rw [div_le_iff₀ hA]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [one_pow]
  refine hb.trans ?_
  calc
    _ ≤ A ^ 3 * ‖χ.LFunction s‖ ^ 4 * A := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₁ 3)
        (by positivity)) h₂ (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma norm_euler_correction_le (n : ℕ) [NeZero n] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ n.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ n := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
      apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      refine (norm_sub_le ..).trans ?_
      rw [norm_one, norm_natCast_cpow_of_pos hp'.pos, neg_re]
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ p)
        (neg_nonpos.mpr hs)]
    _ ≤ _ := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (NeZero.pos n) (Nat.prod_primeFactors_dvd n)

private lemma principal_growth (n : ℕ) [NeZero n] {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖LFunctionTrivChar₁ n s‖ ≤ n * (2 * (1 + ‖s‖) ^ 2) := by
  rcases eq_or_ne s 1 with rfl | h
  · have hb := norm_euler_correction_le n (s := 1) (by simp)
    simp only [LFunctionTrivChar₁, Function.update_self, norm_one]
    simp only [cpow_neg, cpow_one] at hb
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [LFunctionTrivChar₁, Function.update_of_ne h, LFunctionTrivChar_eq_mul_riemannZeta h,
    mul_left_comm, norm_mul, norm_mul]
  refine mul_le_mul (norm_euler_correction_le n (by linarith)) ?_ (by positivity)
    (Nat.cast_nonneg _)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hz := MetaMathlibExt.norm_riemannZeta_le_of_re_pos (by linarith : 0 < s.re) h
  have hb : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ (by linarith : 0 < s.re)]
    nlinarith [norm_nonneg s]
  have ht := norm_sub_le s 1
  rw [norm_one] at ht
  calc
    _ ≤ ‖s - 1‖ * (1 / ‖s - 1‖ + 1 + 2 * ‖s‖) :=
      mul_le_mul_of_nonneg_left (hz.trans (by linarith)) hp.le
    _ = 1 + ‖s - 1‖ * (1 + 2 * ‖s‖) := by field_simp; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht
                           (by positivity : 0 ≤ 1 + 2 * ‖s‖), norm_nonneg s]

/-- In the closed half-plane of real part at least one half, the pole-removed
$L$-function of any character of positive level $q$ is bounded by $Cq(1+|s|)^2$
with an absolute positive constant $C$. -/
public theorem exists_norm_regularL_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
      (s : ℂ), 1 / 2 ≤ s.re → ‖χ.regularL s‖ ≤ C * n * (1 + ‖s‖) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    MathlibExt.NumberTheory.norm_LFunction_le_rpow_mul zero_lt_one le_rfl
  refine ⟨max 2 C, by positivity, ?_⟩
  intro n _ χ s hs
  by_cases hχ : χ = 1
  · rw [hχ, regularL_one]
    refine (principal_growth n hs).trans ?_
    rw [← mul_assoc, mul_comm (n : ℝ)]
    gcongr
    exact le_max_left _ _
  · rw [regularL_of_ne_one hχ]
    have hb := h χ hχ s (by linarith)
    rw [Real.rpow_one] at hb
    exact hb.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
      (by nlinarith [sq_nonneg ‖s‖, norm_nonneg s]) (norm_nonneg _) (by positivity))

end DirichletCharacter
