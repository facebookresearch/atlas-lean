/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.VectorTwoPoint

/-!
# Comparing uniform `L^p` norms on the Boolean cube

Two consequences of the Cauchy–Schwarz inequality for the uniform `L^p` norms
`StatMech.Probability.bnt_qnorm` on `{-1, 1}ⁿ`: `‖g‖₁ ≤ ‖g‖₂`, and the interpolation bound
`‖g‖_{3/2}² ≤ ‖g‖₁^{2/3} ‖g‖₂^{4/3}`, from `𝔼|g|^{3/2} = 𝔼[|g|^{1/2} |g|]`.

## Main results

* `StatMech.Probability.bnt_qnorm_one_le_two`: `‖g‖₁ ≤ ‖g‖₂`.
* `StatMech.Probability.bnt_qnorm_three_halves_sq_le`: `‖g‖_{3/2}² ≤ ‖g‖₁^{2/3} ‖g‖₂^{4/3}`.
-/

@[expose] public section

namespace StatMech.Probability

variable {n : ℕ}

/-- `‖g‖₁` is the mean of `|g|`. -/
private lemma qnorm_one_eq (g : (Fin n → Bool) → ℝ) :
    bnt_qnorm 1 g = bnt_uexp (fun ω => |g ω|) := by
  simp only [bnt_qnorm, bnt_qnormPow, div_one, Real.rpow_one]

/-- `‖|g|‖₂ = ‖g‖₂`. -/
private lemma qnorm_two_abs (g : (Fin n → Bool) → ℝ) :
    bnt_qnorm 2 (fun ω => |g ω|) = bnt_qnorm 2 g := by
  simp only [bnt_qnorm, bnt_qnormPow, abs_abs]

/-- The uniform average of the constant `1` is `1`. -/
private lemma uexp_one : bnt_uexp (fun _ : Fin n → Bool => (1 : ℝ)) = 1 := by
  unfold bnt_uexp
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
    mul_one]
  push_cast
  exact div_self (by positivity)

/-- `‖|g|^{1/2}‖₂ = ‖g‖₁^{1/2}`. -/
private lemma qnorm_two_sqrt_abs (g : (Fin n → Bool) → ℝ) :
    bnt_qnorm 2 (fun ω => |g ω| ^ (1 / 2 : ℝ)) = Real.sqrt (bnt_qnorm 1 g) := by
  rw [vtp_qnorm2_eq_sqrt, vtp_qnormPow2_eq_uexp_sq, qnorm_one_eq]
  congr 2
  funext ω
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg _)]

/-- **The $L^1$ norm is at most the $L^2$ norm on the Boolean cube.** For every function
$g : \{-1, 1\}^n \to \mathbb R$, $\|g\|_1 \le \|g\|_2$, for the norms under the uniform measure. -/
theorem bnt_qnorm_one_le_two (g : (Fin n → Bool) → ℝ) : bnt_qnorm 1 g ≤ bnt_qnorm 2 g := by
  have h := vtp_uexp_inner_le (fun ω => |g ω|) (fun _ : Fin n → Bool => (1 : ℝ))
  rw [qnorm_two_abs, vtp_qnorm2_eq_sqrt (fun _ => (1 : ℝ)), vtp_qnormPow2_eq_uexp_sq] at h
  simpa only [mul_one, one_pow, uexp_one, Real.sqrt_one, ← qnorm_one_eq] using h

/-- **Interpolation between the $L^1$ and $L^2$ norms on the Boolean cube.** For every function
$g : \{-1, 1\}^n \to \mathbb R$, $\|g\|_{3/2}^2 \le \|g\|_1^{2/3}\,\|g\|_2^{4/3}$, for the norms
under the uniform measure. -/
theorem bnt_qnorm_three_halves_sq_le (g : (Fin n → Bool) → ℝ) :
    bnt_qnorm (3 / 2) g ^ 2 ≤ bnt_qnorm 1 g ^ ((2 : ℝ) / 3) * bnt_qnorm 2 g ^ ((4 : ℝ) / 3) := by
  have hP : bnt_qnormPow (3 / 2) g = bnt_uexp (fun ω => |g ω| ^ (1 / 2 : ℝ) * |g ω|) := by
    unfold bnt_qnormPow
    congr 1
    funext ω
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add' (abs_nonneg _) (by norm_num),
      Real.rpow_one]
  have hcs := vtp_uexp_inner_le (fun ω => |g ω| ^ (1 / 2 : ℝ)) (fun ω => |g ω|)
  rw [← hP, qnorm_two_sqrt_abs, qnorm_two_abs] at hcs
  have hPnn := bnt_qnormPow_nonneg (3 / 2) g
  have h1 := bnt_qnorm_nonneg 1 g
  have h2 := bnt_qnorm_nonneg 2 g
  have hsq : Real.sqrt (bnt_qnorm 1 g) ^ ((4 : ℝ) / 3) = bnt_qnorm 1 g ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1]
    norm_num
  calc bnt_qnorm (3 / 2) g ^ 2 = bnt_qnormPow (3 / 2) g ^ ((4 : ℝ) / 3) := by
        rw [bnt_qnorm, ← Real.rpow_natCast, ← Real.rpow_mul hPnn]
        norm_num
    _ ≤ (Real.sqrt (bnt_qnorm 1 g) * bnt_qnorm 2 g) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow hPnn hcs (by norm_num)
    _ = bnt_qnorm 1 g ^ ((2 : ℝ) / 3) * bnt_qnorm 2 g ^ ((4 : ℝ) / 3) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) h2, hsq]

end StatMech.Probability
