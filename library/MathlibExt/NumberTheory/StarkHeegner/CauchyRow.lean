/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Exponential error for a row of the Epstein sum

Taking imaginary parts in the partial fraction expansion of the cotangent avoids any separate
calculation with Bessel functions. Unlike the individual cotangent terms, their imaginary parts
are absolutely summable on every horizontal line of positive height.
-/

namespace MetaMathlibExt.StarkHeegner

open Complex
open scoped Real UpperHalfPlane

private theorem row_summable (z : ℍ) : Summable fun n : ℤ ↦ z.im / normSq ((z : ℂ) + n) := by
  have h := (EisensteinSeries.linear_right_summable (z : ℂ) 1 (k := 2) le_rfl).norm.mul_left z.im
  simpa [zpow_ofNat, norm_inv, norm_pow, Complex.sq_norm, div_eq_mul_inv] using h

private theorem row_eq_cot (z : ℍ) :
    (∑' n : ℤ, z.im / normSq ((z : ℂ) + n)) = -((Real.pi : ℂ) * cot (Real.pi * z)).im := by
  let f (n : ℤ) := z.im / normSq ((z : ℂ) + n)
  have hf : Summable f := row_summable z
  have hnat : Summable fun n : ℕ ↦ f n := hf.comp_injective Int.ofNat_injective
  have hneg : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) := hf.comp_injective (by
    intro m n he
    change -((m : ℤ) + 1) = -((n : ℤ) + 1) at he
    omega)
  have hshift : Summable fun n : ℕ ↦ f ((n : ℤ) + 1) := (summable_nat_add_iff 1).mpr hnat
  have he := congrArg Complex.im (cot_series_rep' z.coe_mem_integerComplement)
  rw [Complex.im_tsum (summable_cotTerm z.coe_mem_integerComplement), sub_im] at he
  have hinv (n : ℤ) : -((1 / ((z : ℂ) + n)).im) = f n := by
    simp [f, one_div, inv_im, neg_div]
  have hterm (n : ℕ) : f (-(n + 1 : ℤ)) + f ((n : ℤ) + 1) = -(cotTerm (z : ℂ) n).im := by
    rw [← hinv, ← hinv]
    simp [cotTerm, sub_eq_add_neg, add_comm]
  have hzero : f 0 = -((1 / (z : ℂ)).im) := by simpa using (hinv 0).symm
  change ∑' n, f n = _
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  rw [show f 0 + (∑' n : ℕ, f ((n : ℤ) + 1)) + ∑' n : ℕ, f (-(n + 1 : ℤ)) =
      f 0 + ((∑' n : ℕ, f (-(n + 1 : ℤ))) + ∑' n : ℕ, f ((n : ℤ) + 1)) by abel,
    ← hneg.tsum_add hshift]
  simp_rw [hterm]
  rw [tsum_neg, hzero]
  linarith only [he]

/-- **A shifted Cauchy sum at positive height.** For $a\in\mathbb R$ and $b>0$, the sum over
$n\in\mathbb Z$ of $b/((a+n)^2+b^2)$ converges absolutely and differs from $\pi$ by at most
$2\pi r/(1-r)$, where $r=e^{-2\pi b}$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§§5–6, (17.17) and (17.27))][openmaths2026classnumbersi]. The row bound follows here from the
cotangent expansion. -/
public theorem shifted_cauchy_row_bound (a b : ℝ) (hb : 0 < b) :
    let f := fun n : ℤ ↦ b / ((a + n) ^ 2 + b ^ 2)
    let r := Real.exp (-2 * Real.pi * b)
    Summable f ∧ |(∑' n : ℤ, f n) - Real.pi| ≤ 2 * Real.pi * r / (1 - r) := by
  let z : ℍ := ⟨⟨a, b⟩, hb⟩
  let w := Complex.exp (2 * Real.pi * I * (z : ℂ))
  have hr : ‖w‖ < 1 := z.norm_exp_two_pi_I_lt_one
  have hne : 1 - w ≠ 0 := sub_ne_zero.mpr (fun h ↦ by rw [← h, norm_one] at hr; exact hr.false)
  have hid : (Real.pi : ℂ) * cot (Real.pi * z) =
      -(Real.pi : ℂ) * I - 2 * Real.pi * I * (w / (1 - w)) := by
    rw [cot_pi_eq_exp_ratio]
    change _ * ((w + 1) / (I * (1 - w))) = _
    field_simp [hne, I_ne_zero]
    ring_nf
    simp [I_sq, add_comm]
  have hbound : |(w / (1 - w)).re| ≤ ‖w‖ / (1 - ‖w‖) := by
    apply (abs_re_le_norm _).trans
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith)
      (by simpa using norm_sub_norm_le (1 : ℂ) w)
  have he : -(↑Real.pi * cot (↑Real.pi * (z : ℂ))).im - Real.pi =
      2 * Real.pi * (w / (1 - w)).re := by
    rw [hid]
    simp [mul_im, mul_re]
  have hw : ‖w‖ = Real.exp (-2 * Real.pi * b) := by
    rw [Complex.norm_exp]
    congr 1
    simp [z, mul_re, mul_im]
  have hf (n : ℤ) : b / ((a + n) ^ 2 + b ^ 2) = z.im / normSq ((z : ℂ) + n) := by
    simp [z, normSq_apply, sq]
  dsimp only
  refine ⟨(row_summable z).congr fun n ↦ (hf n).symm, ?_⟩
  simp_rw [hf]
  rw [row_eq_cot, he, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), ← hw, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

end MetaMathlibExt.StarkHeegner
