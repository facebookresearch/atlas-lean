/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathlibExt.NumberTheory.LSeries.LerchHurwitzZeta

/-!
# Special values of Dirichlet L-functions at zero

We apply Lerch's formula to the finite Hurwitz zeta sum defining `LFunction`. The constant
terms in both the value and the derivative cancel by character orthogonality.
-/

namespace DirichletCharacter

open Finset HurwitzZeta

private lemma sum_residues_of_zero {k : ℕ} [NeZero k] (f : ZMod k → ℂ) (hf : f 0 = 0) :
    ∑ x, f x = ∑ r ∈ Ico 1 k, f r := by
  calc
    ∑ x, f x = ∑ r ∈ range k, f r := by
      symm
      exact sum_nbij' (fun r : ℕ ↦ (r : ZMod k)) ZMod.val (fun _ _ ↦ mem_univ _)
        (fun x _ ↦ mem_range.mpr x.val_lt) (fun _ hr ↦ ZMod.val_natCast_of_lt (mem_range.mp hr))
        (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)
    _ = _ := by rw [sum_range_eq_add_Ico _ (NeZero.pos k), Nat.cast_zero, hf, zero_add]

private lemma lerch_of_mem_Ico {k r : ℕ} (hr : r ∈ Ico 1 k) :
    hurwitzZeta (((r : ℝ) / k : ℝ) : UnitAddCircle) 0 = 1 / 2 - (r : ℂ) / k ∧
      HasDerivAt (hurwitzZeta (((r : ℝ) / k : ℝ) : UnitAddCircle))
        ((Real.log (Real.Gamma ((r : ℝ) / k)) : ℂ) - (Real.log (2 * Real.pi) / 2 : ℝ)) 0 := by
  obtain ⟨hr₁, hrk⟩ := mem_Ico.mp hr
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (r : ℝ) / k := div_pos (Nat.cast_pos.mpr hr₁) hk
  have hceil : ⌈(r : ℝ) / k⌉₊ = 1 := by
    apply (Nat.ceil_eq_iff one_ne_zero).mpr
    simpa only [Nat.sub_self, Nat.cast_zero, Nat.cast_one] using
      And.intro hpos ((div_le_one hk).mpr (Nat.cast_le.mpr hrk.le))
  simpa only [hceil, Nat.sub_self, Nat.cast_zero, sub_zero, range_zero, sum_empty,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast] using
      MetaMathlibExt.hurwitzZeta_zero_and_deriv ((r : ℝ) / k) hpos

/-- **Value and derivative of a Dirichlet $L$-function at zero.** For an integer $k \ge 2$ and a
nonprincipal complex Dirichlet character $\chi$ modulo $k$, let $L(s,\chi)$ denote the entire
continuation of $\sum_{n=1}^\infty \chi(n)n^{-s}$ from $\Re s > 1$. Its value and complex
derivative at zero are given by

$$L(0,\chi) = -\frac{1}{k}\sum_{r=1}^{k-1} r\chi(r),$$

$$L'(0,\chi) = \sum_{r=1}^{k-1} \chi(r)\log\Gamma(r/k) - L(0,\chi)\log k,$$

where both logarithms are real natural logarithms.

Source: ATLAS, Dirichlet characters and L-functions, `dirichlet-l-derivative-at-zero-gamma.md`,
first display. -/
public theorem LFunction_zero_and_deriv {k : ℕ} (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1) :
    letI : NeZero k := ⟨by omega⟩
    LFunction χ 0 = -1 / (k : ℂ) * ∑ r ∈ Finset.Ico 1 k, (r : ℂ) * χ r ∧
      HasDerivAt (LFunction χ)
        ((∑ r ∈ Finset.Ico 1 k, χ r * Real.log (Real.Gamma ((r : ℝ) / k))) -
          LFunction χ 0 * Real.log k) 0 := by
  let inst : NeZero k := ⟨by omega⟩
  have hχ₀ := χ.map_zero' (by omega)
  have hsum : ∑ r ∈ Ico 1 k, χ r = 0 := by
    rw [← sum_residues_of_zero χ hχ₀]
    exact χ.sum_eq_zero_of_ne_one hχ
  let F : ℂ → ℂ := fun s ↦
    ∑ r ∈ Ico 1 k, χ r * hurwitzZeta (((r : ℝ) / k : ℝ) : UnitAddCircle) s
  have hL : LFunction χ = fun s ↦ (k : ℂ) ^ (-s) * F s := by
    funext s
    rw [LFunction, ZMod.LFunction, sum_residues_of_zero]
    · simp only [F, ZMod.toAddCircle_natCast]
    · rw [hχ₀, zero_mul]
  have hL₀ : LFunction χ 0 = F 0 := by simp only [hL, neg_zero, Complex.cpow_zero, one_mul]
  constructor
  · rw [hL₀]
    calc
      F 0 = ∑ r ∈ Ico 1 k, χ r * (1 / 2 - (r : ℂ) / k) :=
        sum_congr rfl fun r hr ↦ congrArg (χ r * ·) (lerch_of_mem_Ico hr).1
      _ = _ := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, zero_mul, zero_sub]
        rw [← sum_neg_distrib, mul_sum]
        exact sum_congr rfl fun r _ ↦ by ring
  · have hF : HasDerivAt F (∑ r ∈ Ico 1 k, χ r *
        ((Real.log (Real.Gamma ((r : ℝ) / k)) : ℂ) - (Real.log (2 * Real.pi) / 2 : ℝ))) 0 := by
      unfold F
      apply HasDerivAt.fun_sum
      exact fun r hr ↦ (lerch_of_mem_Ico hr).2.const_mul (χ r)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, zero_mul, sub_zero] at hF
    have hpow : HasDerivAt (fun s : ℂ ↦ (k : ℂ) ^ (-s)) (-(Real.log k : ℂ)) 0 := by
      simpa only [neg_zero, Complex.cpow_zero, one_mul, mul_neg_one, Complex.natCast_log] using
        (hasDerivAt_id' (0 : ℂ)).fun_neg.const_cpow (c := (k : ℂ))
          (.inl (Nat.cast_ne_zero.mpr (NeZero.ne k)))
    rw [hL₀, hL]
    convert hpow.fun_mul hF using 1
    rw [neg_zero, Complex.cpow_zero]
    ring

end DirichletCharacter
