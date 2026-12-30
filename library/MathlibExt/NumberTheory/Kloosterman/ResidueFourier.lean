/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.ReciprocalRootDistanceSum
import MathlibExt.NumberTheory.ModularInverseProductMean
import Mathlib.Tactic.Linarith

/-!
# Fourier coefficients of the least residue

For modulus `n ≥ 2`, the distances of the nontrivial `n`th roots of unity from one
control the nonzero frequencies. The zero frequency costs at most `n²` before
normalization.
-/

namespace MetaMathlibExt.Kloosterman

open Complex Finset

variable {n : ℕ} [NeZero n]

/-- For `n ≥ 2`, the sum of the norms of the unnormalized discrete Fourier coefficients
of the least nonnegative residue modulo `n` is at most `2 n² log(e n)`. The nonzero
frequencies use `sum_mul_additive_character` and the reciprocal distance estimate
`sum_inv_norm_one_sub_additive_character` with multiplier one. -/
public theorem sum_dft_val_norm (hn : 2 ≤ n) :
    ∑ k : ZMod n, ‖ZMod.dft (fun i : ZMod n ↦ (i.val : ℂ)) k‖ ≤
      (n : ℝ) * (2 * n * Real.log (Real.exp 1 * n)) := by
  let F := ZMod.dft (fun i : ZMod n ↦ (i.val : ℂ))
  have h0 : ‖F 0‖ ≤ (n : ℝ) * n := by
    unfold F
    rw [ZMod.dft_apply_zero]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : ZMod n, (n : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [Complex.norm_natCast]
        exact_mod_cast i.val_lt.le
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card]
  have hs := sum_inv_norm_one_sub_additive_character hn (ℓ := 1) le_rfl (s := -1) (Or.inr rfl)
  have he : ∑ k ∈ univ.erase (0 : ZMod n), ‖F k‖ =
      (n : ℝ) * ∑ a ∈ range n with ¬n ∣ a * 1,
        1 / ‖1 - exp (2 * Real.pi * I * ((-1 * (a * 1 : ℕ) : ℤ) : ℂ) / n)‖ := by
    rw [mul_sum]
    refine sum_nbij' ZMod.val (fun j ↦ (j : ZMod n)) ?_ ?_
      (fun x _ ↦ ZMod.natCast_zmod_val x)
      (fun j hj ↦ ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)) ?_
    · intro x hx
      refine mem_filter.mpr ⟨mem_range.mpr x.val_lt, ?_⟩
      rw [mul_one, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
      exact (mem_erase.mp hx).1
    · intro j hj
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rw [Ne, ZMod.natCast_eq_zero_iff]
      simpa only [mul_one] using (mem_filter.mp hj).2
    · intro x hx
      have hdiv : ¬n ∣ x.val := by
        rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
        exact (mem_erase.mp hx).1
      have hg := sum_mul_additive_character hn hdiv
      have hn' : 1 ≤ n := by omega
      rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hn', sum_Ico_eq_sub _ hn'] at hg
      simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hg
      have hd : F x = ∑ j ∈ range n, (j : ℂ) *
          exp (2 * Real.pi * I * (-(x.val * j : ℂ)) / n) := by
        unfold F
        rw [ZMod.dft_apply]
        refine sum_nbij' ZMod.val (fun j ↦ (j : ZMod n)) (fun y _ ↦ mem_range.mpr y.val_lt)
          (fun j _ ↦ mem_univ _) (fun y _ ↦ ZMod.natCast_zmod_val y)
          (fun _ hj ↦ ZMod.val_natCast_of_lt (mem_range.mp hj)) ?_
        intro y _
        have hχ := ZMod.stdAddChar_coe (N := n) (-((x.val * y.val : ℕ) : ℤ))
        push_cast at hχ
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm x] at hχ
        rw [smul_eq_mul, hχ, mul_comm]
      rw [hd, hg, norm_div, norm_neg, Complex.norm_natCast]
      push_cast
      ring_nf
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod n))]
  change ‖F 0‖ + ∑ k ∈ univ.erase (0 : ZMod n), ‖F k‖ ≤ _
  rw [he]
  refine (add_le_add h0 (mul_le_mul_of_nonneg_left (hs.1.trans hs.2.le)
    (Nat.cast_nonneg n))).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have hl : 1 ≤ Real.log (Real.exp 1 * n) := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    exact le_add_of_nonneg_right (Real.log_nonneg hn')
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end MetaMathlibExt.Kloosterman
