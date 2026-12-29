/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
import MathlibExt.NumberTheory.Kloosterman.CompleteEstimate
import MathlibExt.NumberTheory.Kloosterman.ResidueFourier
import Mathlib.Tactic.Ring

/-!
# A weighted sum over modular inverses

For modulus greater than one, replace the coprime representatives by units with their
least nonnegative residues. Fourier inversion separates their weights from the inverse
phase, so that each frequency contributes a complete Kloosterman sum.
-/

namespace MetaMathlibExt

open Complex Finset

section
variable {n : ℕ} [NeZero n]

/-- Apply `ZMod.invDFT_apply` to the weight of a sum over units with inverse phase. -/
private theorem fourier_complete (f : ZMod n → ℂ) (b : ℕ) :
    (n : ℂ) * ∑ x : (ZMod n)ˣ, f x * ZMod.stdAddChar ((b : ZMod n) * (↑x⁻¹ : ZMod n)) =
      ∑ j : ZMod n, ZMod.dft f j * Kloosterman.complete ZMod.stdAddChar j b := by
  have hi (x : ZMod n) : (n : ℂ) * f x =
      ∑ j, ZMod.stdAddChar (j * x) * ZMod.dft f j := by
    have he := congrFun (ZMod.dft.symm_apply_apply f) x
    simp only [ZMod.invDFT_apply, smul_eq_mul] at he
    rw [← he, mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne n)]
  simp only [Kloosterman.complete, mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod n)))]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, hi, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [AddChar.map_add_eq_mul]
  ring

private theorem weighted_units (hn : 2 ≤ n) (b : ℕ) :
    (∑ a ∈ Icc 1 n with Nat.Coprime a n,
        (a : ℂ) * exp (2 * Real.pi * I * (b * ((a : ZMod n)⁻¹).val : ℕ) / n)) =
      ∑ x : (ZMod n)ˣ, ((x : ZMod n).val : ℂ) *
        ZMod.stdAddChar ((b : ZMod n) * (↑x⁻¹ : ZMod n)) := by
  symm
  refine sum_bij (fun x _ ↦ (x : ZMod n).val) ?_ ?_ ?_ ?_
  · intro x _
    have hc := ZMod.val_coe_unit_coprime x
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, x.val.val_lt.le⟩, hc⟩
    apply Nat.one_le_iff_ne_zero.mpr
    intro he
    rw [he, Nat.coprime_zero_left] at hc
    omega
  · intro x _ y _ h
    exact Units.ext (ZMod.val_injective _ h)
  · intro j hj
    obtain ⟨hj, hc⟩ := mem_filter.mp hj
    have hlt : j < n := lt_of_le_of_ne (mem_Icc.mp hj).2 (by
      intro e
      rw [e, Nat.coprime_self] at hc
      omega)
    exact ⟨ZMod.unitOfCoprime j hc, mem_univ _, ZMod.val_natCast_of_lt hlt⟩
  · intro x _
    have he (j : ℕ) : exp (2 * Real.pi * I * j / n) = ZMod.stdAddChar (j : ZMod n) := by
      simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := n) (j : ℤ)).symm
    rw [he, ZMod.natCast_zmod_val, ZMod.inv_coe_unit, Nat.cast_mul, ZMod.natCast_zmod_val]

end

/-- **Bound for a weighted Kloosterman-type sum.** Let $n \ge 1$ and $k \ge 1$ be integers and let
$m$ be a natural number coprime to $n$. Write $e_n(x) = e^{2\pi i x / n}$, and for $a$ coprime to
$n$ let $\bar a \in \{0, \dots, n - 1\}$ be the inverse of $a$ modulo $n$. Then
$$\Bigl|\sum_{1 \le a \le n,\ \gcd(a, n) = 1} a\, e_n(k m \bar a)\Bigr| \le
2 n^{3/2} \tau(n) \sqrt{\gcd(n, k)} \log(e n),$$
where $\tau(n)$ is the number of positive divisors of $n$.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Lemma 2. -/
public theorem weighted_kloosterman_sum_bound {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hmn : Nat.Coprime m n) :
    ‖∑ a ∈ Icc 1 n with Nat.Coprime a n,
        (a : ℂ) * exp (2 * Real.pi * I * (k * m * ((a : ZMod n)⁻¹).val : ℕ) / n)‖ ≤
      2 * (n : ℝ) ^ ((3 : ℝ) / 2) * n.divisors.card * Real.sqrt (Nat.gcd n k) *
        Real.log (Real.exp 1 * n) := by
  rcases eq_or_lt_of_le hn with rfl | hn
  · have h0 (x : ZMod 1) : x.val = 0 := by have := x.val_lt; omega
    norm_num [h0, Nat.divisors_one]
  have : NeZero n := ⟨by omega⟩
  let f (x : ZMod n) := (x.val : ℂ)
  let B := (n.divisors.card : ℝ) * Real.sqrt n * Real.sqrt (Nat.gcd n k)
  have hc (j : ZMod n) : ‖Kloosterman.complete ZMod.stdAddChar j (↑(k * m : ℕ))‖ ≤ B := by
    have he := Kloosterman.norm_complete (n := n) _ ZMod.injective_stdAddChar j.val (k * m)
    rw [ZMod.natCast_zmod_val, Nat.gcd_comm n, hmn.gcd_mul_right_cancel, Nat.gcd_comm k] at he
    exact he
  rw [weighted_units hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  apply le_of_mul_le_mul_left _ hn'
  conv_lhs => lhs; rw [← Complex.norm_natCast]
  rw [← norm_mul, fourier_complete f]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : ZMod n, ‖ZMod.dft f j‖ * B := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hc j) (norm_nonneg _)
    _ ≤ (n : ℝ) * (2 * n * Real.log (Real.exp 1 * n)) * B := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (Kloosterman.sum_dft_val_norm hn) (by
        unfold B
        have hg := Nat.gcd_pos_of_pos_right n hk
        positivity)
    _ = _ := by
      unfold B
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      ring

end MetaMathlibExt
