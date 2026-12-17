/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

/-!
# Higher von Mangoldt functions
-/

namespace ArithmeticFunction
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- **Higher von Mangoldt function.** For $k\ge1$, $\Lambda_k$ is the convolution of the Möbius
function with the pointwise $k$th power of the logarithm. At $k=0$ the convolution is the
Dirichlet identity.

Source: T. Tao, [*254A, Notes 1: Elementary multiplicative number theory*](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/), §5, (70); the zero index is included here. -/
@[expose] public noncomputable def higherMangoldt (k : ℕ) : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) * log.ppow k

private lemma log_derivation (f g : ArithmeticFunction ℝ) :
    log.pmul (f*g) = log.pmul f * g + f * log.pmul g := by
  ext n
  simp only [pmul_apply, ArithmeticFunction.mul_apply, add_apply, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro d hd
  obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have hd₁ : d.1 ≠ 0 := by intro hz; rw [hz, zero_mul] at he; exact hn he.symm
  have hd₂ : d.2 ≠ 0 := by intro hz; rw [hz, mul_zero] at he; exact hn he.symm
  rw [← he, log_apply, Nat.cast_mul, Real.log_mul (by exact_mod_cast hd₁) (by exact_mod_cast hd₂)]
  simp only [log_apply]; ring

/-- **Recursion for higher von Mangoldt functions.** To obtain $\Lambda_{k+1}$, add the pointwise
product $(\log n)\Lambda_k(n)$ to the convolution of $\Lambda_k$ with the ordinary von Mangoldt
function.

Source: T. Tao, [*254A, Notes 1: Elementary multiplicative number theory*](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/), §5, (70)–(71). The recursion extends to $k=0$ here. -/
public theorem higherMangoldt_succ (k : ℕ) : higherMangoldt (k+1) =
    log.pmul (higherMangoldt k) + higherMangoldt k * vonMangoldt := by
  let Z : ArithmeticFunction ℝ := ζ
  have hZ : Z * higherMangoldt k = log.ppow k := by
    change (ζ : ArithmeticFunction ℝ) * (μ * _) = _
    rw [← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  calc
    _ = (μ : ArithmeticFunction ℝ) * log.pmul (Z * higherMangoldt k) := by
      rw [hZ]; exact congrArg _ ppow_succ'
    _ = _ := by
      rw [log_derivation, mul_add, show log.pmul Z = log from pmul_zeta _, ← mul_assoc,
        moebius_mul_log_eq_vonMangoldt, ← mul_assoc, show (μ : ArithmeticFunction ℝ)*Z=1 from
          coe_moebius_mul_coe_zeta, one_mul]; ring

/-- **Positivity and prime support of higher von Mangoldt functions.** Each $\Lambda_k(n)$ is
nonnegative, and it vanishes whenever $n$ has more than $k$ distinct prime factors.

Source: T. Tao, [*254A, Notes 1: Elementary multiplicative number theory*](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/), §5, immediately after (71). -/
public theorem higherMangoldt_support (k n : ℕ) : 0 ≤ higherMangoldt k n ∧
    (k < n.primeFactors.card → higherMangoldt k n = 0) := by
  induction k generalizing n with
  | zero =>
    simp only [higherMangoldt, ppow_zero, coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    split_ifs with h <;> simp_all
  | succ k ih =>
    rw [higherMangoldt_succ, add_apply, pmul_apply, ArithmeticFunction.mul_apply]
    constructor
    · apply add_nonneg (mul_nonneg (Real.log_natCast_nonneg n) (ih n).1)
      exact sum_nonneg fun d _ => mul_nonneg (ih d.1).1 vonMangoldt_nonneg
    · intro hn
      rw [(ih n).2 (by omega), mul_zero, zero_add]
      apply sum_eq_zero; intro d hd
      by_cases hz : vonMangoldt d.2 = 0
      · rw [hz, mul_zero]
      obtain ⟨he, hn₀⟩ := Nat.mem_divisorsAntidiagonal.mp hd
      have h2 := cardDistinctFactors_eq_one_iff.mpr (vonMangoldt_ne_zero_iff.mp hz)
      rw [cardDistinctFactors_eq_card_primeFactors] at h2
      have hd₀ := mul_ne_zero_iff.mp (he ▸ hn₀ : d.1*d.2 ≠ 0)
      have hsize := Finset.card_union_le d.1.primeFactors d.2.primeFactors
      rw [← Nat.primeFactors_mul hd₀.1 hd₀.2, he] at hsize
      rw [(ih d.1).2 (by omega), zero_mul]

end ArithmeticFunction
