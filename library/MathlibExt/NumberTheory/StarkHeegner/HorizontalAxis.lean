/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# The horizontal axis in the character-twisted Epstein lattice sum

Its squared arguments select exactly the terms prime to the conductor from the Basel sum.
-/

namespace MetaMathlibExt.StarkHeegner

/-- **Horizontal-axis sum.** For $k>0$, the sum over $n\ge1$ of $(n^2/k)/n^2$ is
$(\pi^2/6)\prod_{p\mid k}(1-p^{-2})$, where the product is over prime divisors and the
parenthesized symbol is the Jacobi symbol. The summand at zero is defined as zero.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§3, (17.11))][openmaths2026classnumbersi]. -/
public theorem epstein_horizontal_axis (k : ℕ) [NeZero k] :
    (∑' n : ℕ, (jacobiSym ((n : ℤ) ^ 2) k : ℝ) / (n : ℝ) ^ 2) =
      (∏ p ∈ k.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) * (Real.pi ^ 2 / 6) := by
  let χ : DirichletCharacter ℂ k := 1
  have hχ (n : ℕ) : (jacobiSym ((n : ℤ) ^ 2) k : ℂ) = χ n := by
    by_cases hc : n.Coprime k
    · rw [jacobiSym.sq_one' (by simpa using hc.gcd_eq_one : (n : ℤ).gcd k = 1)]
      simp [χ, MulChar.one_apply ((ZMod.isUnit_iff_coprime n k).mpr hc)]
    · have hz := jacobiSym.eq_zero_iff_not_coprime (a := (n : ℤ)) (b := k) |>.mpr
          (by simpa [Nat.Coprime] using hc)
      rw [jacobiSym.pow_left, hz, χ.map_nonunit (by simpa [ZMod.isUnit_iff_coprime] using hc)]
      norm_num
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := k) (s := 2) (by norm_num)
  rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _
    (by norm_num), riemannZeta_two] at hL
  calc
    _ = LSeries (fun n : ℕ ↦ χ n) 2 := by
      apply tsum_congr
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, hχ, Complex.cpow_ofNat]
    _ = _ := by simpa [Complex.cpow_neg, Complex.cpow_ofNat] using hL

end MetaMathlibExt.StarkHeegner
